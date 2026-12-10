/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.CompactRelaxedPathConstraintPMP
public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedPathEndpointCorrection

/-! Compact relaxed path constraints with an affine initial set and joint endpoint equality. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory ProbabilityTheory DynamicalSystems ContinuousLinearMap
open scoped Topology Interval NNReal ENNReal

namespace OptimalControl

variable {E U Ω Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] {T : ℝ}

/-- The linearized relaxed response starting from a specified initial direction. -/
def IsRelaxedPathResponseWithInitial (hT : 0 < T)
    (F : E → U → E) (DF : E → U → E →L[ℝ] E) (γ : C(Icc 0 T, E))
    (ρ σ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) (w : E)
    (v : C(Icc 0 T, E)) : Prop :=
  let cl := projIcc 0 T hT.le
  ∀ t : ControlTime T, v t = w + ∫ s in 0..(t : ℝ),
    relaxedPathField hT DF ρ s (γ (cl s)) (v (cl s)) +
      (relaxedPathField hT F σ s (γ (cl s)) - relaxedPathField hT F ρ s (γ (cl s)))

/-- Actual relaxed paths whose initial state is in the indicated affine subspace. -/
def relaxedComparisonPathsWithInitialSubspace (hT : 0 < T) (F : E → U → E)
    (x₀ : E) (S₀ : Submodule ℝ E) : Set C(Icc 0 T, E) :=
  {z | ∃ σ, IsRelaxedTrajectory hT (fun _ ↦ F) (z (timeZero T hT.le))
    (BoundedContinuousFunction.mkOfCompact z) σ ∧ z (timeZero T hT.le) - x₀ ∈ S₀}

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem jointPathResponse_integrable
    (hT : 0 ≤ T) {A : ℝ → E →L[ℝ] E} (hA : IntervalIntegrable A volume 0 T)
    (v : C(Icc 0 T, E)) {b : ℝ → E} (hb : IntervalIntegrable b volume 0 T) :
    IntervalIntegrable (fun s ↦ A s (v (projIcc 0 T hT s)) + b s) volume 0 T := by
  have hv : Continuous (fun s ↦ v (projIcc 0 T hT s)) :=
    v.continuous.comp continuous_projIcc
  apply IntervalIntegrable.add _ hb
  exact (hA.norm.mul_continuousOn hv.norm.continuousOn).mono_fun'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.def'.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
    (Eventually.of_forall fun s ↦ (A s).le_opNorm _)

set_option maxHeartbeats 1000000 in
-- Convexification of the responses and localization of the adjoint both use integrability.
/-- A compact relaxed path-constrained optimum with affine initial directions
and a joint endpoint equality satisfies a normal Hamiltonian minimum principle.
The terminal covector and the initial left-limit condition use the corresponding
parts of the same endpoint Lagrangian. -/
theorem exists_normal_compactRelaxedPathConstraintPMP_with_jointEndpointEquality (hT : 0 < T)
    (S₀ : Submodule ℝ E)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (γ : C(Icc 0 T, E)) (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (κ : C(Ω, ControlTime T)) (g : Ω × E → ℝ) (hg : Continuous g)
    (Dg : Ω × E → E →L[ℝ] ℝ) (hDg : Continuous Dg)
    (hgd : ∀ q x, HasFDerivAt (fun y ↦ g (q, y)) (Dg (q, x)) x)
    (J : E × E → ℝ) (H : E × E → Y)
    (J' : E × E →L[ℝ] ℝ) (H' : E × E →L[ℝ] Y) :
    let start := timeZero T hT.le
    let finish := timeEnd T hT.le
    let S := relaxedComparisonPathsWithInitialSubspace hT F (γ start) S₀
    let A (s : ℝ) := relaxedPathField hT DF ρ s (γ (projIcc 0 T hT.le s))
    HasFDerivAt J J' (γ start, γ finish) →
    HasStrictFDerivAt H H' (γ start, γ finish) →
    (∀ q, g (q, γ (κ q)) ≤ 0) →
    (∀ᶠ z : C(Icc 0 T, E) in 𝓝 γ, (∀ q, g (q, z (κ q)) ≤ 0) → z ∈ S →
      H (z start, z finish) = H (γ start, γ finish) →
      J (γ start, γ finish) ≤ J (z start, z finish)) →
    ∀ R : Y →L[ℝ] C(Icc 0 T, E), (∀ y, H' (R y start, R y finish) = y) →
    (∀ᶠ y in 𝓝 (0 : Y), ∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
      (w : S₀) (v : C(Icc 0 T, E)),
        IsRelaxedPathResponseWithInitial hT F DF γ ρ σ w v ∧ H' (v start, v finish) = y) →
    (∀ (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
        (w : S₀) (v : C(Icc 0 T, E)), IsRelaxedPathResponseWithInitial hT F DF γ ρ σ w v →
      H' (v start, v finish) = 0 →
      (∃ ε > 0, ∀ q, g (q, γ (κ q)) + Dg (q, γ (κ q)) (v (κ q)) ≤ -ε) →
      HasTwoSidedPathCorrection S γ v R) →
    (∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
      (w : S₀) (v : C(Icc 0 T, E)), IsRelaxedPathResponseWithInitial hT F DF γ ρ σ w v ∧
      H' (v start, v finish) = 0 ∧
      ∀ q, g (q, γ (κ q)) = 0 → Dg (q, γ (κ q)) (v (κ q)) < 0) →
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure Ω) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ q, g (q, γ (κ q)) ∂μ) = 0 ∧
      μ {q | g (q, γ (κ q)) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint Ω T hT.le κ (fun q ↦ Dg (q, γ (κ q))) μ A
        ((α • J' + l.comp H').comp (inr ℝ E E)) p ∧
      (∀ w ∈ S₀, Function.leftLim p 0 w + α * J' (w, 0) + l (H' (w, 0)) = 0) ∧
      ∀ᵐ t ∂(horizonProbability T hT).toMeasure, ∀ u,
        (∫ v, p t (F (γ t) v) ∂ρ.kernel t) ≤ p t (F (γ t) u) := by
  classical
  intro start finish S A hJ hH hfeas hopt R hR hRange hslice hinward
  let X := C(Icc 0 T, E)
  let ν := horizonProbability T hT
  let RLaw := RelaxedControl (ControlTime T) U ν
  let cl := projIcc 0 T hT.le
  let avg (σ : RLaw) (s : ℝ) := relaxedPathField hT F σ s (γ (cl s))
  let b (σ : RLaw) (s : ℝ) := avg σ s - avg ρ s
  let D := RLaw × S₀
  let lin (d : D) (v : X) := ∀ t : ControlTime T,
    v t = (d.2 : E) + ∫ s in 0..(t : ℝ), A s (v (cl s)) + b d.1 s
  have hA : IntervalIntegrable A volume 0 T := intervalIntegrable_relaxed_average hT hDF ρ γ
  have hi (σ : RLaw) : IntervalIntegrable (avg σ) volume 0 T :=
    intervalIntegrable_relaxed_average hT hF σ γ
  have hb (σ : RLaw) : IntervalIntegrable (b σ) volume 0 T := (hi σ).sub (hi ρ)
  have hlin (d : D) : ∃! v, lin d v := by
    obtain ⟨v, hv, hu⟩ := exists_unique_affineComparisonSolution hT.le hA (hb d.1) (d.2 : E)
    have he (z : X) : lin d z ↔ IsCaratheodorySolutionOn (fun s ↦ z (cl s))
        (fun s x ↦ A s x + b d.1 s) 0 d.2 (Icc 0 T) := by
      constructor
      · intro hz t ht
        simpa [cl, projIcc_of_mem hT.le ht] using hz ⟨t, ht⟩
      · intro hz t
        simpa [cl, projIcc_of_mem hT.le t.2] using hz t t.2
    exact ⟨v, (he v).2 hv, fun z hz ↦ hu z ((he z).1 hz)⟩
  choose v hv huv using hlin
  let K : Set X := Set.range v
  have hzero : (0 : X) ∈ K := by
    refine ⟨(ρ, 0), (huv (ρ, 0) 0 ?_).symm⟩
    intro t
    have hz (s : ControlTime T) : (0 : X) s = 0 := rfl
    simp [hz, b]
  have hconv : Convex ℝ K := by
    rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ a d ha hd had
    obtain ⟨ξ, hξ⟩ := exists_relaxedPath_average_mix hT hF σ.1 τ.1 ha hd had
    let r : D := (ξ, a • σ.2 + d • τ.2)
    refine ⟨r, (huv r _ ?_).symm⟩
    intro t
    change (a • v σ + d • v τ) t =
      ((a • σ.2 + d • τ.2 : S₀) : E) + ∫ s in 0..(t : ℝ),
        A s ((a • v σ + d • v τ) (cl s)) + b ξ s
    have ht : (t : ℝ) ∈ uIcc (0 : ℝ) T := by simp [uIcc_of_le hT.le]
    have hσ : IntervalIntegrable (fun s ↦ a • (A s (v σ (cl s)) + b σ.1 s)) volume 0 t :=
      ((jointPathResponse_integrable hT.le hA (v σ) (hb σ.1)).mono_set
        (uIcc_subset_uIcc_left ht)).smul a
    have hτ : IntervalIntegrable (fun s ↦ d • (A s (v τ (cl s)) + b τ.1 s)) volume 0 t :=
      ((jointPathResponse_integrable hT.le hA (v τ) (hb τ.1)).mono_set
        (uIcc_subset_uIcc_left ht)).smul d
    rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
      hv σ t, hv τ t, smul_add, smul_add, add_add_add_comm, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_smul, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_smul, ← intervalIntegral.integral_add hσ hτ,
      intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc le_rfl t.2.2))
      (hξ γ)] with s hξs
    change avg ξ s = a • avg σ.1 s + d • avg τ.1 s at hξs
    have hbalance : a • avg ρ s + d • avg ρ s = avg ρ s := by rw [← add_smul, had, one_smul]
    have hbξ : b ξ s = a • b σ.1 s + d • b τ.1 s := by
      change avg ξ s - avg ρ s = a • (avg σ.1 s - avg ρ s) + d • (avg τ.1 s - avg ρ s)
      rw [hξs]
      conv_lhs => rw [← hbalance]
      simp only [smul_sub]
      abel
    have he : (a • v σ + d • v τ) (cl s) = a • v σ (cl s) + d • v τ (cl s) := rfl
    rw [hbξ, he, map_add, map_smul, map_smul, smul_add, smul_add]
    abel
  let C := pathReadout κ g hg
  let DC := pathReadoutDerivative κ Dg hDg γ
  let ev := (ContinuousMap.evalCLM ℝ (M := E) start).prod
    (ContinuousMap.evalCLM ℝ (M := E) finish)
  let J₀ (z : X) := J (ev z)
  let H₀ (z : X) := H (ev z)
  let DJ := J'.comp ev
  let DH := H'.comp ev
  have hCg : C γ ≤ 0 := hfeas
  have hC : HasFDerivAt C DC γ := (hasStrictFDerivAt_pathReadout κ g Dg hg hDg hgd γ).hasFDerivAt
  have hJ₀ : HasFDerivAt J₀ DJ γ := hJ.comp γ ev.hasFDerivAt
  have hH₀ : HasStrictFDerivAt H₀ DH γ := hH.comp γ ev.hasStrictFDerivAt
  have hopt₀ : IsLocalMinOn J₀ {z | (z ∈ S ∧ H₀ z = H₀ γ) ∧ C z ≤ 0} γ := by
    filter_upwards [hopt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz'
    exact hz hz'.2 hz'.1.1 hz'.1.2
  have hRange' : (0 : Y) ∈ interior (DH '' K) := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hRange] with y hy
    obtain ⟨σ, w, p, hp, he⟩ := hy
    have heq : p = v (σ, w) := huv (σ, w) p hp
    exact ⟨p, ⟨(σ, w), heq.symm⟩, he⟩
  have hcmp : ∀ d ∈ K, DH d = 0 → (∃ ε > 0, ∀ q, C γ q + DC d q ≤ -ε) → 0 ≤ DJ d := by
    rintro _ ⟨d, rfl⟩ ht ⟨ε, hε, hεs⟩
    have hs : ∀ q, g (q, γ (κ q)) + Dg (q, γ (κ q)) (v d (κ q)) ≤ -ε := by
      simpa only [C, DC, pathReadout_apply, pathReadoutDerivative_apply] using hεs
    obtain ⟨curve, hbase, hcurve, hactual⟩ :=
      (hslice d.1 d.2 (v d) (hv d) ht ⟨ε, hε, hs⟩).exists_endpointLevel_curve hH₀ hR ht
    exact costDerivative_nonneg_of_uniformInward_curve hJ₀ hC hCg hopt₀ hbase hcurve
      hactual hε hεs
  obtain ⟨σ, w₀, w, hw, hwEq, hwin⟩ := hinward
  let d₀ : D := (σ, w₀)
  have hev : w = v d₀ := huv d₀ w hw
  rw [hev] at hwin hwEq
  have hwin' : ∀ q, C γ q = 0 → DC (v d₀) q < 0 := by
    simpa only [C, DC, pathReadout_apply, pathReadoutDerivative_apply] using hwin
  obtain ⟨α, l, μ, hα, hμ, hcomp, hsupp, hstat⟩ :=
    exists_normal_pathConstraint_multipliers_of_responseRange K hconv hzero (C γ) hCg DJ DH DC
      hRange' ⟨v d₀, ⟨d₀, rfl⟩, hwEq, hwin'⟩ hcmp
  let : IsFiniteMeasure μ := hμ
  let n (q : Ω) := Dg (q, γ (κ q))
  have hn : Continuous n := hDg.comp (continuous_id.prodMk (γ.continuous.comp κ.continuous))
  have hinit (d : D) : v d start = (d.2 : E) := by
    simpa [start, timeZero] using hv d start
  let L : (E × E) →L[ℝ] ℝ := α • J' + l.comp H'
  let terminal := L.comp (inr ℝ E E)
  obtain ⟨p, hp, hpair⟩ := exists_pathConstraintAdjoint_initialPairing_of_intervalIntegrable
    hT.le κ κ.continuous n hn μ A hA terminal (b ∘ Prod.fst) v (fun d ↦ hb d.1)
    (fun d t ↦ by
      change v d t = v d start + ∫ s in 0..(t : ℝ), A s (v d (cl s)) + b d.1 s
      rw [hinit d]
      exact hv d t)
  let initial : E →L[ℝ] ℝ := Function.leftLim p 0 + L.comp (inl ℝ E E)
  have hstat' (d : D) : 0 ≤ initial (d.2 : E) + ∫ s in Icc (0 : ℝ) T, p s (b d.1 s) := by
    have h := hpair d
    change terminal (v d finish) + (∫ q, n q (v d (κ q)) ∂μ) =
      Function.leftLim p 0 (v d start) + ∫ s in Icc (0 : ℝ) T, p s (b d.1 s) at h
    rw [hinit d] at h
    have hl := hstat (v d) ⟨d, rfl⟩
    have hobj : α * DJ (v d) + l (DH (v d)) = L (v d start, v d finish) := rfl
    have hsplit : L (v d start, v d finish) = L (v d start, 0) + L (0, v d finish) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hread : (fun q ↦ DC (v d) q) = fun q ↦ n q (v d (κ q)) := by
      funext q
      exact pathReadoutDerivative_apply κ Dg hDg γ (v d) q
    rw [hobj, hsplit, hread, hinit d] at hl
    change L (0, v d finish) + _ = _ at h
    change 0 ≤ Function.leftLim p 0 (d.2 : E) + L ((d.2 : E), 0) + _
    linarith only [h, hl]
  have hInitial (w : E) (hw : w ∈ S₀) : initial w = 0 := by
    have hpw : 0 ≤ initial w := by simpa [b] using hstat' (ρ, ⟨w, hw⟩)
    have hnw : 0 ≤ initial (-w) := by simpa [b] using hstat' (ρ, ⟨-w, S₀.neg_mem hw⟩)
    rw [map_neg, neg_nonneg] at hnw
    exact le_antisymm hnw hpw
  refine ⟨α, l, μ, p, hα, hμ, hcomp, hsupp, hp, ?_, ?_⟩
  · intro w hw
    have he := hInitial w hw
    change Function.leftLim p 0 w + (α * J' (w, 0) + l (H' (w, 0))) = 0 at he
    simpa only [add_assoc] using he
  · let Ham (t : ControlTime T) (u : U) := p t (F (γ t) u)
    have hpν : Integrable (fun t : ControlTime T ↦ p t) ν.toMeasure := by
      have hmap : Integrable p ((horizonVolume T).map ((↑) : ControlTime T → ℝ)) := by
        rw [map_horizonVolume]
        exact hp.integrable
      have hh : Integrable (fun t : ControlTime T ↦ p t) (horizonVolume T) :=
        (MeasurableEmbedding.subtype_coe measurableSet_Icc).integrable_map_iff.mp hmap
      change Integrable (fun t : ControlTime T ↦ p t) ((ENNReal.ofReal T)⁻¹ • horizonVolume T)
      refine ⟨hh.aestronglyMeasurable.smul_measure _, ?_⟩
      rw [HasFiniteIntegral, lintegral_smul_measure]
      exact ENNReal.mul_lt_top
        (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hT)) hh.hasFiniteIntegral
    have hFu : Continuous (fun z : ControlTime T × U ↦ F (γ z.1) z.2) :=
      hF.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hFu.continuousOn
    have hIntegrable {f : ControlTime T → E} (hf : AEStronglyMeasurable f ν.toMeasure)
        (hfb : ∀ t, ‖f t‖ ≤ B) : Integrable (fun t : ControlTime T ↦ p t (f t)) ν.toMeasure :=
      (hpν.norm.mul_const B).mono'
        ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          (hpν.aestronglyMeasurable.prodMk hf))
        (Eventually.of_forall fun t ↦ ((p t).le_opNorm (f t)).trans
          (mul_le_mul_of_nonneg_left (hfb t) (norm_nonneg _)))
    have hcontinuous (t : ControlTime T) : Continuous (fun u ↦ F (γ t) u) :=
      hFu.comp (continuous_const.prodMk continuous_id)
    have havg_eq (σ : RLaw) (t : ControlTime T) :
        (∫ u, Ham t u ∂σ.kernel t) = p t (∫ u, F (γ t) u ∂σ.kernel t) :=
      (p t).integral_comp_comm
        ((hcontinuous t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have havg (σ : RLaw) : Integrable (fun t ↦ ∫ u, Ham t u ∂σ.kernel t) ν.toMeasure := by
      simp only [havg_eq]
      exact hIntegrable (σ.stronglyMeasurable_average hFu.stronglyMeasurable).aestronglyMeasurable
        (fun t ↦ norm_relaxed_average_le (σ.kernel t) (fun u ↦ hB (t,u) (mem_univ _)))
    apply ae_minimum_of_occupationComparisons_of_integrable ν ρ Ham (havg ρ)
      (fun u ↦ hIntegrable ((hFu.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (fun t ↦ hB (t,u) (mem_univ _)))
      (Eventually.of_forall fun t ↦ (p t).continuous.comp (hcontinuous t))
    intro τ
    have hs : 0 ≤ ∫ s in Icc (0 : ℝ) T, p s (b τ s) := by
      simpa only [Submodule.coe_zero, map_zero, zero_add] using hstat' (τ, 0)
    let f (ξ : RLaw) (t : ControlTime T) := ∫ u, Ham t u ∂ξ.kernel t
    have hreal (ξ : RLaw) : IntervalIntegrable (fun s ↦ f ξ (cl s)) volume 0 T := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2
      change Integrable (fun s ↦ f ξ (cl s)) (volume.restrict (Icc 0 T))
      rw [← map_horizonVolume,
        (MeasurableEmbedding.subtype_coe measurableSet_Icc).integrable_map_iff]
      have hcl_eq : (fun s : ℝ ↦ f ξ (cl s)) ∘ (Subtype.val : ControlTime T → ℝ) = f ξ := by
        funext t
        change f ξ (cl t) = f ξ t
        exact congrArg (f ξ) (projIcc_of_mem hT.le t.2)
      rw [hcl_eq, ← scale_horizonProbability T hT]
      exact (havg ξ).smul_measure ENNReal.ofReal_ne_top
    have heq : (∫ s in Icc (0 : ℝ) T, p s (b τ s)) =
        ∫ s in 0..T, f τ (cl s) - f ρ (cl s) := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
      have hcl : (cl s : ℝ) = s := by simp [cl, projIcc_of_mem hT.le (Ioc_subset_Icc_self hst)]
      have hlin' (ξ : RLaw) : f ξ (cl s) = p s (avg ξ s) := by
        have hh := havg_eq ξ (cl s)
        change f ξ (cl s) = p (cl s) (avg ξ s) at hh
        rwa [hcl] at hh
      rw [hlin' τ, hlin' ρ]
      exact map_sub (p s) _ _
    rw [heq, intervalIntegral.integral_sub (hreal τ) (hreal ρ),
      ← integral_horizon_eq_intervalIntegral hT (f τ),
      ← integral_horizon_eq_intervalIntegral hT (f ρ)] at hs
    simp only [smul_eq_mul, sub_nonneg] at hs
    exact (mul_le_mul_iff_right₀ hT).mp (by simpa only [mul_comm T] using hs)

end OptimalControl

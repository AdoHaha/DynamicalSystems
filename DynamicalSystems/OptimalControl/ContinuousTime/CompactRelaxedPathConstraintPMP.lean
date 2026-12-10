/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.IntegrablePathConstraintAdjoint
public import DynamicalSystems.OptimalControl.ContinuousTime.MeasurableOccupationHamiltonian
public import DynamicalSystems.OptimalControl.ContinuousTime.PathConstraintResponseMultipliers
public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedPathConstraintVariation

/-! A normal state-constrained maximum principle for compact relaxed control. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory ProbabilityTheory DynamicalSystems ContinuousLinearMap
open scoped Topology Interval NNReal ENNReal

namespace OptimalControl

variable {E U Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]
  [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] {T : ℝ}

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem relaxedPathResponse_integrable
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

set_option maxHeartbeats 850000 in
-- The proof combines actual radial trajectories, a measure adjoint and measurable localization.
/-- The measure adjoint with a joint endpoint cost has its terminal derivative
at the final endpoint. At the initial endpoint, the sum of the left-limit
costate and the initial cost derivative annihilates all allowed directions. -/
theorem exists_normal_compactRelaxedPathConstraintPMP_jointCost (hT : 0 < T)
    (S₀ : Submodule ℝ E)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (γ : C(Icc 0 T, E)) (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (hγ : IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
      (BoundedContinuousFunction.mkOfCompact γ) ρ)
    (κ : C(Ω, ControlTime T)) (g : Ω × E → ℝ) (hg : Continuous g)
    (Dg : Ω × E → E →L[ℝ] ℝ) (hDg : Continuous Dg)
    (hgd : ∀ q x, HasFDerivAt (fun y ↦ g (q, y)) (Dg (q, x)) x)
    (J : E × E → ℝ) (J' : E × E →L[ℝ] ℝ)
    (hJ : HasFDerivAt J J' (γ (timeZero T hT.le), γ (timeEnd T hT.le)))
    (hfeas : ∀ q, g (q, γ (κ q)) ≤ 0)
    (hopt : ∀ᶠ z : C(Icc 0 T, E) in 𝓝 γ, (∀ q, g (q, z (κ q)) ≤ 0) →
      (∃ σ, IsRelaxedTrajectory hT (fun _ ↦ F) (z (timeZero T hT.le))
        (BoundedContinuousFunction.mkOfCompact z) σ ∧
          z (timeZero T hT.le) - γ (timeZero T hT.le) ∈ S₀) →
      J (γ (timeZero T hT.le), γ (timeEnd T hT.le)) ≤
        J (z (timeZero T hT.le), z (timeEnd T hT.le)))
    (hinward : let cl := projIcc 0 T hT.le
      ∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
        (w : S₀) (v : C(Icc 0 T, E)),
        (∀ t : ControlTime T, v t = (w : E) + ∫ s in 0..(t : ℝ),
          relaxedPathField hT DF ρ s (γ (cl s)) (v (cl s)) +
            (relaxedPathField hT F σ s (γ (cl s)) - relaxedPathField hT F ρ s (γ (cl s)))) ∧
        ∀ q, g (q, γ (κ q)) = 0 → Dg (q, γ (κ q)) (v (κ q)) < 0) :
    ∃ (α : ℝ) (μ : Measure Ω) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ q, g (q, γ (κ q)) ∂μ) = 0 ∧
      μ {q | g (q, γ (κ q)) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint Ω T hT.le κ (fun q ↦ Dg (q, γ (κ q))) μ
        (fun s ↦ relaxedPathField hT DF ρ s (γ (projIcc 0 T hT.le s))) (α • J'.comp (inr ℝ E E)) p ∧
      (∀ w ∈ S₀, Function.leftLim p 0 w + α * J' (w, 0) = 0) ∧
      ∀ᵐ t ∂(horizonProbability T hT).toMeasure, ∀ u,
        (∫ v, p t (F (γ t) v) ∂ρ.kernel t) ≤ p t (F (γ t) u) := by
  classical
  let X := C(Icc 0 T, E)
  let ν := horizonProbability T hT
  let RLaw := RelaxedControl (ControlTime T) U ν
  let cl := projIcc 0 T hT.le
  let A (s : ℝ) := relaxedPathField hT DF ρ s (γ (cl s))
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
      ((relaxedPathResponse_integrable hT.le hA (v σ) (hb σ.1)).mono_set
        (uIcc_subset_uIcc_left ht)).smul a
    have hτ : IntervalIntegrable (fun s ↦ d • (A s (v τ (cl s)) + b τ.1 s)) volume 0 t :=
      ((relaxedPathResponse_integrable hT.le hA (v τ) (hb τ.1)).mono_set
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
  let start := timeZero T hT.le
  let finish := timeEnd T hT.le
  let ev := (ContinuousMap.evalCLM ℝ (M := E) start).prod
    (ContinuousMap.evalCLM ℝ (M := E) finish)
  let J₀ (z : X) := J (ev z)
  let DJ := J'.comp ev
  let S : Set X := {z | ∃ σ, IsRelaxedTrajectory hT (fun _ ↦ F) (z (timeZero T hT.le))
    (BoundedContinuousFunction.mkOfCompact z) σ ∧
      z (timeZero T hT.le) - γ (timeZero T hT.le) ∈ S₀}
  have hCg : C γ ≤ 0 := hfeas
  have hC : HasFDerivAt C DC γ := (hasStrictFDerivAt_pathReadout κ g Dg hg hDg hgd γ).hasFDerivAt
  have hJ₀ : HasFDerivAt J₀ DJ γ := hJ.comp γ ev.hasFDerivAt
  have hopt₀ : IsLocalMinOn J₀ {z | z ∈ S ∧ C z ≤ 0} γ := by
    filter_upwards [hopt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz'
    exact hz hz'.2 hz'.1
  have hcmp : ∀ d ∈ K, (∃ ε > 0, ∀ q, C γ q + DC d q ≤ -ε) → 0 ≤ DJ d := by
    rintro _ ⟨d, rfl⟩ ⟨ε, hε, hεs⟩
    obtain ⟨curve, w, hw₀, hw, hactual, hwlin⟩ :=
      exists_relaxedPath_radial_initialFirstVariation hT hF hDF hder γ ρ d.1 hγ d.2
    have hev : w = v d := huv d w hwlin
    rw [← hev] at hεs ⊢
    have hS : ∀ᶠ h in 𝓝[Ioi (0 : ℝ)] 0, curve h ∈ S := by
      filter_upwards [hactual] with h hh
      obtain ⟨σ, hσ⟩ := hh
      have he : curve h (timeZero T hT.le) = γ (timeZero T hT.le) + h • (d.2 : E) := by
        simpa [Ioc_self, empty_prod] using hσ (timeZero T hT.le)
      refine ⟨σ, he.symm ▸ hσ, ?_⟩
      rw [he, add_sub_cancel_left]
      exact S₀.smul_mem h d.2.2
    exact costDerivative_nonneg_of_uniformInward_curve hJ₀ hC hCg hopt₀ hw₀ hw hS hε hεs
  obtain ⟨σ, w₀, w, hw, hwin⟩ := hinward
  let d₀ : D := (σ, w₀)
  have hev : w = v d₀ := huv d₀ w hw
  rw [hev] at hwin
  have hwin' : ∀ q, C γ q = 0 → DC (v d₀) q < 0 := by
    simpa only [C, DC, pathReadout_apply, pathReadoutDerivative_apply] using hwin
  let DH : X →L[ℝ] PUnit.{1} := 0
  let L : PUnit.{1} →L[ℝ] X := 0
  obtain ⟨α, l, μ, hα, hμ, hcomp, hsupp, hstat⟩ :=
    exists_normal_pathConstraint_multipliers_of_responses K hconv hzero (C γ) hCg DJ DH DC L
      (fun _ ↦ Subsingleton.elim _ _) (Eventually.of_forall fun _ ↦ by simpa [L] using hzero)
      ⟨v d₀, ⟨d₀, rfl⟩, by simp [DH], hwin'⟩ (fun d hd _ hs ↦ hcmp d hd hs)
  let : IsFiniteMeasure μ := hμ
  let n (q : Ω) := Dg (q, γ (κ q))
  have hn : Continuous n := hDg.comp (continuous_id.prodMk (γ.continuous.comp κ.continuous))
  have hinit (d : D) : v d (timeZero T hT.le) = (d.2 : E) := by
    simpa [timeZero] using hv d (timeZero T hT.le)
  let terminal := α • J'.comp (inr ℝ E E)
  obtain ⟨p, hp, hpair⟩ := exists_pathConstraintAdjoint_initialPairing_of_intervalIntegrable
    hT.le κ κ.continuous n hn μ A hA terminal (b ∘ Prod.fst) v (fun d ↦ hb d.1)
    (fun d t ↦ by
      change v d t = v d (timeZero T hT.le) + ∫ s in 0..(t : ℝ), A s (v d (cl s)) + b d.1 s
      rw [hinit d]
      exact hv d t)
  let initial : E →L[ℝ] ℝ := Function.leftLim p 0 + α • J'.comp (inl ℝ E E)
  have hstat' (d : D) : 0 ≤ initial (d.2 : E) + ∫ s in Icc (0 : ℝ) T, p s (b d.1 s) := by
    have h := hpair d
    change terminal (v d finish) + (∫ q, n q (v d (κ q)) ∂μ) =
      Function.leftLim p 0 (v d (timeZero T hT.le)) + ∫ s in Icc (0 : ℝ) T, p s (b d.1 s) at h
    rw [hinit d] at h
    have hl := hstat (v d) ⟨d, rfl⟩
    have hz : l (DH (v d)) = 0 := by
      rw [show DH (v d) = 0 from rfl, map_zero]
    rw [hz, add_zero] at hl
    have hj : DJ (v d) = J' (v d start, 0) + J' (0, v d finish) := by
      change J' (v d start, v d finish) = _
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hread : (fun q ↦ DC (v d) q) = fun q ↦ n q (v d (κ q)) := by
      funext q
      exact pathReadoutDerivative_apply κ Dg hDg γ (v d) q
    rw [hj, hread, hinit d] at hl
    change α * J' (0, v d finish) + _ = _ at h
    change 0 ≤ Function.leftLim p 0 (d.2 : E) + α * J' ((d.2 : E), 0) + _
    linarith only [h, hl]
  have hInitial (w : E) (hw : w ∈ S₀) : initial w = 0 := by
    have hpw : 0 ≤ initial w := by simpa [b] using hstat' (ρ, ⟨w, hw⟩)
    have hnw : 0 ≤ initial (-w) := by simpa [b] using hstat' (ρ, ⟨-w, S₀.neg_mem hw⟩)
    rw [map_neg, neg_nonneg] at hnw
    exact le_antisymm hnw hpw
  refine ⟨α, μ, p, hα, hμ, hcomp, hsupp, hp, fun w hw ↦ hInitial w hw, ?_⟩
  let H (t : ControlTime T) (u : U) := p t (F (γ t) u)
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
      (∫ u, H t u ∂σ.kernel t) = p t (∫ u, F (γ t) u ∂σ.kernel t) :=
    (p t).integral_comp_comm
      ((hcontinuous t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have havg (σ : RLaw) : Integrable (fun t ↦ ∫ u, H t u ∂σ.kernel t) ν.toMeasure := by
    simp only [havg_eq]
    exact hIntegrable (σ.stronglyMeasurable_average hFu.stronglyMeasurable).aestronglyMeasurable
      (fun t ↦ norm_relaxed_average_le (σ.kernel t) (fun u ↦ hB (t,u) (mem_univ _)))
  apply ae_minimum_of_occupationComparisons_of_integrable ν ρ H (havg ρ)
    (fun u ↦ hIntegrable ((hFu.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun t ↦ hB (t,u) (mem_univ _)))
    (Eventually.of_forall fun t ↦ (p t).continuous.comp (hcontinuous t))
  intro τ
  have hs : 0 ≤ ∫ s in Icc (0 : ℝ) T, p s (b τ s) := by
    simpa only [Submodule.coe_zero, map_zero, zero_add] using hstat' (τ, 0)
  let f (ξ : RLaw) (t : ControlTime T) := ∫ u, H t u ∂ξ.kernel t
  have hreal (ξ : RLaw) : IntervalIntegrable (fun s ↦ f ξ (cl s)) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2
    change Integrable (fun s ↦ f ξ (cl s)) (volume.restrict (Icc 0 T))
    rw [← map_horizonVolume, (MeasurableEmbedding.subtype_coe measurableSet_Icc).integrable_map_iff]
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


/-- A compact relaxed local minimum with an affine initial-state subspace has a
normal measure adjoint. Its initial left-limit covector annihilates the allowed
initial directions, accounting for path-constraint mass at time zero. -/
theorem exists_normal_compactRelaxedPathConstraintPMP_initialSubspace (hT : 0 < T)
    (S₀ : Submodule ℝ E)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (γ : C(Icc 0 T, E)) (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (hγ : IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
      (BoundedContinuousFunction.mkOfCompact γ) ρ)
    (κ : C(Ω, ControlTime T)) (g : Ω × E → ℝ) (hg : Continuous g)
    (Dg : Ω × E → E →L[ℝ] ℝ) (hDg : Continuous Dg)
    (hgd : ∀ q x, HasFDerivAt (fun y ↦ g (q, y)) (Dg (q, x)) x)
    (J : E → ℝ) (J' : E →L[ℝ] ℝ) (hJ : HasFDerivAt J J' (γ (timeEnd T hT.le)))
    (hfeas : ∀ q, g (q, γ (κ q)) ≤ 0)
    (hopt : ∀ᶠ z : C(Icc 0 T, E) in 𝓝 γ, (∀ q, g (q, z (κ q)) ≤ 0) →
      (∃ σ, IsRelaxedTrajectory hT (fun _ ↦ F) (z (timeZero T hT.le))
        (BoundedContinuousFunction.mkOfCompact z) σ ∧
          z (timeZero T hT.le) - γ (timeZero T hT.le) ∈ S₀) →
      J (γ (timeEnd T hT.le)) ≤ J (z (timeEnd T hT.le)))
    (hinward : let cl := projIcc 0 T hT.le
      ∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
        (w : S₀) (v : C(Icc 0 T, E)),
        (∀ t : ControlTime T, v t = (w : E) + ∫ s in 0..(t : ℝ),
          relaxedPathField hT DF ρ s (γ (cl s)) (v (cl s)) +
            (relaxedPathField hT F σ s (γ (cl s)) - relaxedPathField hT F ρ s (γ (cl s)))) ∧
        ∀ q, g (q, γ (κ q)) = 0 → Dg (q, γ (κ q)) (v (κ q)) < 0) :
    ∃ (α : ℝ) (μ : Measure Ω) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ q, g (q, γ (κ q)) ∂μ) = 0 ∧
      μ {q | g (q, γ (κ q)) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint Ω T hT.le κ (fun q ↦ Dg (q, γ (κ q))) μ
        (fun s ↦ relaxedPathField hT DF ρ s (γ (projIcc 0 T hT.le s))) (α • J') p ∧
      (∀ w ∈ S₀, Function.leftLim p 0 w = 0) ∧
      ∀ᵐ t ∂(horizonProbability T hT).toMeasure, ∀ u,
        (∫ v, p t (F (γ t) v) ∂ρ.kernel t) ≤ p t (F (γ t) u) := by
  let snd := ContinuousLinearMap.snd ℝ E E
  have hJD : HasFDerivAt (fun z : E × E ↦ J z.2) (J'.comp snd)
      (γ (timeZero T hT.le), γ (timeEnd T hT.le)) :=
    hJ.comp (γ (timeZero T hT.le), γ (timeEnd T hT.le)) snd.hasFDerivAt
  obtain ⟨α, μ, p, hα, hμ, hcomp, hsupp, hp, hinit, hmin⟩ :=
    exists_normal_compactRelaxedPathConstraintPMP_jointCost hT S₀ hF hDF hder γ ρ hγ κ
      g hg Dg hDg hgd (fun z ↦ J z.2) (J'.comp snd) hJD hfeas hopt hinward
  have hterm : (J'.comp snd).comp (inr ℝ E E) = J' := by ext x; rfl
  rw [hterm] at hp
  refine ⟨α, μ, p, hα, hμ, hcomp, hsupp, hp, ?_, hmin⟩
  intro w hw
  simpa [snd] using hinit w hw

/-- A fixed-initial-state relaxed local minimum on an arbitrary compact action
space has a normal measure adjoint and minimizes the original Hamiltonian almost
everywhere. The active constraints require a single inward linearized response
from an admissible relaxed comparison law. -/
theorem exists_normal_compactRelaxedPathConstraintPMP (hT : 0 < T)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (γ : C(Icc 0 T, E)) (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (hγ : IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
      (BoundedContinuousFunction.mkOfCompact γ) ρ)
    (κ : C(Ω, ControlTime T)) (g : Ω × E → ℝ) (hg : Continuous g)
    (Dg : Ω × E → E →L[ℝ] ℝ) (hDg : Continuous Dg)
    (hgd : ∀ q x, HasFDerivAt (fun y ↦ g (q, y)) (Dg (q, x)) x)
    (J : E → ℝ) (J' : E →L[ℝ] ℝ) (hJ : HasFDerivAt J J' (γ (timeEnd T hT.le)))
    (hfeas : ∀ q, g (q, γ (κ q)) ≤ 0)
    (hopt : ∀ᶠ z : C(Icc 0 T, E) in 𝓝 γ, (∀ q, g (q, z (κ q)) ≤ 0) →
      (∃ σ, IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
        (BoundedContinuousFunction.mkOfCompact z) σ) →
      J (γ (timeEnd T hT.le)) ≤ J (z (timeEnd T hT.le)))
    (hinward : let cl := projIcc 0 T hT.le
      ∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) (v : C(Icc 0 T, E)),
        (∀ t : ControlTime T, v t = ∫ s in 0..(t : ℝ),
          relaxedPathField hT DF ρ s (γ (cl s)) (v (cl s)) +
            (relaxedPathField hT F σ s (γ (cl s)) - relaxedPathField hT F ρ s (γ (cl s)))) ∧
        ∀ q, g (q, γ (κ q)) = 0 → Dg (q, γ (κ q)) (v (κ q)) < 0) :
    ∃ (α : ℝ) (μ : Measure Ω) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ q, g (q, γ (κ q)) ∂μ) = 0 ∧
      μ {q | g (q, γ (κ q)) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint Ω T hT.le κ (fun q ↦ Dg (q, γ (κ q))) μ
        (fun s ↦ relaxedPathField hT DF ρ s (γ (projIcc 0 T hT.le s))) (α • J') p ∧
      ∀ᵐ t ∂(horizonProbability T hT).toMeasure, ∀ u,
        (∫ v, p t (F (γ t) v) ∂ρ.kernel t) ≤ p t (F (γ t) u) := by
  have hcomparison : ∀ᶠ z : C(Icc 0 T, E) in 𝓝 γ, (∀ q, g (q, z (κ q)) ≤ 0) →
      (∃ σ, IsRelaxedTrajectory hT (fun _ ↦ F) (z (timeZero T hT.le))
        (BoundedContinuousFunction.mkOfCompact z) σ ∧
          z (timeZero T hT.le) - γ (timeZero T hT.le) ∈ (⊥ : Submodule ℝ E)) →
      J (γ (timeEnd T hT.le)) ≤ J (z (timeEnd T hT.le)) := by
    filter_upwards [hopt] with z hz hfeas' htraj
    obtain ⟨σ, hσ, he⟩ := htraj
    have heq : z (timeZero T hT.le) - γ (timeZero T hT.le) = 0 := by simpa using he
    exact hz hfeas' ⟨σ, (sub_eq_zero.mp heq) ▸ hσ⟩
  obtain ⟨σ, v, hv, hi⟩ := hinward
  obtain ⟨α, μ, p, hα, hμ, hcomp, hsupp, hp, _, hminimum⟩ :=
    exists_normal_compactRelaxedPathConstraintPMP_initialSubspace hT ⊥ hF hDF hder γ ρ hγ κ
      g hg Dg hDg hgd J J' hJ hfeas hcomparison ⟨σ, 0, v, by simpa using hv, hi⟩
  exact ⟨α, μ, p, hα, hμ, hcomp, hsupp, hp, hminimum⟩

end OptimalControl

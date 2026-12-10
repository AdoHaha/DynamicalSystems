/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedBolzaPMP
public import DynamicalSystems.OptimalControl.ContinuousTime.NominalSignedMixture
public import DynamicalSystems.OptimalControl.ContinuousTime.NominalFreeInitialMayerPMP

/-!
# Fixed-horizon Bolza necessary conditions under nominal differentiability
-/

public section

open Set Filter MeasureTheory ContinuousLinearMap DynamicalSystems
open scoped Interval Topology RealInnerProductSpace

namespace OptimalControl.FiniteRelaxedAdmissiblePair

variable {E M U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  {P : FiniteRelaxedBolzaData E U}
  (ref : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P)

set_option maxHeartbeats 1000000 in
-- The signed-family construction elaborates operators on the Hilbert product and path space.
set_option maxSynthPendingDepth 20 in
/-- The fixed-horizon relaxed Bolza minimum gives the Mayer adjoint and
Hamiltonian inequalities under integrable pointwise spatial derivative bounds.
The signed comparison endpoints are differentiated at the nominal parameter.
The objective and equality are also differentiated only at the nominal endpoints. -/
theorem exists_mayerPMP_of_bolzaMinimum_nominal
    (hstateGraph : ∀ t x y v, (t, x, v) ∈ P.controlGraph → (t, y, v) ∈ P.controlGraph)
    (hf : Measurable P.dynamics) (hc : Measurable P.runningCost)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P,
      q.startTime = ref.startTime → q.endTime = ref.endTime → ref.objective ≤ q.objective)
    (r : ℝ) (hr : 0 < r)
    (htube : ∀ t ∈ Icc (ref.startTime : ℝ) ref.endTime, ∀ x ∈ Metric.ball (ref.path t) r,
      (t, x) ∈ P.stateDomain)
    (D : ref.MayerComparisonLaw → ℝ → BolzaMayerState E →
      BolzaMayerState E →L[ℝ] BolzaMayerState E)
    (hint : ∀ l : ref.MayerComparisonLaw, ∀ z : ℝ → BolzaMayerState E, Continuous z →
      IntervalIntegrable (fun t ↦ P.mayerLawField l.control t (z t)) volume
        ref.startTime ref.endTime)
    (hDint :
      let x t := ref.mayerReference (projIcc (ref.startTime : ℝ) (ref.endTime : ℝ) ref.time_lt.le t)
      IntervalIntegrable (fun t ↦ D ref.mayerComparisonReference t (x t)) volume
        ref.startTime ref.endTime)
    (B : ℝ → ℝ) (hB : IntervalIntegrable B volume ref.startTime ref.endTime)
    (hB₀ : 0 ≤ᵐ[volume.restrict (Ioc (ref.startTime : ℝ) (ref.endTime : ℝ))] B)
    (hC : ∀ l : ref.MayerComparisonLaw,
      ∀ᵐ t ∂volume.restrict (Ioc (ref.startTime : ℝ) (ref.endTime : ℝ)),
      let z := ref.mayerReference (projIcc (ref.startTime : ℝ) (ref.endTime : ℝ) ref.time_lt.le t)
      let W := Metric.ball z r
      ∀ x ∈ W,
        HasFDerivAt (P.mayerLawField l.control t) (D l t x) x ∧
        ‖D l t x‖ ≤ B t ∧ ‖P.mayerLawField l.control t x‖ ≤ B t)
    (G : BolzaMayerState E × BolzaMayerState E → M)
    (DΦ : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] ℝ)
    (DG : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] M)
    (hlevel : ∀ z₀ z₁, G (z₀, z₁) =
      G (ref.mayerReference ⟨ref.startTime, left_mem_Icc.mpr ref.time_lt.le⟩,
        ref.mayerReference ⟨ref.endTime, right_mem_Icc.mpr ref.time_lt.le⟩) →
      ((ref.startTime : ℝ), z₀.fst, (ref.endTime : ℝ), z₁.fst) ∈ P.boundary)
    (hregular : Function.Surjective DG) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let hab := ref.time_lt.le
    let γ := ref.mayerReference
    let x := fun t ↦ γ (projIcc a b hab t)
    let q := (γ ⟨a, left_mem_Icc.mpr hab⟩, γ ⟨b, right_mem_Icc.mpr hab⟩)
    let Φ := P.mayerObjective a b
    let A := fun t ↦ D ref.mayerComparisonReference t (x t)
    (∃ ρ > 0, ContinuousOn G (Metric.ball q ρ)) →
    HasFDerivAt Φ DΦ q → HasFDerivAt G DG q →
    ∃ (c : ℝ) (p : ℝ → BolzaMayerState E), 0 ≤ c ∧ Continuous p ∧
      (c ≠ 0 ∨ p a ≠ 0 ∨ p b ≠ 0) ∧
      IntervalIntegrable (fun t ↦ (A t).adjoint (p t)) volume a b ∧
      (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s)) ∧
      (∀ z, DG z = 0 → ⟪p a, z.1⟫ - ⟪p b, z.2⟫ = c * DΦ z) ∧
      ∀ l : ref.MayerComparisonLaw,
        (∫ t in a..b, ⟪p t, P.mayerLawDifference ref.control l.control t (x t)⟫) ≤ 0 := by
  classical
  intro a b hab γ x q Φ A hGc hΦ' hG'
  let Y := BolzaMayerState E
  let L := ref.MayerComparisonLaw
  let l₀ := ref.mayerComparisonReference
  let law : Y ⊕ L → L := Sum.elim (fun _ ↦ l₀) id
  let F := P.mayerLawField ref.control
  let V (i : Y ⊕ L) := P.mayerLawDifference ref.control (law i).control
  let DV (i : Y ⊕ L) t z := D (law i) t z - D l₀ t z
  let d (i : Y ⊕ L) t := V i t (x t)
  let start : Y ⊕ L → Y := Sum.elim id (fun _ ↦ 0)
  let proj := projIcc a b hab
  let a₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  let b₀ : Icc a b := ⟨b, right_mem_Icc.mpr hab⟩
  let x₀ := γ a₀
  have hD₀ : IntervalIntegrable A volume a b := hDint
  have hF (w : C(Icc a b, Y)) :
      IntervalIntegrable (fun s ↦ F s (w (proj s))) volume a b :=
    hint l₀ _ (w.continuous.comp continuous_projIcc)
  have hV (i : Y ⊕ L) (w : C(Icc a b, Y)) :
      IntervalIntegrable (fun s ↦ V i s (w (proj s))) volume a b :=
    (hint (law i) _ (w.continuous.comp continuous_projIcc)).sub (hF w)
  have hd (i : Y ⊕ L) : IntervalIntegrable (d i) volume a b := hV i γ
  have hd₀ (y : Y) (t : ℝ) : d (Sum.inl y) t = 0 := by
    change F t (x t) - F t (x t) = 0
    exact sub_self _
  choose arcs hArc using fun i ↦
    (exists_unique_affineComparisonSolution hab hD₀ (hd i) (start i)).exists
  let η (i : Y ⊕ L) (t : ℝ) := arcs i (proj t)
  have hstart (i : Y ⊕ L) : η i a = start i :=
    IsCaratheodorySolutionOn.initial (hArc i) a₀.property
  have hηb (i : Y ⊕ L) : η i b = arcs i b₀ :=
    congrArg (arcs i) (projIcc_of_mem hab b₀.property)
  have hvar (i : Y ⊕ L) (t : ℝ) (ht : t ∈ Icc a b) :
      η i t = η i a + ∫ s in a..t, (A s (η i s) + d i s) := by
    rw [hstart]
    exact hArc i t ht
  have hint' (i : Y ⊕ L) : IntervalIntegrable (fun t ↦ A t (η i t) + d i t) volume a b :=
    intervalIntegrable_affineComparisonField hab hD₀ (hd i) (arcs i)
  apply exists_freeInitialMayerPMP_of_nominalEndpointFamilies hab hD₀ q Φ G DΦ DG
    hΦ' hG' hGc hregular η d hint' hvar (fun z ↦ hstart (Sum.inl z))
    (fun z ↦ funext (hd₀ z)) (fun l ↦ hstart (Sum.inr l))
  intro I
  let Z := EuclideanSpace ℝ I
  let J : Z →L[ℝ] Y := ∑ i : I, (EuclideanSpace.proj i).smulRight (η i a)
  have hJ (i : I) : J (EuclideanSpace.single i 1) = η i a := by
    have he (j : I) : EuclideanSpace.proj j (EuclideanSpace.single i (1 : ℝ)) =
        if j = i then 1 else 0 := PiLp.single_apply 2 ℝ i 1 j
    simp only [J, FunLike.coe_sum, Finset.sum_apply, smulRight_apply, he,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hRef : IsCaratheodorySolutionOn (fun s ↦ γ (proj s)) F a x₀ (Icc a b) := by
    have hleft : x a = x₀ := congrArg γ (projIcc_of_mem hab a₀.property)
    rw [← hleft]
    exact ref.mayerReference_solution.2
  have hder : ∀ᵐ s ∂volume.restrict (Ioc a b),
      let W := Metric.ball (γ (proj s)) r
      (∀ y ∈ W, HasFDerivAt (F s) (D l₀ s y) y ∧ ‖D l₀ s y‖ ≤ B s + B s) ∧
      ∀ i : I, ∀ y ∈ W, HasFDerivAt (V i s) (DV i s y) y ∧
        ‖DV i s y‖ ≤ B s + B s ∧ ‖V i s y‖ ≤ B s + B s := by
    have hCi := ae_all_iff.2 (fun i : I ↦ hC (law i))
    filter_upwards [hC l₀, hCi, hB₀] with t h₀ hi hb
    refine ⟨fun z hz ↦ ⟨(h₀ z hz).1, (h₀ z hz).2.1.trans (le_add_of_nonneg_right hb)⟩,
      fun i z hz ↦ ?_⟩
    exact ⟨(hi i z hz).1.sub (h₀ z hz).1,
      (norm_sub_le _ _).trans (add_le_add (hi i z hz).2.1 (h₀ z hz).2.1),
      (norm_sub_le _ _).trans (add_le_add (hi i z hz).2.2 (h₀ z hz).2.2)⟩
  obtain ⟨solve, variation, hsol₀, hvariation, ⟨ρ, hρ, hcont⟩, hactual, hlin⟩ :=
    exists_signedMixture_nominalInitialFirstVariation hab I J γ F V (D l₀) DV hRef
      hF (fun i ↦ hV i) hD₀ r hr (fun s ↦ B s + B s) (hB.add hB) hder
  let ends (θ : Z) := (x₀ + J θ, solve θ b₀)
  let evalB := ContinuousMap.evalCLM ℝ (M := Y) b₀
  let Δ := J.prod (evalB.comp variation)
  have hcompat (i : I) : variation (EuclideanSpace.single i 1) b₀ = η i b := by
    let v := EuclideanSpace.single i (1 : ℝ)
    have hvarsol : IsCaratheodorySolutionOn (fun s ↦ variation v (proj s))
        (fun s y ↦ A s y + d i s) a (start i) (Icc a b) := by
      intro t ht
      change variation v (proj t) = start i + ∫ s in a..t, A s (variation v (proj s)) + d i s
      rw [show proj t = ⟨t, ht⟩ from projIcc_of_mem hab ht, hlin v ⟨t, ht⟩,
        show J v = η i a from hJ i, hstart i]
      congr 1
      apply intervalIntegral.integral_congr
      intro s _
      have he (j : I) : EuclideanSpace.proj j v = if j = i then 1 else 0 :=
        PiLp.single_apply 2 ℝ i 1 j
      simp only [he, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    obtain ⟨_, _, huniq⟩ := exists_unique_affineComparisonSolution hab hD₀ (hd i) (start i)
    rw [hηb i]
    exact congrArg (fun z : C(Icc a b, Y) ↦ z b₀)
      ((huniq (variation v) hvarsol).trans (huniq (arcs i) (hArc i)).symm)
  refine ⟨ends, Δ, ?_, ⟨ρ, hρ, ?_⟩, ?_, ?_, ?_⟩
  · simp [ends, hsol₀, x₀, q, a₀, b₀]
  · exact (continuous_const.add J.continuous).continuousOn.prodMk
      (evalB.continuous.comp_continuousOn hcont)
  · exact (J.hasFDerivAt.const_add x₀).prodMk (evalB.hasFDerivAt.comp _ hvariation)
  · intro i
    exact Prod.ext (hJ i) (hcompat i)
  · have hcmp := ref.signedMixtureMayer_comparison I (fun i ↦ (law i).control)
      (fun i ↦ (law i).measurable_control) (fun i ↦ (law i).graph_mem)
      hstateGraph hf hc hopt r hr htube G hlevel (fun i ↦ η i a)
      (fun i ↦ i.rec (hint l₀) (fun j ↦ hint (law j)))
    have hmap : Tendsto (fun z : Z ↦ (z, solve z)) (𝓝 0) (𝓝 (0, γ)) :=
      (show Tendsto (fun z : Z ↦ z) (𝓝 0) (𝓝 0) from tendsto_id).prodMk_nhds
        (hsol₀ ▸ hvariation.continuousAt.tendsto)
    have hi (z : Z) : signedMixtureInitial I x₀ (fun i ↦ η i a) z = x₀ + J z := by
      simp only [signedMixtureInitial, J, FunLike.coe_sum, Finset.sum_apply, smulRight_apply]
    filter_upwards [hactual, hmap.eventually hcmp] with z hzs hcomp
    intro hz hlevelz
    have hzs' : IsCaratheodorySolutionOn (fun s ↦ solve z (proj s))
        (fun s y ↦ signedMixtureDynamics I F V s (z, y)) a
        (signedMixtureInitial I x₀ (fun i ↦ η i a) z) (Icc a b) := by
      rw [hi]
      exact hzs
    have hlevelz' : G (signedMixtureInitial I x₀ (fun i ↦ η i a) z, solve z b₀) = G q := by
      rw [hi]
      exact hlevelz
    have h := hcomp hz hzs' hlevelz'
    change Φ q ≤ Φ (signedMixtureInitial I x₀ (fun i ↦ η i a) z, solve z b₀) at h
    rw [hi] at h
    exact h

end OptimalControl.FiniteRelaxedAdmissiblePair

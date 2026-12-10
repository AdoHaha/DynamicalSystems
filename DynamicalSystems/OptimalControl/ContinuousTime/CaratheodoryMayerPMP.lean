/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory.FirstVariation
public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory.SmoothIntegral
public import DynamicalSystems.OptimalControl.ContinuousTime.FreeInitialMayerPMP
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mayer necessity from local Carathéodory comparison families

Signed parameter fields define an analytic extension of each finite comparison
family. The local simplex comparison applies only to actual integral
solutions. Pointwise derivatives, their integrable bounds, and the reference
arc construct the endpoint maps used in the necessary multiplier theorem.
-/

public section

open Set Filter MeasureTheory
open scoped Interval Topology ContDiff RealInnerProductSpace NNReal

namespace OptimalControl

open DynamicalSystems

/-- An integrable affine time-dependent field is integrable along continuous arcs. -/
theorem intervalIntegrable_affineComparisonField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E} (hA : IntervalIntegrable A volume a b)
    {d : ℝ → E} (hd : IntervalIntegrable d volume a b) (γ : C(Icc a b, E)) :
    IntervalIntegrable (fun s ↦ A s (γ (projIcc a b hab s)) + d s) volume a b := by
  have hc : Continuous (fun s ↦ γ (projIcc a b hab s)) :=
    γ.continuous.comp continuous_projIcc
  apply IntervalIntegrable.add _ hd
  refine (hA.norm.mul_continuousOn hc.norm.continuousOn).mono_fun' ?_
    (Eventually.of_forall fun s ↦ (A s).le_opNorm _)
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (F := E)).continuous.comp_aestronglyMeasurable₂
    hA.def'.aestronglyMeasurable hc.aestronglyMeasurable

/-- An interval-integrable affine field has a unique continuous Carathéodory solution. -/
theorem exists_unique_affineComparisonSolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E} (hA : IntervalIntegrable A volume a b)
    {d : ℝ → E} (hd : IntervalIntegrable d volume a b) (start : E) :
    ∃! γ : C(Icc a b, E), IsCaratheodorySolutionOn (fun s ↦ γ (projIcc a b hab s))
      (fun s x ↦ A s x + d s) a start (Icc a b) := by
  apply exists_unique_caratheodory_solution_on_Icc _ (fun s ↦ ‖A s‖) hab start
    (intervalIntegrable_affineComparisonField hab hA hd) hA.norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
  filter_upwards with s
  intro x y
  rw [add_sub_add_right_eq_sub, ← map_sub]
  exact (A s).le_opNorm _

section Comparisons

variable {E M K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [DecidableEq K] {a b : ℝ}

/-- Primitive data for one local finite comparison family. Derivatives are
pointwise field derivatives. The comparison premise is about actual integral
solutions with parameters in the simplex and satisfying the endpoint constraint. -/
structure MayerCaratheodoryComparison (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hab : a ≤ b) (I : Finset K) (vertices : I → Z) (domain : Set Z)
    (A : ℝ → E →L[ℝ] E) (q : E × E) (Φ : E × E → ℝ) (G : E × E → M)
    (η d : K → ℝ → E) where
  dynamics : ℝ → Z × E → E
  derivative : ℝ → Z × E → (Z × E) →L[ℝ] E
  reference : C(Icc a b, E)
  initial : Z → E
  initialDerivative : Z →L[ℝ] E
  initial_smooth : ContDiffAt ℝ 1 initial 0
  initial_derivative : HasFDerivAt initial initialDerivative 0
  base : (initial 0, reference ⟨b, right_mem_Icc.mpr hab⟩) = q
  reference_solution : IsCaratheodorySolutionOn (fun t ↦ reference (projIcc a b hab t))
    (fun s x ↦ dynamics s (0, x)) a (initial 0) (Icc a b)
  integrable_field : ∀ p : Z × C(Icc a b, E),
    IntervalIntegrable (fun s ↦ dynamics s (evalParameterPath hab s p)) volume a b
  integrable_derivative : ∀ p : Z × C(Icc a b, E),
    IntervalIntegrable (fun s ↦ derivative s (evalParameterPath hab s p)) volume a b
  radius : ℝ
  radius_pos : 0 < radius
  envelope : ℝ → ℝ
  envelope_integrable : IntervalIntegrable envelope volume a b
  envelope_nonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] envelope
  field_smooth : ∀ᵐ s ∂volume.restrict (Ioc a b),
    let U := Metric.ball (evalParameterPath hab s (0, reference)) radius
    ContinuousOn (derivative s) U ∧
      ∀ x ∈ U, HasStrictFDerivAt (dynamics s) (derivative s x) x ∧ ‖derivative s x‖ ≤ envelope s
  initial_directions : ∀ i : I, initialDerivative (vertices i) = η i a
  field_directions : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ (i : I) (y : E),
    derivative s (evalParameterPath hab s (0, reference)) (vertices i, y) =
      A s y + d i s
  comparison : ∀ᶠ p : Z × C(Icc a b, E) in 𝓝 (0, reference),
    p.1 ∈ domain →
      IsCaratheodorySolutionOn (fun t ↦ p.2 (projIcc a b hab t))
        (fun s x ↦ dynamics s (p.1, x)) a (initial p.1) (Icc a b) →
      G (initial p.1, p.2 ⟨b, right_mem_Icc.mpr hab⟩) = G q →
      Φ q ≤ Φ (initial p.1, p.2 ⟨b, right_mem_Icc.mpr hab⟩)

namespace MayerCaratheodoryComparison

omit [NormedAddCommGroup M] [NormedSpace ℝ M] [DecidableEq K] in
/-- Solve one primitive comparison family and identify the endpoint derivative
by uniqueness of the common linearized equation. -/
theorem exists_endpointFamily {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {hab : a ≤ b} {I : Finset K} {vertices : I → Z} {domain : Set Z}
    {A : ℝ → E →L[ℝ] E} {q : E × E} {Φ : E × E → ℝ} {G : E × E → M}
    {η d : K → ℝ → E}
    (F : MayerCaratheodoryComparison Z hab I vertices domain A q Φ G η d)
    (hA : IntervalIntegrable A volume a b)
    (hηc : ∀ i, ContinuousOn (η i) (Icc a b))
    (hd : ∀ i, IntervalIntegrable (d i) volume a b)
    (hη : ∀ i, ∀ t ∈ Icc a b, η i t = η i a + ∫ s in a..t, (A s (η i s) + d i s)) :
    ∃ (ends : Z → E × E) (D : Z →L[ℝ] E × E),
      ends 0 = q ∧ ContDiffAt ℝ 1 ends 0 ∧ HasFDerivAt ends D 0 ∧
        (∀ i : I, D (vertices i) = (η i a, η i b)) ∧
        ∀ᶠ θ in 𝓝 0, θ ∈ domain →
          G (ends θ) = G q → Φ q ≤ Φ (ends θ) := by
  let X := C(Icc a b, E)
  let proj := projIcc a b hab
  let D₀ (s : ℝ) := F.derivative s (evalParameterPath hab s (0, F.reference))
  have hD₀ : IntervalIntegrable D₀ volume a b := F.integrable_derivative _
  have hVolterraSmooth := contDiffAt_nonlinearVolterra hab F.dynamics F.integrable_field
    (0, F.reference) F.derivative F.integrable_derivative F.envelope_integrable
    F.envelope_nonneg F.radius_pos F.field_smooth
  have hVolterra : HasStrictFDerivAt (nonlinearVolterra hab F.dynamics F.integrable_field)
      (linearizedVolterra hab D₀ hD₀) (0, F.reference) := by
    refine hasStrictFDerivAt_nonlinearVolterra hab F.dynamics F.integrable_field (0, F.reference)
      D₀ hD₀ ?_ F.envelope_integrable F.envelope_nonneg F.radius_pos ?_
    · exact F.field_smooth.mono fun s hs ↦
        (hs.2 _ (Metric.mem_ball_self F.radius_pos)).1
    · filter_upwards [F.field_smooth, F.envelope_nonneg] with s hs h0
      have hLip : LipschitzOnWith (Real.nnabs (F.envelope s)) (F.dynamics s)
          (Metric.ball (evalParameterPath hab s (0, F.reference)) F.radius) := by
        apply (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
          (fun x hx ↦ (hs.2 x hx).1.hasFDerivAt.hasFDerivWithinAt)
        intro x hx
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs, abs_of_nonneg h0]
        exact (hs.2 x hx).2
      intro p hp z hz
      simpa only [dist_eq_norm, Real.coe_nnabs, abs_of_nonneg h0] using hLip.dist_le_mul p hp z hz
  have hinitStrict : HasStrictFDerivAt F.initial F.initialDerivative 0 := by
    rw [← F.initial_derivative.fderiv]
    exact F.initial_smooth.hasStrictFDerivAt one_ne_zero
  obtain ⟨x, V, hx0, hV, hxc, hsol, hlin⟩ :=
    exists_caratheodorySolution_firstVariation hab F.dynamics F.integrable_field
      0 F.reference D₀ hD₀ F.initial F.initialDerivative hinitStrict hVolterra F.reference_solution
  let b₀ : Icc a b := ⟨b, right_mem_Icc.mpr hab⟩
  let ends (z : Z) := (F.initial z, x z b₀)
  let evalB := ContinuousMap.evalCLM ℝ (M := E) b₀
  let D := F.initialDerivative.prod (evalB.comp V)
  have he (z : Z) : ends z = (F.initial z, evalB (x z)) := rfl
  have hcompat (i : I) : V (vertices i) b₀ = η i b := by
    let v : Z := vertices i
    let f (s : ℝ) (z : E) := A s z + d i s
    obtain ⟨y, _, huniq⟩ := exists_unique_affineComparisonSolution hab hA (hd i) (η i a)
    let e : X := ⟨fun t ↦ η i t,
      (hηc i).comp_continuous continuous_subtype_val Subtype.prop⟩
    have heSol : IsCaratheodorySolutionOn (fun t ↦ e (proj t)) f a (η i a) (Icc a b) := by
      intro t ht
      change η i (proj t : ℝ) = η i a + ∫ s in a..t, f s (η i (proj s : ℝ))
      rw [show proj t = ⟨t, ht⟩ from projIcc_of_mem hab ht, hη i t ht]
      congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [show proj s = ⟨s, hs'⟩ from projIcc_of_mem hab hs']
    have hvSol : IsCaratheodorySolutionOn (fun t ↦ V v (proj t)) f a (η i a) (Icc a b) := by
      intro t ht
      change V v (proj t) = η i a + ∫ s in a..t, f s (V v (proj s))
      rw [show proj t = ⟨t, ht⟩ from projIcc_of_mem hab ht, hlin v ⟨t, ht⟩,
        show F.initialDerivative v = η i a from F.initial_directions i]
      congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      apply integral_congr_ae
      have hdir : ∀ᵐ s ∂volume.restrict (Ioc a t), ∀ (i : I) (y : E),
          D₀ s (vertices i, y) = A s y + d i s :=
        ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc le_rfl ht.2))
          F.field_directions
      exact hdir.mono fun s hs ↦ hs i (V v (proj s))
    exact congrArg (fun z : X ↦ z b₀) ((huniq (V v) hvSol).trans (huniq e heSol).symm)
  refine ⟨ends, D, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ends, hx0] using F.base
  · exact F.initial_smooth.prodMk (evalB.contDiff.contDiffAt.comp _
      (hxc F.initial_smooth hVolterraSmooth))
  · exact F.initial_derivative.prodMk (evalB.hasFDerivAt.comp _ hV.hasFDerivAt)
  · intro i
    exact Prod.ext (F.initial_directions i) (hcompat i)
  · have hcont : Tendsto (fun z : Z ↦ (z, x z)) (𝓝 0) (𝓝 (0, F.reference)) := by
      rw [← hx0]
      exact tendsto_id.prodMk_nhds hV.continuousAt.tendsto
    filter_upwards [hsol, hcont.eventually F.comparison] with z hz hcmp
    exact fun hs hG ↦ hcmp hs hz hG

end MayerCaratheodoryComparison

end Comparisons

variable {E M U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [DecidableEq (E ⊕ U)] {a b : ℝ}

/-- Necessary Mayer multipliers from actual locally optimal Carathéodory
comparison families and their primitive pointwise derivatives. -/
theorem exists_freeInitialMayerPMP_of_caratheodoryFamilies
    (hab : a ≤ b) {A : ℝ → E →L[ℝ] E}
    (hA : IntervalIntegrable A volume a b)
    (q : E × E) (Φ : E × E → ℝ) (G : E × E → M)
    (DΦ : E × E →L[ℝ] ℝ) (DG : E × E →L[ℝ] M)
    (hΦ : ContDiffAt ℝ 1 Φ q) (hG : ContDiffAt ℝ 1 G q)
    (hΦ' : HasFDerivAt Φ DΦ q) (hG' : HasFDerivAt G DG q)
    (hregular : Function.Surjective DG)
    (η d : (E ⊕ U) → ℝ → E)
    (hηc : ∀ i, ContinuousOn (η i) (Icc a b))
    (hd : ∀ i, IntervalIntegrable (d i) volume a b)
    (hint : ∀ i, IntervalIntegrable (fun t ↦ A t (η i t) + d i t) volume a b)
    (hvar : ∀ i, ∀ t ∈ Icc a b, η i t = η i a + ∫ s in a..t, (A s (η i s) + d i s))
    (hini : ∀ z, η (Sum.inl z) a = z)
    (hzero : ∀ z, d (Sum.inl z) = 0)
    (hcontrol : ∀ u, η (Sum.inr u) a = 0)
    (families : ∀ I : Finset (E ⊕ U), MayerCaratheodoryComparison (EuclideanSpace ℝ I) hab I
      (fun i ↦ EuclideanSpace.single i 1) (EndpointFamily.comparisonSimplex I) A q Φ G η d) :
    ∃ (c : ℝ) (p : ℝ → E), 0 ≤ c ∧ Continuous p ∧ (c ≠ 0 ∨ p a ≠ 0 ∨ p b ≠ 0) ∧
      IntervalIntegrable (fun t ↦ (A t).adjoint (p t)) volume a b ∧
      (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s)) ∧
      (∀ z : E × E, DG z = 0 → ⟪p a, z.1⟫ - ⟪p b, z.2⟫ = c * DΦ z) ∧
      ∀ u, (∫ t in a..b, ⟪p t, d (Sum.inr u) t⟫) ≤ 0 :=
  exists_freeInitialMayerPMP_of_endpointFamilies hab hA q Φ G DΦ DG hΦ hG hΦ' hG'
    hregular η d hint hvar hini hzero hcontrol
    (fun I ↦ (families I).exists_endpointFamily hA hηc hd hvar)

/-- The linearized comparison arcs themselves can be constructed from the
integrable coefficient and forcing. The family premise need only specify the
initial generator values and the actual local simplex comparisons. -/
theorem exists_freeInitialMayerPMP_of_caratheodoryData
    (hab : a ≤ b) {A : ℝ → E →L[ℝ] E}
    (hA : IntervalIntegrable A volume a b)
    (q : E × E) (Φ : E × E → ℝ) (G : E × E → M)
    (DΦ : E × E →L[ℝ] ℝ) (DG : E × E →L[ℝ] M)
    (hΦ : ContDiffAt ℝ 1 Φ q) (hG : ContDiffAt ℝ 1 G q)
    (hΦ' : HasFDerivAt Φ DΦ q) (hG' : HasFDerivAt G DG q)
    (hregular : Function.Surjective DG)
    (d : (E ⊕ U) → ℝ → E) (hd : ∀ i, IntervalIntegrable (d i) volume a b)
    (hzero : ∀ z, d (Sum.inl z) = 0)
    (families : ∀ η : (E ⊕ U) → ℝ → E,
      (∀ i, η i a = Sum.elim id (fun _ ↦ 0) i) →
      ∀ I : Finset (E ⊕ U), MayerCaratheodoryComparison (EuclideanSpace ℝ I) hab I
        (fun i ↦ EuclideanSpace.single i 1) (EndpointFamily.comparisonSimplex I) A q Φ G η d) :
    ∃ (c : ℝ) (p : ℝ → E), 0 ≤ c ∧ Continuous p ∧ (c ≠ 0 ∨ p a ≠ 0 ∨ p b ≠ 0) ∧
      IntervalIntegrable (fun t ↦ (A t).adjoint (p t)) volume a b ∧
      (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s)) ∧
      (∀ z : E × E, DG z = 0 → ⟪p a, z.1⟫ - ⟪p b, z.2⟫ = c * DΦ z) ∧
      ∀ u, (∫ t in a..b, ⟪p t, d (Sum.inr u) t⟫) ≤ 0 := by
  let start : E ⊕ U → E := Sum.elim id (fun _ ↦ 0)
  choose arcs hsol using fun i ↦
    (exists_unique_affineComparisonSolution hab hA (hd i) (start i)).exists
  let η (i : E ⊕ U) (t : ℝ) := arcs i (projIcc a b hab t)
  have hstart (i : E ⊕ U) : η i a = start i :=
    IsCaratheodorySolutionOn.initial (hsol i) (left_mem_Icc.mpr hab)
  have hvar (i : E ⊕ U) (t : ℝ) (ht : t ∈ Icc a b) :
      η i t = η i a + ∫ s in a..t, (A s (η i s) + d i s) := by
    rw [hstart]
    exact hsol i t ht
  exact exists_freeInitialMayerPMP_of_caratheodoryFamilies
    hab hA q Φ G DΦ DG hΦ hG hΦ' hG' hregular η d
    (fun i ↦ ((arcs i).continuous.comp continuous_projIcc).continuousOn) hd
    (fun i ↦ intervalIntegrable_affineComparisonField hab hA (hd i) (arcs i)) hvar
    (fun z ↦ hstart (Sum.inl z)) hzero (fun u ↦ hstart (Sum.inr u))
    (families η hstart)

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedStateLocalization
public import DynamicalSystems.OptimalControl.ContinuousTime.FrozenBolzaMayerComparisons

/-!
# Analytic data for state-localized frozen Bolza problems

Bounds on a fixed neighborhood of the reference suffice for integrability
along the comparison paths. The original atomic fields are sampled there,
including the nominal atoms on frozen times. State localization keeps
admissible paths and their objectives unchanged.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff NNReal
open DynamicalSystems

namespace OptimalControl

variable {E M U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]

local notation "Y" => BolzaMayerState E
local notation "N" => (Module.finrank ℝ (E × ℝ) + 1)

namespace FiniteRelaxedBolzaData

/-- The state-and-running-cost field with only the physical state as input. -/
noncomputable def bolzaStateField (P : FiniteRelaxedBolzaData E U) (v : ℝ × E × U) : Y :=
  WithLp.toLp 2 (P.dynamics v, P.runningCost v)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [NormedAddCommGroup U] [BorelSpace U] in
theorem measurable_bolzaStateField (P : FiniteRelaxedBolzaData E U)
    (hf : Measurable P.dynamics) (hc : Measurable P.runningCost) : Measurable P.bolzaStateField :=
  Measurable.comp (WithLp.measurable_toLp 2 (E × ℝ)) (hf.prodMk hc)

end FiniteRelaxedBolzaData

section LocalAverages

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- At each time a frozen average uses either the cutoff comparison
atoms or the nominal atoms, with the original simplex weights. -/
noncomputable def frozenBolzaAverage {n : ℕ} (K : Set E) (x₀ : E) (s : Set ℝ)
    (F : ℝ × E × U → Z) (ref u : ℝ → FiniteRelaxedControl n U) (t : ℝ) (x : E) : Z :=
  have := Classical.decPred (· ∈ s)
  let law := s.piecewise u ref t
  ∑ i, law.1 i • F (t, FiniteRelaxedBolzaData.localizedState K x₀ x, law.2 i)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [NormedAddCommGroup U] [BorelSpace U] in
private theorem measurable_frozenBolzaAverage {n : ℕ}
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {K : Set E} (hK : MeasurableSet K) (x₀ : E) {s : Set ℝ} (hs : MeasurableSet s)
    {F : ℝ × E × U → Z} (hF : Measurable F) {ref u : ℝ → FiniteRelaxedControl n U}
    (href : Measurable ref) (hu : Measurable u) :
    Measurable (fun z : ℝ × E ↦ frozenBolzaAverage K x₀ s F ref u z.1 z.2) := by
  classical
  let law := s.piecewise u ref
  have hlaw : Measurable law := hu.piecewise hs href
  let x := FiniteRelaxedBolzaData.localizedState K x₀
  have hx : Measurable x := FiniteRelaxedBolzaData.measurable_localizedState hK x₀
  have h (i : Fin n) : Measurable (fun z : ℝ × E ↦
      (law z.1).1 i • F (z.1, x z.2, (law z.1).2 i)) :=
    (((measurable_pi_apply i).comp hlaw.fst).comp measurable_fst).smul
      (hF.comp (measurable_fst.prodMk ((hx.comp measurable_snd).prodMk
        (((measurable_pi_apply i).comp hlaw.snd).comp measurable_fst))))
  exact Finset.measurable_sum _ fun i _ ↦ h i

omit [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U] in
private theorem norm_simplexRange_le {n : ℕ} {u : FiniteRelaxedControl n U}
    (F : U → Z) {B : ℝ} (hw : ∀ i, 0 ≤ u.1 i) (hs : ∑ i, u.1 i = 1)
    (hB : ∀ i, ‖F (u.2 i)‖ ≤ B) :
    ‖∑ i, u.1 i • F (u.2 i)‖ ≤ B := by
  calc
    ‖∑ i, u.1 i • F (u.2 i)‖ ≤ ∑ i, ‖u.1 i • F (u.2 i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, u.1 i * B := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hB i) (hw i)
    _ = B := by rw [← Finset.sum_mul, hs, one_mul]

end LocalAverages

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace U] [BorelSpace U] in
open Classical in
/-- In a spatially localized frozen problem the actual lifted field
equals the masked average of the original atomic data. -/
theorem FiniteRelaxedBolzaData.mayerVelocity_freezeOutside_localizeState
    (P : FiniteRelaxedBolzaData E U) (K : Set E) (x₀ : E) (s : Set ℝ)
    (ref u : ℝ → FiniteRelaxedControl N U) (r t : ℝ) (z : Y)
    (hu : ∑ i, (u t).1 i = 1) :
    ((P.localizeState K x₀).freezeOutside s ref r).mayerVelocity t z (u t) =
      frozenBolzaAverage K x₀ s P.bolzaStateField ref u t z.fst := by
  rw [((P.localizeState K x₀).mayerVelocity_freezeOutside s ref r t z (u t) hu)]
  by_cases ht : t ∈ s
  · simp only [frozenBolzaAverage, piecewise_eq_of_mem s _ _ ht, ite_eq_left ht,
      mayerVelocity, mayerField, localizeState, bolzaStateField]
  · simp only [frozenBolzaAverage, piecewise_eq_of_notMem s _ _ ht, ite_eq_right ht,
      mayerVelocity, mayerField, localizeState, bolzaStateField]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace U] [BorelSpace U] in
open Classical in
set_option maxSynthPendingDepth 20 in
private theorem frozenAverage_hasFDerivAt_on_open
    (P : FiniteRelaxedBolzaData E U) {K : Set E} (hK : IsOpen K) (x₀ : E) (s : Set ℝ)
    (ref u : ℝ → FiniteRelaxedControl N U) (r t : ℝ)
    (D : ℝ × E × U → E →L[ℝ] Y) (hu : ∑ i, (u t).1 i = 1)
    (hD : ∀ i, ∀ x ∈ K,
      let v := (s.piecewise u ref t).2 i
      HasFDerivAt (fun y ↦ P.bolzaStateField (t, y, v)) (D (t, x, v)) x)
    {z : Y} (hz : z.fst ∈ K) :
    HasFDerivAt
      (fun z' ↦ ((P.localizeState K x₀).freezeOutside s ref r).mayerVelocity t z' (u t))
      ((frozenBolzaAverage K x₀ s D ref u t z.fst).comp (WithLp.fstL (p := 2) ℝ E ℝ)) z := by
  classical
  let law := s.piecewise u ref t
  let fst := WithLp.fstL (p := 2) ℝ E ℝ
  have hderiv (i : Fin N) : HasFDerivAt (fun y : Y ↦
      (law.1 i) • P.bolzaStateField (t, fst y, law.2 i))
      (law.1 i • (D (t, fst z, law.2 i)).comp fst) z := by
    change HasFDerivAt
      (law.1 i • ((fun x ↦ P.bolzaStateField (t, x, law.2 i)) ∘ fst)) _ z
    exact ((hD i (fst z) hz).comp z fst.hasFDerivAt).const_smul (law.1 i)
  have hlocal : ∀ᶠ z' in 𝓝 z, z'.fst ∈ K :=
    (fst.continuous.continuousAt).eventually (hK.mem_nhds hz)
  have heq : (fun z' ↦ ((P.localizeState K x₀).freezeOutside s ref r).mayerVelocity t z' (u t))
      =ᶠ[𝓝 z]
      (fun z' ↦ ∑ i, law.1 i • P.bolzaStateField (t, fst z', law.2 i)) := by
    filter_upwards [hlocal] with y hy
    rw [P.mayerVelocity_freezeOutside_localizeState K x₀ s ref u r t y hu]
    simp only [frozenBolzaAverage, FiniteRelaxedBolzaData.localizedState_eq_of_mem K x₀ hy, law]
    rfl
  have h := (HasFDerivAt.fun_sum fun i _ ↦ hderiv i).congr_of_eventuallyEq heq
  have hD' : ∑ i, law.1 i • (D (t, fst z, law.2 i)).comp fst =
      (frozenBolzaAverage K x₀ s D ref u t z.fst).comp fst := by
    ext y
    simp only [frozenBolzaAverage, FiniteRelaxedBolzaData.localizedState_eq_of_mem K x₀ hz,
      Finset.sum_apply, FunLike.coe_sum, ContinuousLinearMap.comp_apply, smul_apply, law]
    rfl
  rwa [hD'] at h


open Classical in
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U] in
private theorem norm_frozenBolzaAverage_le
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {K : Set E} {x₀ : E} (hx₀ : x₀ ∈ K) {s : Set ℝ} {t : ℝ} {B : ℝ}
    (F : ℝ × E × U → Z) (ref u : ℝ → FiniteRelaxedControl n U)
    (href : (∀ i, 0 ≤ (ref t).1 i) ∧ (∑ i, (ref t).1 i) = 1)
    (hu : (∀ i, 0 ≤ (u t).1 i) ∧ (∑ i, (u t).1 i) = 1)
    (hBref : ∀ x ∈ K, ∀ i, ‖F (t, x, (ref t).2 i)‖ ≤ B)
    (hBu : ∀ x ∈ K, ∀ i, ‖F (t, x, (u t).2 i)‖ ≤ B)
    (x : E) :
    ‖frozenBolzaAverage K x₀ s F ref u t x‖ ≤ B := by
  let y := FiniteRelaxedBolzaData.localizedState K x₀ x
  have hy : y ∈ K := FiniteRelaxedBolzaData.localizedState_mem hx₀ x
  by_cases ht : t ∈ s
  · simpa only [frozenBolzaAverage, piecewise_eq_of_mem s _ _ ht] using
      norm_simplexRange_le (fun v ↦ F (t, y, v)) hu.1 hu.2 (hBu y hy)
  · simpa only [frozenBolzaAverage, piecewise_eq_of_notMem s _ _ ht] using
      norm_simplexRange_le (fun v ↦ F (t, y, v)) href.1 href.2 (hBref y hy)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
set_option maxSynthPendingDepth 20 in
private theorem norm_comp_bolzaFst_le (D : E →L[ℝ] Y) :
    ‖D.comp (WithLp.fstL (p := 2) ℝ E ℝ)‖ ≤ ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  exact (D.le_opNorm z.fst).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le E z) (norm_nonneg _))

set_option maxSynthPendingDepth 20 in
/-- The nominal coefficient evaluates the averaged physical Jacobian at the
reference state and then forgets variations in the auxiliary cost coordinate. -/
noncomputable def bolzaNominalDerivative
    (D : ℝ × E × U → E →L[ℝ] Y) (ξ : ℝ → E)
    (ref : ℝ → FiniteRelaxedControl N U) (t : ℝ) : Y →L[ℝ] Y :=
  (∑ i, (ref t).1 i • D (t, ξ t, (ref t).2 i)).comp (WithLp.fstL (p := 2) ℝ E ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U] in
open Classical in
set_option maxSynthPendingDepth 20 in
private theorem continuousOn_frozenBolzaDerivative
    {K : Set E} (x₀ : E) {s : Set ℝ} (t : ℝ)
    (D : ℝ × E × U → E →L[ℝ] Y) (ref u : ℝ → FiniteRelaxedControl N U)
    (hD : ∀ i, ContinuousOn (fun x ↦ D (t, x, (s.piecewise u ref t).2 i)) K) :
    ContinuousOn (fun z : Y ↦
      (frozenBolzaAverage K x₀ s D ref u t z.fst).comp (WithLp.fstL (p := 2) ℝ E ℝ))
      {z | z.fst ∈ K} := by
  let fst := WithLp.fstL (p := 2) ℝ E ℝ
  let law := s.piecewise u ref t
  have h (i : Fin N) : ContinuousOn
      (fun z : Y ↦ law.1 i • D (t, fst z, law.2 i)) {z | z.fst ∈ K} :=
    ((hD i).const_smul (law.1 i)).comp fst.continuous.continuousOn (fun _ hz ↦ hz)
  have hs : ContinuousOn (fun z : Y ↦ ∑ i, law.1 i • D (t, fst z, law.2 i))
      {z | z.fst ∈ K} := continuousOn_finsetSum _ fun i _ ↦ h i
  have hp : ContinuousOn (fun z : Y ↦ (∑ i, law.1 i • D (t, fst z, law.2 i)).comp fst)
      {z | z.fst ∈ K} := hs.clm_comp continuousOn_const
  refine hp.congr ?_
  intro z hz
  change z.fst ∈ K at hz
  simp only [frozenBolzaAverage, FiniteRelaxedBolzaData.localizedState_eq_of_mem K x₀ hz, law]
  rfl


set_option maxSynthPendingDepth 20 in
/-- Analytic hypotheses concerning only the endpoint cost and the
regular level-set chart. They are separate from the moving-law estimates
derived from the atomic fields below. -/
structure FrozenBolzaEndpointData
    {P : FiniteRelaxedBolzaData E U} (q : FiniteRelaxedAdmissiblePair N P)
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (G : Y × Y → M) (DΦ : (Y × Y) →L[ℝ] ℝ) (DG : (Y × Y) →L[ℝ] M) where
  level : ∀ z₀ z₁, G (z₀, z₁) =
    G (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
      q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩) →
    ((q.startTime : ℝ), z₀.fst, (q.endTime : ℝ), z₁.fst) ∈ P.boundary
  objective_smooth : ContDiffAt ℝ 1 (P.mayerObjective q.startTime q.endTime)
    (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
      q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩)
  endpoint_smooth : ContDiffAt ℝ 1 G
    (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
      q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩)
  objective_derivative : HasFDerivAt (P.mayerObjective q.startTime q.endTime) DΦ
    (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
      q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩)
  endpoint_derivative : HasFDerivAt G DG
    (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
      q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩)

/-- Endpoint data with first derivatives at the reference and continuity
of the equality chart nearby. -/
structure FrozenBolzaNominalEndpointData
    {P : FiniteRelaxedBolzaData E U} (q : FiniteRelaxedAdmissiblePair N P)
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (G : Y × Y → M) (DΦ : (Y × Y) →L[ℝ] ℝ) (DG : (Y × Y) →L[ℝ] M) where
  level : ∀ z₀ z₁, G (z₀, z₁) =
    G (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
      q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩) →
    ((q.startTime : ℝ), z₀.fst, (q.endTime : ℝ), z₁.fst) ∈ P.boundary
  endpoint_continuous : ∃ ρ > 0, ContinuousOn G (Metric.ball
    (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
      q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩) ρ)
  objective_derivative : HasFDerivAt (P.mayerObjective q.startTime q.endTime) DΦ
    (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
      q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩)
  endpoint_derivative : HasFDerivAt G DG
    (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
      q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [BorelSpace U] in
/-- The C¹ endpoint hypotheses include the nominal endpoint hypotheses. -/
theorem FrozenBolzaEndpointData.toNominal
    {P : FiniteRelaxedBolzaData E U} {q : FiniteRelaxedAdmissiblePair N P}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {G : Y × Y → M} {DΦ : (Y × Y) →L[ℝ] ℝ} {DG : (Y × Y) →L[ℝ] M}
    (h : FrozenBolzaEndpointData q G DΦ DG) : FrozenBolzaNominalEndpointData q G DΦ DG := by
  refine ⟨h.level, ?_, h.objective_derivative, h.endpoint_derivative⟩
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (h.endpoint_smooth.eventually (by norm_num))
  exact ⟨r, hr, fun v hv ↦ (hball v hv).continuousAt.continuousWithinAt⟩

set_option maxHeartbeats 1300000 in
-- The bounded cutoff combines measurable law compositions and local Fréchet derivatives.
set_option maxSynthPendingDepth 20 in
private theorem exists_frozenBolzaNominalData_of_atomicBounds_aux
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    (P : FiniteRelaxedBolzaData E U) {K : Set E} (hK : IsOpen K) {x₀ : E} (hx₀ : x₀ ∈ K)
    {Ω : ℝ → Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    {ref : ℝ → FiniteRelaxedControl N U} (href : Measurable ref)
    (r : ℝ) (fallback : ℝ → U)
    (q : FiniteRelaxedAdmissiblePair N
      ((P.localizeState K x₀).freezeOutside (finiteRelaxedBoundedTimes ref r) ref r))
    (hq : q.control = truncateFiniteRelaxedControl ref fallback r)
    {ξ : ℝ → E} (hξ : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime, q.path t = ξ t)
    (hRef : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      (∀ i, 0 ≤ (ref t).1 i) ∧ (∑ i, (ref t).1 i) = 1 ∧ ∀ i, (ref t).2 i ∈ Ω t)
    (ρ : ℝ) (hρ : 0 < ρ)
    (htube : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime, ∀ x ∈ Metric.ball (q.path t) ρ,
      (t, x) ∈ P.stateDomain ∧ x ∈ K)
    (hf : Measurable P.dynamics) (hc : Measurable P.runningCost)
    (D : ℝ × E × U → E →L[ℝ] Y) (hD : Measurable D)
    (hDeriv : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      ∀ u ∈ Ω t, ∀ x ∈ K, HasFDerivAt (fun y ↦ P.bolzaStateField (t, y, u)) (D (t, x, u)) x)
    (B : ℝ → ℝ) (hB : IntegrableOn B (Icc (q.startTime : ℝ) q.endTime))
    (hB₀ : 0 ≤ᵐ[volume.restrict (Icc (q.startTime : ℝ) q.endTime)] B)
    (hCutBound : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      ∀ x ∈ K, ∀ u ∈ Ω t, ‖u‖ ≤ r →
        ‖P.bolzaStateField (t, x, u)‖ ≤ B t ∧ ‖D (t, x, u)‖ ≤ B t)
    (hRefBound : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      ∀ x ∈ K, ∀ i,
        ‖P.bolzaStateField (t, x, (ref t).2 i)‖ ≤ B t ∧ ‖D (t, x, (ref t).2 i)‖ ≤ B t)
    {G : Y × Y → M} {DΦ : (Y × Y) →L[ℝ] ℝ} {DG : (Y × Y) →L[ℝ] M}
    (hEndpoint : FrozenBolzaNominalEndpointData q G DΦ DG) :
    ∃ C : FrozenBolzaNominalData q (bolzaNominalDerivative D ξ ref) G DΦ DG,
      C.radius = ρ ∧
      (∀ l : q.MayerComparisonLaw, ∀ z : ℝ → Y, Continuous z →
        IntervalIntegrable (fun t ↦ C.D l t (z t)) volume q.startTime q.endTime) ∧
      ((∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
        ∀ u ∈ Ω t, ContinuousOn (fun x ↦ D (t, x, u)) K) →
        ∀ l : q.MayerComparisonLaw,
        ∀ᵐ t ∂volume.restrict (Ioc (q.startTime : ℝ) (q.endTime : ℝ)),
          ContinuousOn (C.D l t) (Metric.ball (q.mayerReference
            (projIcc (q.startTime : ℝ) (q.endTime : ℝ) q.time_lt.le t)) ρ)) := by
  classical
  let s := finiteRelaxedBoundedTimes ref r
  let P' := P.localizeState K x₀
  let Pk := P'.freezeOutside s ref r
  let fst := WithLp.fstL (p := 2) ℝ E ℝ
  let a : ℝ := q.startTime
  let b : ℝ := q.endTime
  have hs : MeasurableSet s := measurableSet_finiteRelaxedBoundedTimes href r
  have hclip := FiniteRelaxedBolzaData.measurable_localizedState hK.measurableSet x₀
  have hP' : Measurable P'.dynamics ∧ Measurable P'.runningCost :=
    ⟨hf.comp (measurable_fst.prodMk ((hclip.comp measurable_snd.fst).prodMk measurable_snd.snd)),
      hc.comp (measurable_fst.prodMk ((hclip.comp measurable_snd.fst).prodMk measurable_snd.snd))⟩
  have hPkd : Measurable Pk.dynamics := hP'.1.ite (measurable_fst hs)
    (Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp href.fst).comp measurable_fst).smul
        (hP'.1.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
          (((measurable_pi_apply i).comp href.snd).comp measurable_fst)))))
  have hPkc : Measurable Pk.runningCost := hP'.2.ite (measurable_fst hs)
    (Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp href.fst).comp measurable_fst).mul
        (hP'.2.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
          (((measurable_pi_apply i).comp href.snd).comp measurable_fst)))))
  have hLaw (l : q.MayerComparisonLaw) : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∀ i, 0 ≤ (l.control t).1 i) ∧ (∑ i, (l.control t).1 i) = 1 ∧
        ∀ i, (l.control t).2 i ∈ Ω t ∧ ‖(l.control t).2 i‖ ≤ r :=
    l.graph_mem.mono fun t ht ↦ ⟨ht.1, ht.2.1, fun i ↦
      ⟨(hΩ t _ _).1 (ht.2.2 i).1, (ht.2.2 i).2⟩⟩
  let Dlaw (l : q.MayerComparisonLaw) (t : ℝ) (z : Y) :=
    (frozenBolzaAverage K x₀ s D ref l.control t z.fst).comp fst
  have hBounds (l : q.MayerComparisonLaw) : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ z : Y, ‖Pk.mayerLawField l.control t z‖ ≤ B t ∧ ‖Dlaw l t z‖ ≤ B t := by
    filter_upwards [hLaw l, hRef, hCutBound, hRefBound] with t hl hr hcut hrefB z
    constructor
    · change ‖Pk.mayerVelocity t z (l.control t)‖ ≤ B t
      rw [P.mayerVelocity_freezeOutside_localizeState K x₀ s ref l.control r t z hl.2.1]
      exact norm_frozenBolzaAverage_le hx₀ P.bolzaStateField ref l.control
        ⟨hr.1, hr.2.1⟩ ⟨hl.1, hl.2.1⟩ (fun x hx i ↦ (hrefB x hx i).1)
        (fun x hx i ↦ (hcut x hx _ (hl.2.2 i).1 (hl.2.2 i).2).1) z.fst
    · exact (norm_comp_bolzaFst_le _).trans
        (norm_frozenBolzaAverage_le hx₀ D ref l.control
          ⟨hr.1, hr.2.1⟩ ⟨hl.1, hl.2.1⟩ (fun x hx i ↦ (hrefB x hx i).2)
          (fun x hx i ↦ (hcut x hx _ (hl.2.2 i).1 (hl.2.2 i).2).2) z.fst)
  have hDlaw (l : q.MayerComparisonLaw) (z : ℝ → Y) (hz : Continuous z) :
      IntervalIntegrable (fun t ↦ Dlaw l t (z t)) volume a b := by
    let compFst : (E →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] Y) :=
      (ContinuousLinearMap.compL ℝ Y E Y).flip fst
    have hm : Measurable (fun t ↦ Dlaw l t (z t)) :=
      compFst.continuous.measurable.comp
        ((measurable_frozenBolzaAverage hK.measurableSet x₀ hs hD href l.measurable_control).comp
          (measurable_id.prodMk (fst.continuous.comp hz).measurable))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le q.time_lt.le).2
      (hB.mono' hm.aestronglyMeasurable ((hBounds l).mono fun t ht ↦ (ht (z t)).2))
  refine ⟨{
    dynamics_measurable := hPkd
    runningCost_measurable := hPkc
    radius := ρ
    radius_pos := hρ
    state_tube := htube
    D := Dlaw
    field_integrable := ?_
    derivative_integrable := hDlaw q.mayerComparisonReference _
      (q.mayerReference.continuous.comp continuous_projIcc)
    bound := B
    bound_integrable := (intervalIntegrable_iff_integrableOn_Icc_of_le q.time_lt.le).2 hB
    bound_nonneg := ae_mono (Measure.restrict_mono_set volume Ioc_subset_Icc_self) hB₀
    field_derivative := ?_
    nominal_derivative := ?_
    endpoint_level := hEndpoint.level
    endpoint_continuous := hEndpoint.endpoint_continuous
    objective_derivative := hEndpoint.objective_derivative
    endpoint_derivative := hEndpoint.endpoint_derivative }, rfl, hDlaw, ?_⟩
  · intro l z hz
    have hm : Measurable (fun t ↦ Pk.mayerLawField l.control t (z t)) := by
      change Measurable (fun t ↦ ∑ i, (l.control t).1 i •
        Pk.bolzaStateField (t, fst (z t), (l.control t).2 i))
      exact Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp
        l.measurable_control.fst).smul ((Pk.measurable_bolzaStateField hPkd hPkc).comp
          (measurable_id.prodMk ((fst.continuous.comp hz).measurable.prodMk
            ((measurable_pi_apply i).comp l.measurable_control.snd))))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le q.time_lt.le).2
      (hB.mono' hm.aestronglyMeasurable ((hBounds l).mono fun t ht ↦ (ht (z t)).1))
  · intro l
    apply ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Icc_self : Ioc a b ⊆ Icc a b))
    filter_upwards [hLaw l, hRef, hBounds l, hDeriv, ae_restrict_mem measurableSet_Icc]
      with t hl hr htB htD ht
    let z := q.mayerReference (projIcc a b q.time_lt.le t)
    let W := Metric.ball z ρ
    have hproj : projIcc a b q.time_lt.le t = ⟨t, ht⟩ := projIcc_of_mem _ ht
    have hz : z.fst = q.path t := by simp only [z, hproj, q.mayerReference_fst]
    have hmem {y : Y} (hy : y ∈ W) : y.fst ∈ K := by
      apply (htube t ht y.fst ?_).2
      have hh := (WithLp.dist_fst_le y z).trans_lt (Metric.mem_ball.mp hy)
      simpa only [Metric.mem_ball, hz] using hh
    have hcontrol (i : Fin N) : (s.piecewise l.control ref t).2 i ∈ Ω t := by
      by_cases h : t ∈ s
      · rw [piecewise_eq_of_mem s _ _ h]
        exact (hl.2.2 i).1
      · rw [piecewise_eq_of_notMem s _ _ h]
        exact hr.2.2 i
    refine fun y hy ↦ ?_
    exact ⟨frozenAverage_hasFDerivAt_on_open P hK x₀ s ref l.control r t D hl.2.1
      (fun i x hx ↦ htD _ (hcontrol i) x hx) (hmem hy), (htB y).2, (htB y).1⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hstate := (q.state_mem t ht).2
    have hproj : projIcc a b q.time_lt.le t = ⟨t, ht⟩ := projIcc_of_mem _ ht
    have hz : (q.mayerReference (projIcc a b q.time_lt.le t)).fst = ξ t := by
      rw [hproj, q.mayerReference_fst, hξ t ht]
    have hξt : ξ t ∈ K := hξ t ht ▸ hstate
    have heq : s.piecewise q.control ref t = ref t := by
      by_cases hs' : t ∈ s
      · rw [piecewise_eq_of_mem s _ _ hs', hq]
        exact truncateFiniteRelaxedControl_eq_of_mem hs'
      · exact piecewise_eq_of_notMem s _ _ hs'
    change (frozenBolzaAverage K x₀ s D ref q.control t
      (q.mayerReference (projIcc a b q.time_lt.le t)).fst).comp fst =
        bolzaNominalDerivative D ξ ref t
    simp only [bolzaNominalDerivative, frozenBolzaAverage, hz, heq,
      FiniteRelaxedBolzaData.localizedState_eq_of_mem K x₀ hξt, fst]
  · intro hDcont l
    apply ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Icc_self : Ioc a b ⊆ Icc a b))
    filter_upwards [hLaw l, hRef, hDcont, ae_restrict_mem measurableSet_Icc]
      with t hl hr htD ht
    let z := q.mayerReference (projIcc a b q.time_lt.le t)
    let W := Metric.ball z ρ
    have hproj : projIcc a b q.time_lt.le t = ⟨t, ht⟩ := projIcc_of_mem _ ht
    have hz : z.fst = q.path t := by simp only [z, hproj, q.mayerReference_fst]
    have hmem {y : Y} (hy : y ∈ W) : y.fst ∈ K := by
      apply (htube t ht y.fst ?_).2
      have hh := (WithLp.dist_fst_le y z).trans_lt (Metric.mem_ball.mp hy)
      simpa only [Metric.mem_ball, hz] using hh
    have hcontrol (i : Fin N) : (s.piecewise l.control ref t).2 i ∈ Ω t := by
      by_cases h : t ∈ s
      · rw [piecewise_eq_of_mem s _ _ h]
        exact (hl.2.2 i).1
      · rw [piecewise_eq_of_notMem s _ _ h]
        exact hr.2.2 i
    exact (continuousOn_frozenBolzaDerivative x₀ t D ref l.control
      (fun i ↦ htD _ (hcontrol i))).mono (fun y hy ↦ hmem hy)

set_option maxHeartbeats 1300000 in
-- The bounded cutoff combines measurable law compositions and local Fréchet derivatives.
set_option maxSynthPendingDepth 20 in
/-- Construct the bounded comparison data from local hypotheses on the
original atomic fields. The field and derivative estimates are needed only
on the state neighborhood, for the cutoff controls and for the nominal
atoms. No integrability, derivative, or smoothness of an averaged
comparison law is assumed. -/
theorem exists_frozenBolzaNominalData_of_atomicBounds
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    (P : FiniteRelaxedBolzaData E U) {K : Set E} (hK : IsOpen K) {x₀ : E} (hx₀ : x₀ ∈ K)
    {Ω : ℝ → Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    {ref : ℝ → FiniteRelaxedControl N U} (href : Measurable ref)
    (r : ℝ) (fallback : ℝ → U)
    (q : FiniteRelaxedAdmissiblePair N
      ((P.localizeState K x₀).freezeOutside (finiteRelaxedBoundedTimes ref r) ref r))
    (hq : q.control = truncateFiniteRelaxedControl ref fallback r)
    {ξ : ℝ → E} (hξ : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime, q.path t = ξ t)
    (hRef : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      (∀ i, 0 ≤ (ref t).1 i) ∧ (∑ i, (ref t).1 i) = 1 ∧ ∀ i, (ref t).2 i ∈ Ω t)
    (ρ : ℝ) (hρ : 0 < ρ)
    (htube : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime, ∀ x ∈ Metric.ball (q.path t) ρ,
      (t, x) ∈ P.stateDomain ∧ x ∈ K)
    (hf : Measurable P.dynamics) (hc : Measurable P.runningCost)
    (D : ℝ × E × U → E →L[ℝ] Y) (hD : Measurable D)
    (hDeriv : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      ∀ u ∈ Ω t, ∀ x ∈ K, HasFDerivAt (fun y ↦ P.bolzaStateField (t, y, u)) (D (t, x, u)) x)
    (B : ℝ → ℝ) (hB : IntegrableOn B (Icc (q.startTime : ℝ) q.endTime))
    (hB₀ : 0 ≤ᵐ[volume.restrict (Icc (q.startTime : ℝ) q.endTime)] B)
    (hCutBound : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      ∀ x ∈ K, ∀ u ∈ Ω t, ‖u‖ ≤ r →
        ‖P.bolzaStateField (t, x, u)‖ ≤ B t ∧ ‖D (t, x, u)‖ ≤ B t)
    (hRefBound : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      ∀ x ∈ K, ∀ i,
        ‖P.bolzaStateField (t, x, (ref t).2 i)‖ ≤ B t ∧ ‖D (t, x, (ref t).2 i)‖ ≤ B t)
    {G : Y × Y → M} {DΦ : (Y × Y) →L[ℝ] ℝ} {DG : (Y × Y) →L[ℝ] M}
    (hEndpoint : FrozenBolzaNominalEndpointData q G DΦ DG) :
    Nonempty (FrozenBolzaNominalData q (bolzaNominalDerivative D ξ ref) G DΦ DG) := by
  obtain ⟨C, -, -, -⟩ := exists_frozenBolzaNominalData_of_atomicBounds_aux P hK hx₀ hΩ href
    r fallback q hq hξ hRef ρ hρ htube hf hc D hD hDeriv B hB hB₀ hCutBound hRefBound hEndpoint
  exact ⟨C⟩

set_option maxHeartbeats 1300000 in
-- The bounded cutoff combines measurable law compositions and local Fréchet derivatives.
set_option maxSynthPendingDepth 20 in
/-- Construct the bounded comparison data from local hypotheses on the
original atomic fields. The field and derivative estimates are needed only
on the state neighborhood, for the cutoff controls and for the nominal
atoms. No integrability, derivative, or smoothness of an averaged
comparison law is assumed. -/
theorem exists_frozenBolzaAnalyticData_of_atomicBounds
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    (P : FiniteRelaxedBolzaData E U) {K : Set E} (hK : IsOpen K) {x₀ : E} (hx₀ : x₀ ∈ K)
    {Ω : ℝ → Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    {ref : ℝ → FiniteRelaxedControl N U} (href : Measurable ref)
    (r : ℝ) (fallback : ℝ → U)
    (q : FiniteRelaxedAdmissiblePair N
      ((P.localizeState K x₀).freezeOutside (finiteRelaxedBoundedTimes ref r) ref r))
    (hq : q.control = truncateFiniteRelaxedControl ref fallback r)
    {ξ : ℝ → E} (hξ : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime, q.path t = ξ t)
    (hRef : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      (∀ i, 0 ≤ (ref t).1 i) ∧ (∑ i, (ref t).1 i) = 1 ∧ ∀ i, (ref t).2 i ∈ Ω t)
    (ρ : ℝ) (hρ : 0 < ρ)
    (htube : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime, ∀ x ∈ Metric.ball (q.path t) ρ,
      (t, x) ∈ P.stateDomain ∧ x ∈ K)
    (hf : Measurable P.dynamics) (hc : Measurable P.runningCost)
    (D : ℝ × E × U → E →L[ℝ] Y) (hD : Measurable D)
    (hSmooth : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      ∀ u ∈ Ω t, ContinuousOn (fun x ↦ D (t, x, u)) K ∧
        ∀ x ∈ K, HasFDerivAt (fun y ↦ P.bolzaStateField (t, y, u)) (D (t, x, u)) x)
    (B : ℝ → ℝ) (hB : IntegrableOn B (Icc (q.startTime : ℝ) q.endTime))
    (hB₀ : 0 ≤ᵐ[volume.restrict (Icc (q.startTime : ℝ) q.endTime)] B)
    (hCutBound : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      ∀ x ∈ K, ∀ u ∈ Ω t, ‖u‖ ≤ r →
        ‖P.bolzaStateField (t, x, u)‖ ≤ B t ∧ ‖D (t, x, u)‖ ≤ B t)
    (hRefBound : ∀ᵐ t ∂volume.restrict (Icc (q.startTime : ℝ) q.endTime),
      ∀ x ∈ K, ∀ i,
        ‖P.bolzaStateField (t, x, (ref t).2 i)‖ ≤ B t ∧ ‖D (t, x, (ref t).2 i)‖ ≤ B t)
    {G : Y × Y → M} {DΦ : (Y × Y) →L[ℝ] ℝ} {DG : (Y × Y) →L[ℝ] M}
    (hEndpoint : FrozenBolzaEndpointData q G DΦ DG) :
    Nonempty (FrozenBolzaAnalyticData q (bolzaNominalDerivative D ξ ref) G DΦ DG) := by
  obtain ⟨C, hρC, hDlaw, hC⟩ := exists_frozenBolzaNominalData_of_atomicBounds_aux P hK hx₀ hΩ href
    r fallback q hq hξ hRef ρ hρ htube hf hc D hD
    (hSmooth.mono fun _ h u hu ↦ (h u hu).2) B hB hB₀ hCutBound hRefBound hEndpoint.toNominal
  refine ⟨{
    dynamics_measurable := C.dynamics_measurable
    runningCost_measurable := C.runningCost_measurable
    radius := ρ
    radius_pos := hρ
    state_tube := htube
    D := C.D
    field_integrable := C.field_integrable
    derivative_integrable := hDlaw
    bound := C.bound
    bound_integrable := C.bound_integrable
    bound_nonneg := C.bound_nonneg
    field_smooth := ?_
    nominal_derivative := C.nominal_derivative
    endpoint_level := C.endpoint_level
    objective_smooth := hEndpoint.objective_smooth
    endpoint_smooth := hEndpoint.endpoint_smooth
    objective_derivative := C.objective_derivative
    endpoint_derivative := C.endpoint_derivative }⟩
  intro l
  have hcont := hC (hSmooth.mono fun _ h u hu ↦ (h u hu).1) l
  filter_upwards [hcont, C.field_derivative l] with t hcont hder
  exact ⟨hcont, by simpa only [hρC] using hder⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U] in
set_option maxSynthPendingDepth 20 in
/-- The nominal-atom bounds required by the frozen comparison can be
derived from the bounded value at the reference and the spatial Lipschitz
hypothesis on a bounded open neighborhood. In particular no separate
integrable nominal derivative envelope on that neighborhood is required. -/
theorem exists_nominalBolzaAtomicBound_of_lipschitz
    {P : FiniteRelaxedBolzaData E U} {K : Set E} (hK : IsOpen K)
    (hbounded : Bornology.IsBounded K) {a b : ℝ} {ξ : ℝ → E}
    (hξ : ∀ t ∈ Icc a b, ξ t ∈ K) {ref : ℝ → FiniteRelaxedControl N U}
    {D : ℝ × E × U → E →L[ℝ] Y}
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc a b))
    (hB₀ : 0 ≤ᵐ[volume.restrict (Icc a b)] B)
    (hAtRef : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ i, ‖P.bolzaStateField (t, ξ t, (ref t).2 i)‖ ≤ B t)
    {Λ : ℝ → ℝ≥0} (hΛ : IntegrableOn (fun t ↦ (Λ t : ℝ)) (Icc a b))
    (hLip : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i,
      LipschitzOnWith (Λ t) (fun x ↦ P.bolzaStateField (t, x, (ref t).2 i)) K)
    (hD : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, ∀ x ∈ K,
      HasFDerivAt (fun y ↦ P.bolzaStateField (t, y, (ref t).2 i)) (D (t, x, (ref t).2 i)) x) :
    ∃ B' : ℝ → ℝ, IntegrableOn B' (Icc a b) ∧
      0 ≤ᵐ[volume.restrict (Icc a b)] B' ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x ∈ K, ∀ i,
        ‖P.bolzaStateField (t, x, (ref t).2 i)‖ ≤ B' t ∧ ‖D (t, x, (ref t).2 i)‖ ≤ B' t := by
  obtain ⟨R, hR⟩ := hbounded.exists_norm_le
  let C := 2 * max 0 R + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith [le_max_left (0 : ℝ) R]
  let B' (t : ℝ) := B t + C * Λ t
  refine ⟨B', hB.add (hΛ.const_mul C), ?_, ?_⟩
  · exact hB₀.mono fun t ht ↦ add_nonneg ht (mul_nonneg (by linarith) (Λ t).coe_nonneg)
  · filter_upwards [hB₀, hAtRef, hLip, hD, ae_restrict_mem measurableSet_Icc]
      with t hb ht hl hd hti x hx i
    have hdist : ‖x - ξ t‖ ≤ C := by
      exact (norm_sub_le _ _).trans (by
        dsimp [C]
        linarith [(hR x hx).trans (le_max_right 0 R), (hR _ (hξ t hti)).trans (le_max_right 0 R)])
    have hval := (hl i).norm_sub_le hx (hξ t hti)
    constructor
    · calc
        ‖P.bolzaStateField (t, x, (ref t).2 i)‖ ≤
            ‖P.bolzaStateField (t, ξ t, (ref t).2 i)‖ +
            ‖P.bolzaStateField (t, x, (ref t).2 i) - P.bolzaStateField (t, ξ t, (ref t).2 i)‖ := by
          simpa only [norm_sub_rev] using norm_le_insert
            (P.bolzaStateField (t, ξ t, (ref t).2 i)) (P.bolzaStateField (t, x, (ref t).2 i))
        _ ≤ B t + (Λ t : ℝ) * ‖x - ξ t‖ := add_le_add (ht i) hval
        _ ≤ B' t := by
          dsimp [B']
          rw [mul_comm C]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hdist (Λ t).coe_nonneg) (B t)
    · calc
        ‖D (t, x, (ref t).2 i)‖ ≤ Λ t := (hd i x hx).le_of_lipschitzOn (hK.mem_nhds hx) (hl i)
        _ ≤ C * Λ t := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hC (Λ t).coe_nonneg
        _ ≤ B' t := le_add_of_nonneg_left hb

omit [BorelSpace E] [NormedAddCommGroup U] [BorelSpace U] in
set_option maxSynthPendingDepth 20 in
/-- The common nominal coefficient is integrable under the corresponding
atomic derivative estimate along the measurable reference path. -/
theorem intervalIntegrable_bolzaNominalDerivative
    {a b : ℝ} (hab : a ≤ b) {ξ : ℝ → E} (hξ : Measurable ξ)
    {ref : ℝ → FiniteRelaxedControl N U} (href : Measurable ref)
    (hweights : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∀ i, 0 ≤ (ref t).1 i) ∧ (∑ i, (ref t).1 i) = 1)
    {D : ℝ × E × U → E →L[ℝ] Y} (hD : Measurable D)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc a b))
    (hbound : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, ‖D (t, ξ t, (ref t).2 i)‖ ≤ B t) :
    IntervalIntegrable (bolzaNominalDerivative D ξ ref) volume a b := by
  let compFst : (E →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ Y E Y).flip (WithLp.fstL (p := 2) ℝ E ℝ)
  have hmeas : Measurable (bolzaNominalDerivative D ξ ref) :=
    compFst.continuous.measurable.comp (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp href.fst).smul (hD.comp
        (measurable_id.prodMk (hξ.prodMk ((measurable_pi_apply i).comp href.snd)))))
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
  refine hB.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hweights, hbound] with t hs ht
  exact (norm_comp_bolzaFst_le _).trans
    (norm_simplexRange_le (fun u ↦ D (t, ξ t, u)) hs.1 hs.2 ht)

end OptimalControl

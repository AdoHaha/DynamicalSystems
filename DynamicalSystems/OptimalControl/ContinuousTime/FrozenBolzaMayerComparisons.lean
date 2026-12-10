/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.NominalFiniteRelaxedBolzaPMP
public import DynamicalSystems.OptimalControl.ContinuousTime.FrozenBolzaAdjoint

/-!
# Actual minimizers yield the frozen Mayer comparisons

Each actual cutoff optimum satisfies the fixed-horizon Bolza principle under
explicit analytic assumptions on the bounded data. The nominal coefficients
and endpoint derivatives are shared, so the resulting comparisons can be
passed to the unbounded graph.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff RealInnerProductSpace
open DynamicalSystems

namespace OptimalControl

variable {E M U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]

local notation "Y" => BolzaMayerState E
local notation "N" => (Module.finrank ℝ (E × ℝ) + 1)

set_option maxSynthPendingDepth 20 in
/-- Analytic hypotheses for a bounded fixed-horizon comparison problem.
The comparison fields and their derivatives have integrable compositions
with continuous paths. Near the reference they have a common derivative
envelope. The nominal derivative is specified independently of the cutoff. -/
structure FrozenBolzaAnalyticData {P : FiniteRelaxedBolzaData E U}
    (q : FiniteRelaxedAdmissiblePair N P)
    (A : ℝ → Y →L[ℝ] Y) (G : Y × Y → M)
    (DΦ : (Y × Y) →L[ℝ] ℝ) (DG : (Y × Y) →L[ℝ] M) where
  dynamics_measurable : Measurable P.dynamics
  runningCost_measurable : Measurable P.runningCost
  radius : ℝ
  radius_pos : 0 < radius
  state_tube : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime,
    ∀ x ∈ Metric.ball (q.path t) radius, (t, x) ∈ P.stateDomain
  D : q.MayerComparisonLaw → ℝ → Y → Y →L[ℝ] Y
  field_integrable : ∀ l : q.MayerComparisonLaw, ∀ z : ℝ → Y, Continuous z →
    IntervalIntegrable (fun t ↦ P.mayerLawField l.control t (z t)) volume q.startTime q.endTime
  derivative_integrable : ∀ l : q.MayerComparisonLaw, ∀ z : ℝ → Y, Continuous z →
    IntervalIntegrable (fun t ↦ D l t (z t)) volume q.startTime q.endTime
  bound : ℝ → ℝ
  bound_integrable : IntervalIntegrable bound volume q.startTime q.endTime
  bound_nonneg : 0 ≤ᵐ[volume.restrict (Ioc (q.startTime : ℝ) (q.endTime : ℝ))] bound
  field_smooth : ∀ l : q.MayerComparisonLaw,
    ∀ᵐ t ∂volume.restrict (Ioc (q.startTime : ℝ) (q.endTime : ℝ)),
      let z := q.mayerReference (projIcc (q.startTime : ℝ) (q.endTime : ℝ) q.time_lt.le t)
      let W := Metric.ball z radius
      ContinuousOn (D l t) W ∧ ∀ x ∈ W,
        HasFDerivAt (P.mayerLawField l.control t) (D l t x) x ∧
        ‖D l t x‖ ≤ bound t ∧ ‖P.mayerLawField l.control t x‖ ≤ bound t
  nominal_derivative :
    (fun t ↦ D q.mayerComparisonReference t
      (q.mayerReference (projIcc (q.startTime : ℝ) (q.endTime : ℝ) q.time_lt.le t))) =ᵐ[
        volume.restrict (Icc (q.startTime : ℝ) q.endTime)] A
  endpoint_level : ∀ z₀ z₁, G (z₀, z₁) =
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

set_option maxSynthPendingDepth 20 in
/-- Cutoff fields with bounded pointwise spatial derivatives and only
an integrable nominal derivative along the reference atoms. -/
structure FrozenBolzaNominalData {P : FiniteRelaxedBolzaData E U}
    (q : FiniteRelaxedAdmissiblePair N P)
    (A : ℝ → Y →L[ℝ] Y) (G : Y × Y → M)
    (DΦ : (Y × Y) →L[ℝ] ℝ) (DG : (Y × Y) →L[ℝ] M) where
  dynamics_measurable : Measurable P.dynamics
  runningCost_measurable : Measurable P.runningCost
  radius : ℝ
  radius_pos : 0 < radius
  state_tube : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime,
    ∀ x ∈ Metric.ball (q.path t) radius, (t, x) ∈ P.stateDomain
  D : q.MayerComparisonLaw → ℝ → Y → Y →L[ℝ] Y
  field_integrable : ∀ l : q.MayerComparisonLaw, ∀ z : ℝ → Y, Continuous z →
    IntervalIntegrable (fun t ↦ P.mayerLawField l.control t (z t)) volume q.startTime q.endTime
  derivative_integrable : IntervalIntegrable (fun t ↦ D q.mayerComparisonReference t
    (q.mayerReference (projIcc (q.startTime : ℝ) (q.endTime : ℝ) q.time_lt.le t)))
      volume q.startTime q.endTime
  bound : ℝ → ℝ
  bound_integrable : IntervalIntegrable bound volume q.startTime q.endTime
  bound_nonneg : 0 ≤ᵐ[volume.restrict (Ioc (q.startTime : ℝ) (q.endTime : ℝ))] bound
  field_derivative : ∀ l : q.MayerComparisonLaw,
    ∀ᵐ t ∂volume.restrict (Ioc (q.startTime : ℝ) (q.endTime : ℝ)),
      let z := q.mayerReference (projIcc (q.startTime : ℝ) (q.endTime : ℝ) q.time_lt.le t)
      let W := Metric.ball z radius
      ∀ x ∈ W,
        HasFDerivAt (P.mayerLawField l.control t) (D l t x) x ∧
        ‖D l t x‖ ≤ bound t ∧ ‖P.mayerLawField l.control t x‖ ≤ bound t
  nominal_derivative :
    (fun t ↦ D q.mayerComparisonReference t
      (q.mayerReference (projIcc (q.startTime : ℝ) (q.endTime : ℝ) q.time_lt.le t))) =ᵐ[
        volume.restrict (Icc (q.startTime : ℝ) q.endTime)] A
  endpoint_level : ∀ z₀ z₁, G (z₀, z₁) =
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

set_option maxSynthPendingDepth 20 in
/-- Smooth cutoff data also supply the nominal hypotheses. -/
def FrozenBolzaAnalyticData.toNominal {P : FiniteRelaxedBolzaData E U}
    {q : FiniteRelaxedAdmissiblePair N P} {A : ℝ → Y →L[ℝ] Y} {G : Y × Y → M}
    {DΦ : (Y × Y) →L[ℝ] ℝ} {DG : (Y × Y) →L[ℝ] M}
    (D : FrozenBolzaAnalyticData q A G DΦ DG) : FrozenBolzaNominalData q A G DΦ DG where
  dynamics_measurable := D.dynamics_measurable
  runningCost_measurable := D.runningCost_measurable
  radius := D.radius
  radius_pos := D.radius_pos
  state_tube := D.state_tube
  D := D.D
  field_integrable := D.field_integrable
  derivative_integrable := D.derivative_integrable q.mayerComparisonReference _
    (q.mayerReference.continuous.comp continuous_projIcc)
  bound := D.bound
  bound_integrable := D.bound_integrable
  bound_nonneg := D.bound_nonneg
  field_derivative := fun l ↦ (D.field_smooth l).mono fun _ h ↦ h.2
  nominal_derivative := D.nominal_derivative
  endpoint_level := D.endpoint_level
  endpoint_continuous := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (D.endpoint_smooth.eventually (by norm_num))
    exact ⟨r, hr, fun z hz ↦ (hball z hz).continuousAt.continuousWithinAt⟩
  objective_derivative := D.objective_derivative
  endpoint_derivative := D.endpoint_derivative

private theorem integrableOn_cutoffPairing
    {a b : ℝ} {Ω : ℝ → Set U} {ref u : ℝ → FiniteRelaxedControl N U}
    (href : Measurable ref) (hu : Measurable u) (r : ℝ)
    {f : ℝ × U → Y} (hf : Measurable f)
    {bound : ℝ → ℝ} (hb : IntegrableOn bound (Icc a b))
    (hfield : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ v ∈ Ω t, ‖f (t, v)‖ ≤ bound t)
    (hs : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∀ i, 0 ≤ (u t).1 i) ∧ (∑ i, (u t).1 i) = 1)
    (hm : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (u t).2 i ∈ Ω t)
    {p : ℝ → Y} (hp : Continuous p) :
    IntegrableOn ((finiteRelaxedBoundedTimes ref r).indicator
      (fun t ↦ ⟪p t, relaxedSample f u t⟫)) (Icc a b) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.continuousOn
  have hB' (t : ℝ) (ht : t ∈ Icc a b) : ‖p t‖ ≤ max 0 B := (hB t ht).trans (le_max_right _ _)
  have hmeas : Measurable (relaxedSample f u) :=
    Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hu.fst).smul
      (hf.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hu.snd)))
  refine Integrable.indicator ?_ (measurableSet_finiteRelaxedBoundedTimes href r)
  refine (hb.const_mul (max 0 B)).mono'
    (continuous_inner.measurable.comp (hp.measurable.prodMk hmeas)).aestronglyMeasurable ?_
  filter_upwards [hfield, hs, hm, ae_restrict_mem measurableSet_Icc] with t ht htS htG htI
  refine (norm_inner_le_norm _ _).trans (mul_le_mul (hB' t htI) ?_
    (norm_nonneg _) (le_max_left _ _))
  calc
    ‖relaxedSample f u t‖ ≤ ∑ i, ‖(u t).1 i • f (t, (u t).2 i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (u t).1 i * bound t := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (htS.1 i)]
      exact mul_le_mul_of_nonneg_left (ht _ (htG i)) (htS.1 i)
    _ = bound t := by rw [← Finset.sum_mul, htS.2, one_mul]

set_option maxHeartbeats 1000000 in
-- This proof transports the derivatives and inequalities from an actual frozen reference.
set_option maxSynthPendingDepth 20 in
/-- Freeze an original fixed-time minimizer at one cutoff, apply the
bounded Bolza theorem to its actual optimality, and return the shared
coefficient and the masked comparison inequality. -/
theorem exists_frozenBolzaMayerComparison_of_minimum_nominal
    {P : FiniteRelaxedBolzaData E U} (ref : FiniteRelaxedAdmissiblePair N P)
    {Ω : ℝ → Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair N P, q.startTime = ref.startTime →
      q.endTime = ref.endTime → ref.objective ≤ q.objective)
    {r : ℝ} {fallback : ℝ → U} (hfb : Measurable fallback)
    (hfbmem : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      fallback t ∈ Ω t ∧ ‖fallback t‖ ≤ r)
    {A : ℝ → Y →L[ℝ] Y} {G : Y × Y → M}
    {DΦ : (Y × Y) →L[ℝ] ℝ} {DG : (Y × Y) →L[ℝ] M}
    (hregular : Function.Surjective DG)
    (hdata :
      let Pk := P.freezeOutside (finiteRelaxedBoundedTimes ref.control r) ref.control r
      ∀ q : FiniteRelaxedAdmissiblePair N Pk, q.startTime = ref.startTime →
        q.endTime = ref.endTime → q.path = ref.path →
        q.control = truncateFiniteRelaxedControl ref.control fallback r →
        FrozenBolzaNominalData q A G DΦ DG)
    (bound : ℝ → ℝ) (hbound : IntegrableOn bound (Icc (ref.startTime : ℝ) ref.endTime)) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let x := fun t ↦ ref.mayerReference (projIcc a b ref.time_lt.le t)
    let f := fun z : ℝ × U ↦ P.mayerField z.1 (x z.1) z.2
    Measurable f →
    (∀ᵐ t ∂volume.restrict (Icc a b), ∀ v ∈ Ω t, ‖f (t, v)‖ ≤ bound t) →
    ∃ (c : ℝ) (p : ℝ → Y), 0 ≤ c ∧ Continuous p ∧ (c ≠ 0 ∨ p a ≠ 0 ∨ p b ≠ 0) ∧
      IntervalIntegrable (fun t ↦ (A t).adjoint (p t)) volume a b ∧
      (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s)) ∧
      (∀ z, DG z = 0 → ⟪p a, z.1⟫ - ⟪p b, z.2⟫ = c * DΦ z) ∧
      ∀ (v : ℝ → FiniteRelaxedControl N U), Measurable v →
        (∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1) →
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t ∧ ‖(v t).2 i‖ ≤ r) →
        frozenBolzaHamiltonianIntegral ref.control r f p v a b ≤
        frozenBolzaHamiltonianIntegral ref.control r f p ref.control a b := by
  intro a b x f hf hfbound
  let s := finiteRelaxedBoundedTimes ref.control r
  let Pk := P.freezeOutside s ref.control r
  have hstateGraph (t : ℝ) (x y : E) (u : U) (hu : (t, x, u) ∈ P.controlGraph) :
      (t, y, u) ∈ P.controlGraph := (hΩ _ _ _).2 ((hΩ _ _ _).1 hu)
  obtain ⟨q, ha, hb, hpath, hcontrol, _, hqmin⟩ := ref.exists_frozen_reference_minimizer r hfb
    (hfbmem.mono fun t ht ↦ ⟨(hΩ t _ _).2 ht.1, ht.2⟩) hstateGraph hopt
  let D := hdata q ha hb hpath hcontrol
  have hstateGraph' (t : ℝ) (x y : E) (u : U) (hu : (t, x, u) ∈ Pk.controlGraph) :
      (t, y, u) ∈ Pk.controlGraph := ⟨hstateGraph _ _ _ _ hu.1, hu.2⟩
  obtain ⟨c, p, hc, hp, hne, hi, hsol, hends, hcmp⟩ :=
    q.exists_mayerPMP_of_bolzaMinimum_nominal
      hstateGraph' D.dynamics_measurable D.runningCost_measurable
      (fun w hwa hwb ↦ hqmin w (hwa.trans ha) (hwb.trans hb))
      D.radius D.radius_pos D.state_tube D.D D.field_integrable
      D.derivative_integrable D.bound D.bound_integrable D.bound_nonneg
      D.field_derivative G DΦ DG D.endpoint_level hregular
      D.endpoint_continuous D.objective_derivative D.endpoint_derivative
  let xq (t : ℝ) :=
    q.mayerReference (projIcc (q.startTime : ℝ) q.endTime q.time_lt.le t)
  let Aq (t : ℝ) := D.D q.mayerComparisonReference t (xq t)
  have hiq : IntervalIntegrable (fun t ↦ (Aq t).adjoint (p t)) volume a b := by
    convert hi using 1 <;> simp only [a, b, ha, hb]
  have hAeq : (fun t ↦ (Aq t).adjoint (p t)) =ᵐ[volume.restrict (Icc a b)]
      (fun t ↦ (A t).adjoint (p t)) := by
    have h : Aq =ᵐ[volume.restrict (Icc (q.startTime : ℝ) q.endTime)] A :=
      D.nominal_derivative
    rw [ha, hb] at h
    exact h.mono fun t ht ↦ congrArg (fun L : Y →L[ℝ] Y ↦ L.adjoint (p t)) ht
  have hi' : IntervalIntegrable (fun t ↦ (A t).adjoint (p t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ref.time_lt.le).2
      (((intervalIntegrable_iff_integrableOn_Icc_of_le ref.time_lt.le).1 hiq).congr hAeq)
  refine ⟨c, p, hc, hp, by simpa only [a, b, ha, hb] using hne, hi', ?_,
    fun z hz ↦ by simpa only [a, b, ha, hb] using hends z hz, ?_⟩
  · intro t ht
    have htq : t ∈ Icc (q.startTime : ℝ) q.endTime := by simpa only [ha, hb] using ht
    have heq : (∫ s in t..b, (Aq s).adjoint (p s)) = ∫ s in t..b, (A s).adjoint (p s) := by
      rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
      have hs : Ioc t b ⊆ Icc a b := fun _ hz ↦ ⟨ht.1.trans hz.1.le, hz.2⟩
      exact integral_congr_ae (ae_mono (Measure.restrict_mono_set volume hs) hAeq)
    have h := hsol t htq
    change p t = p q.endTime + ∫ s in t..(q.endTime : ℝ), (Aq s).adjoint (p s) at h
    rw [hb] at h
    rw [← heq]
    exact h
  · intro v hv hvs hvg
    let l : q.MayerComparisonLaw := ⟨v, hv, by
      rw [ha, hb]
      filter_upwards [hvs, hvg] with t wt ut
      exact ⟨wt.1, wt.2, fun i ↦ ⟨(hΩ _ _ _).2 (ut i).1, (ut i).2⟩⟩⟩
    have hsref : ∀ᵐ t ∂volume.restrict (Icc a b),
        (∀ i, 0 ≤ (ref.control t).1 i) ∧ (∑ i, (ref.control t).1 i) = 1 :=
      ref.graph_mem.mono fun t ht ↦ ⟨ht.1, ht.2.1⟩
    have hrefG : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (ref.control t).2 i ∈ Ω t :=
      ref.graph_mem.mono fun t ht i ↦ (hΩ _ _ _).1 (ht.2.2 i)
    apply frozenBolzaHamiltonianIntegral_le_of_mayerDifference ref.time_lt.le P x p
      ref.control v fallback r (hsref.mono fun _ ht ↦ ht.2) (hvs.mono fun _ ht ↦ ht.2)
      (integrableOn_cutoffPairing ref.measurable_control ref.measurable_control r
        hf hbound hfbound hsref hrefG hp)
      (integrableOn_cutoffPairing ref.measurable_control hv r hf hbound hfbound hvs
        (hvg.mono fun _ ht i ↦ (ht i).1) hp)
    have h := hcmp l
    change (∫ t in (q.startTime : ℝ)..(q.endTime : ℝ), ⟪p t,
      Pk.mayerVelocity t (xq t) (v t) - Pk.mayerVelocity t (xq t) (q.control t)⟫) ≤ 0 at h
    rw [ha, hb, hcontrol] at h
    refine le_of_eq (intervalIntegral.integral_congr_ae ?_) |>.trans h
    rw [uIoc_of_le ref.time_lt.le]
    apply Eventually.of_forall
    intro t ht
    have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have htq : t ∈ Icc (q.startTime : ℝ) q.endTime := by simpa only [ha, hb] using htI
    have hqfst : (xq t).fst = (x t).fst := by
      change (q.mayerReference (projIcc _ _ _ t)).fst =
        (ref.mayerReference (projIcc a b ref.time_lt.le t)).fst
      rw [projIcc_of_mem q.time_lt.le htq, projIcc_of_mem ref.time_lt.le htI,
        q.mayerReference_fst, ref.mayerReference_fst, hpath]
    simp only [FiniteRelaxedBolzaData.mayerVelocity, FiniteRelaxedBolzaData.mayerField, hqfst]
    rfl


set_option maxSynthPendingDepth 20 in
/-- Actual fixed-horizon optimality gives the integrated maximum principle
on an unbounded control graph whenever its bounded nominal cutoff data
are available. Neither the cutoff multipliers nor their Hamiltonian
comparisons are assumed. -/
theorem exists_integratedBolzaPMP_of_bolzaMinimum_cutoffNominalData
    {P : FiniteRelaxedBolzaData E U} (ref : FiniteRelaxedAdmissiblePair N P)
    {Ω : ℝ → Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair N P, q.startTime = ref.startTime →
      q.endTime = ref.endTime → ref.objective ≤ q.objective)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {fallback : ℕ → ℝ → U} (hfb : ∀ n, Measurable (fallback n))
    (hfbmem : ∀ n, ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      fallback n t ∈ Ω t ∧ ‖fallback n t‖ ≤ r n)
    {A : ℝ → Y →L[ℝ] Y} (hA : IntervalIntegrable A volume ref.startTime ref.endTime)
    {G : Y × Y → M} {DΦ : (Y × Y) →L[ℝ] ℝ} {DG : (Y × Y) →L[ℝ] M}
    (hregular : Function.Surjective DG)
    (hΦe : DΦ (bolzaCostDirection, 0) = -1) (hGe : DG (bolzaCostDirection, 0) = 0)
    (hdata : ∀ n,
      let Pk := P.freezeOutside (finiteRelaxedBoundedTimes ref.control (r n)) ref.control (r n)
      ∀ q : FiniteRelaxedAdmissiblePair N Pk, q.startTime = ref.startTime →
        q.endTime = ref.endTime → q.path = ref.path →
        q.control = truncateFiniteRelaxedControl ref.control (fallback n) (r n) →
        FrozenBolzaNominalData q A G DΦ DG)
    (bound : ℝ → ℝ) (hbound : IntegrableOn bound (Icc (ref.startTime : ℝ) ref.endTime))
    (hbound₀ : 0 ≤ᵐ[volume.restrict (Icc (ref.startTime : ℝ) ref.endTime)] bound) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let hab := ref.time_lt.le
    let x := fun t ↦ ref.mayerReference (projIcc a b hab t)
    let f := fun z : ℝ × U ↦ P.mayerField z.1 (x z.1) z.2
    Measurable f →
    (∀ᵐ t ∂volume.restrict (Icc a b), ∀ v ∈ Ω t, ‖f (t, v)‖ ≤ bound t) →
    ∃ p : C(Icc a b, Y),
      (p ⟨a, left_mem_Icc.mpr hab⟩, p ⟨b, right_mem_Icc.mpr hab⟩) ∈
        bolzaMayerMultiplierEndpoints DΦ DG ∧
      (∀ t, p t ≠ 0) ∧
      (∀ t : Icc a b, p t = p ⟨a, left_mem_Icc.mpr hab⟩ +
        ∫ s in a..(t : ℝ), (-(A s).adjoint) (p (projIcc a b hab s))) ∧
      ∀ (v : ℝ → FiniteRelaxedControl N U), Measurable v →
        (∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1) →
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t) →
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f ref.control t⟫) ≤
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f v t⟫) := by
  intro a b hab x f hf hfbound
  have hrefSimplex : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∀ i, 0 ≤ (ref.control t).1 i) ∧ (∑ i, (ref.control t).1 i) = 1 :=
    ref.graph_mem.mono fun t ht ↦ ⟨ht.1, ht.2.1⟩
  have hrefGraph : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (ref.control t).2 i ∈ Ω t :=
    ref.graph_mem.mono fun t ht i ↦ (hΩ _ _ _).1 (ht.2.2 i)
  exact exists_integratedBolzaPMP_of_frozenMayerComparisons hab ref.measurable_control
    hrefSimplex hrefGraph hr hfb hfbmem hf hbound hbound₀ hfbound hA hΦe hGe fun n ↦
      exists_frozenBolzaMayerComparison_of_minimum_nominal ref hΩ hopt (hfb n) (hfbmem n)
        hregular (hdata n) bound hbound hf hfbound

set_option maxHeartbeats 1000000 in
-- This proof transports the derivatives and inequalities from an actual frozen reference.
set_option maxSynthPendingDepth 20 in
/-- Freeze an original fixed-time minimizer at one cutoff, apply the
bounded Bolza theorem to its actual optimality, and return the shared
coefficient and the masked comparison inequality. -/
theorem exists_frozenBolzaMayerComparison_of_minimum
    {P : FiniteRelaxedBolzaData E U} (ref : FiniteRelaxedAdmissiblePair N P)
    {Ω : ℝ → Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair N P, q.startTime = ref.startTime →
      q.endTime = ref.endTime → ref.objective ≤ q.objective)
    {r : ℝ} {fallback : ℝ → U} (hfb : Measurable fallback)
    (hfbmem : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      fallback t ∈ Ω t ∧ ‖fallback t‖ ≤ r)
    {A : ℝ → Y →L[ℝ] Y} {G : Y × Y → M}
    {DΦ : (Y × Y) →L[ℝ] ℝ} {DG : (Y × Y) →L[ℝ] M}
    (hregular : Function.Surjective DG)
    (hdata :
      let Pk := P.freezeOutside (finiteRelaxedBoundedTimes ref.control r) ref.control r
      ∀ q : FiniteRelaxedAdmissiblePair N Pk, q.startTime = ref.startTime →
        q.endTime = ref.endTime → q.path = ref.path →
        q.control = truncateFiniteRelaxedControl ref.control fallback r →
        FrozenBolzaAnalyticData q A G DΦ DG)
    (bound : ℝ → ℝ) (hbound : IntegrableOn bound (Icc (ref.startTime : ℝ) ref.endTime)) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let x := fun t ↦ ref.mayerReference (projIcc a b ref.time_lt.le t)
    let f := fun z : ℝ × U ↦ P.mayerField z.1 (x z.1) z.2
    Measurable f →
    (∀ᵐ t ∂volume.restrict (Icc a b), ∀ v ∈ Ω t, ‖f (t, v)‖ ≤ bound t) →
    ∃ (c : ℝ) (p : ℝ → Y), 0 ≤ c ∧ Continuous p ∧ (c ≠ 0 ∨ p a ≠ 0 ∨ p b ≠ 0) ∧
      IntervalIntegrable (fun t ↦ (A t).adjoint (p t)) volume a b ∧
      (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s)) ∧
      (∀ z, DG z = 0 → ⟪p a, z.1⟫ - ⟪p b, z.2⟫ = c * DΦ z) ∧
      ∀ (v : ℝ → FiniteRelaxedControl N U), Measurable v →
        (∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1) →
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t ∧ ‖(v t).2 i‖ ≤ r) →
        frozenBolzaHamiltonianIntegral ref.control r f p v a b ≤
        frozenBolzaHamiltonianIntegral ref.control r f p ref.control a b :=
  exists_frozenBolzaMayerComparison_of_minimum_nominal ref hΩ hopt hfb hfbmem hregular
    (fun q ha hb hp hc ↦ (hdata q ha hb hp hc).toNominal) bound hbound

set_option maxSynthPendingDepth 20 in
/-- Actual fixed-horizon optimality gives the integrated maximum principle
on an unbounded control graph whenever its bounded analytic cutoff data
are available. Neither the cutoff multipliers nor their Hamiltonian
comparisons are assumed. -/
theorem exists_integratedBolzaPMP_of_bolzaMinimum_cutoffData
    {P : FiniteRelaxedBolzaData E U} (ref : FiniteRelaxedAdmissiblePair N P)
    {Ω : ℝ → Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair N P, q.startTime = ref.startTime →
      q.endTime = ref.endTime → ref.objective ≤ q.objective)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {fallback : ℕ → ℝ → U} (hfb : ∀ n, Measurable (fallback n))
    (hfbmem : ∀ n, ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      fallback n t ∈ Ω t ∧ ‖fallback n t‖ ≤ r n)
    {A : ℝ → Y →L[ℝ] Y} (hA : IntervalIntegrable A volume ref.startTime ref.endTime)
    {G : Y × Y → M} {DΦ : (Y × Y) →L[ℝ] ℝ} {DG : (Y × Y) →L[ℝ] M}
    (hregular : Function.Surjective DG)
    (hΦe : DΦ (bolzaCostDirection, 0) = -1) (hGe : DG (bolzaCostDirection, 0) = 0)
    (hdata : ∀ n,
      let Pk := P.freezeOutside (finiteRelaxedBoundedTimes ref.control (r n)) ref.control (r n)
      ∀ q : FiniteRelaxedAdmissiblePair N Pk, q.startTime = ref.startTime →
        q.endTime = ref.endTime → q.path = ref.path →
        q.control = truncateFiniteRelaxedControl ref.control (fallback n) (r n) →
        FrozenBolzaAnalyticData q A G DΦ DG)
    (bound : ℝ → ℝ) (hbound : IntegrableOn bound (Icc (ref.startTime : ℝ) ref.endTime))
    (hbound₀ : 0 ≤ᵐ[volume.restrict (Icc (ref.startTime : ℝ) ref.endTime)] bound) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let hab := ref.time_lt.le
    let x := fun t ↦ ref.mayerReference (projIcc a b hab t)
    let f := fun z : ℝ × U ↦ P.mayerField z.1 (x z.1) z.2
    Measurable f →
    (∀ᵐ t ∂volume.restrict (Icc a b), ∀ v ∈ Ω t, ‖f (t, v)‖ ≤ bound t) →
    ∃ p : C(Icc a b, Y),
      (p ⟨a, left_mem_Icc.mpr hab⟩, p ⟨b, right_mem_Icc.mpr hab⟩) ∈
        bolzaMayerMultiplierEndpoints DΦ DG ∧
      (∀ t, p t ≠ 0) ∧
      (∀ t : Icc a b, p t = p ⟨a, left_mem_Icc.mpr hab⟩ +
        ∫ s in a..(t : ℝ), (-(A s).adjoint) (p (projIcc a b hab s))) ∧
      ∀ (v : ℝ → FiniteRelaxedControl N U), Measurable v →
        (∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1) →
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t) →
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f ref.control t⟫) ≤
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f v t⟫) :=
  exists_integratedBolzaPMP_of_bolzaMinimum_cutoffNominalData ref hΩ hopt hr hfb hfbmem
    hA hregular hΦe hGe (fun n q ha hb hp hc ↦ (hdata n q ha hb hp hc).toNominal)
    bound hbound hbound₀

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedTrajectoryIntegral
public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory
import DynamicalSystems.OptimalControl.ContinuousTime.AffineControlPath
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Compact relaxed fields

Averaging a continuously differentiable field against a probability law on
a compact control space preserves its state derivative. The same compact
bounds apply uniformly to every relaxed comparison law.
-/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal Interval Topology

namespace OptimalControl

variable {E Y U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U]

omit [CompleteSpace Y] in
/-- Compact controls give a local uniform integrable bound in the state.
Consequently the derivative of the average is the average of the derivative. -/
theorem hasFDerivAt_relaxed_average (μ : Measure U) [IsProbabilityMeasure μ]
    {F : E → U → Y} {DF : E → U → E →L[ℝ] Y}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x) (x : E) :
    HasFDerivAt (fun y ↦ ∫ u, F y u ∂μ) (∫ u, DF x u ∂μ) x := by
  have hK := (isCompact_closedBall x 1).prod (isCompact_univ (X := U))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hDF.continuousOn
  have hc (z : E) : Continuous (F z) := hF.comp (continuous_const.prodMk continuous_id)
  have hc' (z : E) : Continuous (DF z) := hDF.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x 1)
    (bound := fun _ ↦ B) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z ↦ (hc z).stronglyMeasurable.aestronglyMeasurable)
    ((hc x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc' x).stronglyMeasurable.aestronglyMeasurable ?_ (integrable_const B)
    (Eventually.of_forall fun u z _ ↦ hder z u)
  exact Eventually.of_forall fun u z hz ↦ hB (z,u) ⟨Metric.ball_subset_closedBall hz, mem_univ u⟩

omit [NormedSpace ℝ E] [CompleteSpace Y] in
/-- The state derivative of a compact control average is continuous. -/
theorem continuous_relaxed_average (μ : Measure U) [IsProbabilityMeasure μ]
    {F : E → U → Y} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x ↦ ∫ u, F x u ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hK := (isCompact_closedBall x 1).prod (isCompact_univ (X := U))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have hc (z : E) : Continuous (F z) := hF.comp (continuous_const.prodMk continuous_id)
  apply continuousAt_of_dominated
    (Eventually.of_forall fun z ↦ (hc z).stronglyMeasurable.aestronglyMeasurable)
    ?_ (integrable_const B)
    (Eventually.of_forall fun u ↦
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  exact Eventually.of_forall fun u ↦ hB (y,u) ⟨Metric.ball_subset_closedBall hy, mem_univ u⟩

omit [CompleteSpace Y] [MetricSpace U] [BorelSpace U] [CompactSpace U] in
/-- A pointwise bound on a probability control space is preserved by averaging. -/
theorem norm_relaxed_average_le (μ : Measure U) [IsProbabilityMeasure μ]
    {F : U → Y} {B : ℝ} (hB : ∀ u, ‖F u‖ ≤ B) :
    ‖∫ u, F u ∂μ‖ ≤ B := by
  simpa [Measure.real] using
    norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hB)

omit [CompleteSpace Y] in
/-- A continuous control field over a compact time horizon has an integrable
conditional average. -/
theorem intervalIntegrable_relaxed_average_horizon [Nonempty U] [SecondCountableTopology Y]
    {T : ℝ} (hT : 0 < T) {f : ControlTime T × U → Y} (hf : Continuous f)
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) :
    IntervalIntegrable (fun s ↦ ∫ u, f (projIcc 0 T hT.le s, u)
      ∂ρ.kernel (projIcc 0 T hT.le s)) volume 0 T := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact intervalIntegrable_horizon_extend hT
    (ρ.stronglyMeasurable_average hf.stronglyMeasurable).measurable
    (fun s ↦ norm_relaxed_average_le (ρ.kernel s) (fun u ↦ hB (s,u) (mem_univ _)))

omit [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace Y] in
/-- Averaged continuous fields are interval integrable along each continuous
curve even when the relaxed control is only measurable in time. -/
theorem intervalIntegrable_relaxed_average [Nonempty U] [SecondCountableTopology Y]
    {T : ℝ} (hT : 0 < T)
    {F : E → U → Y} (hF : Continuous (Function.uncurry F))
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (γ : C(Icc 0 T, E)) :
    IntervalIntegrable (fun s ↦ ∫ u, F (γ (projIcc 0 T hT.le s)) u
      ∂ρ.kernel (projIcc 0 T hT.le s)) volume 0 T :=
  intervalIntegrable_relaxed_average_horizon hT
    (hF.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)) ρ

/-- An almost-everywhere condition for the normalized horizon probability
holds on the corresponding real interval with its Lebesgue measure. -/
theorem ae_horizonProbability_clamp {T : ℝ} (hT : 0 < T)
    {p : ControlTime T → Prop} (hp : ∀ᵐ t ∂(horizonProbability T hT).toMeasure, p t) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), p (projIcc 0 T hT.le t) := by
  rw [ae_iff] at hp
  have hz : horizonVolume T {t | ¬ p t} = 0 := by
    change ((ENNReal.ofReal T)⁻¹ • horizonVolume T) {t | ¬ p t} = 0 at hp
    rw [Measure.smul_apply, smul_eq_mul] at hp
    exact (mul_eq_zero.mp hp).resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  rw [horizonVolume, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply] at hz
  rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
  apply measure_mono_null _ hz
  intro t ht
  simp only [not_imp, mem_ofPred_eq] at ht
  exact ⟨_, ht.2, by rw [projIcc_of_mem hT.le (Ioc_subset_Icc_self ht.1)]⟩

section Trajectory

variable [FiniteDimensional ℝ E] [CompleteSpace E] [Nonempty U]

omit [ProperSpace E] in
/-- On a compact control horizon, conditional averages yield precisely the
occupation-measure trajectories. -/
theorem isRelaxedTrajectory_iff_caratheodory {T : ℝ} (hT : 0 < T)
    {F : E → U → E} (hF : Continuous (Function.uncurry F))
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (γ : C(Icc 0 T, E)) (x₀ : E) :
    IsRelaxedTrajectory hT (fun _ ↦ F) x₀ (BoundedContinuousFunction.mkOfCompact γ) ρ ↔
      IsCaratheodorySolutionOn (fun s ↦ γ (projIcc 0 T hT.le s))
        (fun s x ↦ ∫ u, F x u ∂ρ.kernel (projIcc 0 T hT.le s)) 0 x₀ (Icc 0 T) := by
  constructor
  · intro h
    exact (relaxedTrajectory_clamp_integral hT
      (hF.comp (continuous_fst.snd.prodMk continuous_snd)) h).2.1
  · intro h t
    let f : ControlTime T × U → E := fun z ↦ F (γ z.1) z.2
    let g : ControlTime T → E := fun s ↦ ∫ u, f (s,u) ∂ρ.kernel s
    have hf : Continuous f := hF.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
    have hfi : Integrable f ρ.measure :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change γ t = x₀ + T • ∫ z in Ioc (timeZero T hT.le) t ×ˢ univ, f z ∂ρ.measure
    rw [← ρ.setIntegral_kernel measurableSet_Ioc hfi.integrableOn,
      integral_horizon_prefix hT g]
    simpa only [projIcc_of_mem hT.le t.2] using h t t.2

end Trajectory

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.TerminalTimeSlack
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Nonnegative slack states for finite endpoint inequalities

Each slack coordinate integrates one component of an admissible box-valued control. The original
occupation problem embeds by a constant rate and recovers its path and Bolza cost by projection.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped BoundedContinuousFunction

namespace OptimalControl

/-- All components of the slack rate can be varied independently. -/
abbrev EndpointSlackBox (I : Type*) := I → Icc (0 : ℝ) 1

/-- Original controls paired with the box of additional rates. -/
abbrev EndpointSlackControl (I U : Type*) := U × EndpointSlackBox I

instance endpointSlackBox_nonempty {I : Type*} : Nonempty (EndpointSlackBox I) :=
  ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩⟩

namespace RelaxedControl

variable {T U I : Type*} [MeasurableSpace T] [MeasurableSpace U] {ν : ProbabilityMeasure T}

/-- Lift a law by using the same fixed vector rate at every original atom. -/
noncomputable def endpointSlackLift (ρ : RelaxedControl T U ν) (w : EndpointSlackBox I) :
    RelaxedControl T (EndpointSlackControl I U) ν :=
  ρ.mapControl (fun u ↦ (u, w)) (measurable_id.prodMk measurable_const)

/-- Remove the slack input from a law. -/
noncomputable def endpointSlackProject (ρ : RelaxedControl T (EndpointSlackControl I U) ν) :
    RelaxedControl T U ν :=
  ρ.mapControl Prod.fst measurable_fst

@[simp]
theorem endpointSlackProject_lift (ρ : RelaxedControl T U ν) (w : EndpointSlackBox I) :
    (ρ.endpointSlackLift w).endpointSlackProject = ρ := by
  rw [endpointSlackProject, endpointSlackLift, mapControl_mapControl]
  apply Subtype.ext
  apply Subtype.ext
  exact Measure.map_id

/-- The lifted conditional law uses the original law and the same vector slack input. -/
theorem kernel_endpointSlackLift_ae
    [Finite I] [StandardBorelSpace U] [Nonempty U]
    (ρ : RelaxedControl T U ν) (w : EndpointSlackBox I) :
    ∀ᵐ t ∂ν.toMeasure, (ρ.endpointSlackLift w).kernel t =
      (ρ.kernel t).map (fun u ↦ (u, w)) :=
  ρ.kernel_mapControl_ae (fun u ↦ (u, w)) (measurable_id.prodMk measurable_const)

end RelaxedControl

variable {I : Type*} [Fintype I]

/-- A common positive amplitude scales the independently chosen box coordinates. -/
def endpointSlackRate (k : ℝ) (w : EndpointSlackBox I) : I → ℝ :=
  fun i ↦ k * (w i : ℝ)

omit [Fintype I] in
theorem continuous_endpointSlackRate (k : ℝ) :
    Continuous (endpointSlackRate (I := I) k) :=
  continuous_pi fun i ↦ (continuous_subtype_val.comp (continuous_apply i)).const_mul k

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] {d : ℝ}

local notation "Slack" => (I → ℝ)
local notation "Input" => EndpointSlackControl I U

/-- The physical field, augmented by the slack rates. -/
def endpointSlackDynamics (k : ℝ) (F : (ℝ × E) → U → E)
    (z : ℝ × (E × Slack)) (u : Input) : E × Slack :=
  (F (z.1, z.2.1) u.1, endpointSlackRate k u.2)

/-- The running cost ignores the additional slack states and controls. -/
def endpointSlackRunningCost (L : (ℝ × E) → U → ℝ)
    (z : ℝ × (E × Slack)) (u : Input) : ℝ :=
  L (z.1, z.2.1) u.1

/-- Embed a path by integrating a constant slack rate from zero at elapsed time zero. -/
noncomputable def endpointSlackPath (x : ControlTime d →ᵇ E)
    (k : ℝ) (w : EndpointSlackBox I) : ControlTime d →ᵇ (E × Slack) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun s ↦ (x s, (s : ℝ) • endpointSlackRate k w),
      x.continuous.prodMk (continuous_subtype_val.smul continuous_const)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem endpointSlackPath_apply (x : ControlTime d →ᵇ E) (k : ℝ) (w : EndpointSlackBox I)
    (s : ControlTime d) : endpointSlackPath x k w s = (x s, (s : ℝ) • endpointSlackRate k w) := rfl

/-- Recover the physical path from the augmented path. -/
noncomputable def endpointSlackProjectPath (y : ControlTime d →ᵇ (E × Slack)) :
    ControlTime d →ᵇ E :=
  BoundedContinuousFunction.mkOfCompact ⟨fun s ↦ (y s).1, y.continuous.fst⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem endpointSlackProjectPath_apply (y : ControlTime d →ᵇ (E × Slack))
    (s : ControlTime d) : endpointSlackProjectPath y s = (y s).1 := rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem endpointSlackProjectPath_lift (x : ControlTime d →ᵇ E) (k : ℝ) (w : EndpointSlackBox I) :
    endpointSlackProjectPath (endpointSlackPath x k w) = x :=
  BoundedContinuousFunction.ext fun _ ↦ rfl

/-- A fixed vector of slack rates lifts an actual trajectory to the augmented dynamics. -/
theorem endpointSlackTrajectory_lift (a : ℝ) (hd : 0 < d) (x : ControlTime d →ᵇ E)
    (ρ : RelaxedControl (ControlTime d) U (horizonProbability d hd))
    (k : ℝ) (w : EndpointSlackBox I) {F : (ℝ × E) → U → E}
    (hF : Continuous (Function.uncurry F))
    (hx : IsRelaxedTrajectory hd (fun t y ↦ F (a + t, y)) (x (timeZero d hd.le)) x ρ) :
    IsRelaxedTrajectory hd (fun t y ↦ endpointSlackDynamics k F (a + t, y))
      (endpointSlackPath x k w (timeZero d hd.le)) (endpointSlackPath x k w)
      (ρ.endpointSlackLift w) := by
  let f (z : ControlTime d × U) := F (a + z.1, x z.1) z.2
  let g (z : ControlTime d × Input) :=
    endpointSlackDynamics k F (a + z.1, endpointSlackPath x k w z.1) z.2
  have hf : Continuous f := hF.comp
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      (x.continuous.comp continuous_fst)).prodMk continuous_snd)
  have hg : Continuous g := (hf.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    ((continuous_endpointSlackRate k).comp continuous_snd.snd)
  intro t
  let s := Ioc (timeZero d hd.le) t
  have hmap := ρ.setIntegral_mapControl (fun u ↦ (u, w)) (measurable_id.prodMk measurable_const)
    (s := s) measurableSet_Ioc g hg.stronglyMeasurable.aestronglyMeasurable
  change endpointSlackPath x k w t = endpointSlackPath x k w (timeZero d hd.le) +
    d • ∫ z in s ×ˢ univ, g z ∂(ρ.endpointSlackLift w).measure
  rw [show (ρ.endpointSlackLift w) =
      ρ.mapControl (fun u ↦ (u, w)) (measurable_id.prodMk measurable_const) from rfl, hmap]
  change endpointSlackPath x k w t = endpointSlackPath x k w (timeZero d hd.le) +
    d • ∫ z in s ×ˢ univ, (f z, endpointSlackRate k w) ∂ρ.measure
  rw [integral_pair (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    |>.integrableOn) (integrable_const _)]
  apply Prod.ext
  · exact hx t
  · change (t : ℝ) • endpointSlackRate k w = (0 : ℝ) • endpointSlackRate k w +
      d • ∫ _ in s ×ˢ (univ : Set U), endpointSlackRate k w ∂ρ.measure
    rw [zero_smul, zero_add, setIntegral_const, smul_smul, measureReal_def,
      ρ.measure_prod_univ measurableSet_Ioc]
    have ht := scale_horizonProbability_real_Ioc d hd (timeZero d hd.le) t t.2.1
    change d * (horizonProbability d hd).toMeasure.real s = (t : ℝ) - 0 at ht
    rw [sub_zero] at ht
    rw [← ht]
    rfl

/-- Projection preserves the original state equation, and every slack coordinate is
at least its initial value. -/
theorem endpointSlackTrajectory_project (a : ℝ) (hd : 0 < d)
    (y : ControlTime d →ᵇ (E × Slack))
    (σ : RelaxedControl (ControlTime d) Input (horizonProbability d hd))
    (k : ℝ) (hk : 0 ≤ k) {F : (ℝ × E) → U → E}
    (hF : Continuous (Function.uncurry F))
    (hy : IsRelaxedTrajectory hd (fun t z ↦ endpointSlackDynamics k F (a + t, z))
      (y (timeZero d hd.le)) y σ) :
    IsRelaxedTrajectory hd (fun t x ↦ F (a + t, x))
      ((y (timeZero d hd.le)).1) (endpointSlackProjectPath y) σ.endpointSlackProject ∧
      ∀ t i, (y (timeZero d hd.le)).2 i ≤ (y t).2 i := by
  let f (z : ControlTime d × U) := F (a + z.1, (y z.1).1) z.2
  let g (z : ControlTime d × Input) := endpointSlackDynamics k F (a + z.1, y z.1) z.2
  have hf : Continuous f := hF.comp
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      (y.continuous.fst.comp continuous_fst)).prodMk continuous_snd)
  have hg : Continuous g := (hf.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    ((continuous_endpointSlackRate k).comp continuous_snd.snd)
  have hi : Integrable g σ.measure :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · intro t
    let s := Ioc (timeZero d hd.le) t
    have hmap := σ.setIntegral_mapControl Prod.fst measurable_fst (s := s) measurableSet_Ioc
      f hf.stronglyMeasurable.aestronglyMeasurable
    change (y t).1 = (y (timeZero d hd.le)).1 +
      d • ∫ z in s ×ˢ univ, f z ∂(σ.mapControl Prod.fst measurable_fst).measure
    rw [hmap]
    have he := congrArg Prod.fst (hy t)
    change (y t).1 = (y (timeZero d hd.le)).1 +
      d • (∫ z in s ×ˢ univ, g z ∂σ.measure).1 at he
    rw [fst_integral hi.integrableOn] at he
    exact he
  · intro t i
    let s := Ioc (timeZero d hd.le) t
    have he := congrArg Prod.snd (hy t)
    change (y t).2 = (y (timeZero d hd.le)).2 +
      d • (∫ z in s ×ˢ univ, g z ∂σ.measure).2 at he
    rw [snd_integral hi.integrableOn] at he
    let π : Slack →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hei := congrArg π he
    rw [map_add, map_smul, ← π.integral_comp_comm hi.snd.integrableOn] at hei
    change (y t).2 i = (y (timeZero d hd.le)).2 i +
      d * ∫ z in s ×ˢ univ, (g z).2 i ∂σ.measure at hei
    have hn : 0 ≤ ∫ z in s ×ˢ univ, (g z).2 i ∂σ.measure :=
      integral_nonneg fun z ↦ mul_nonneg hk (z.2.2 i).2.1
    exact hei ▸ le_add_of_nonneg_right (mul_nonneg hd.le hn)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Bolza cost on the augmented problem is exactly the projected physical cost. -/
theorem endpointSlackCost_project (a : ℝ) (hd : 0 < d)
    (y : ControlTime d →ᵇ (E × Slack))
    (σ : RelaxedControl (ControlTime d) Input (horizonProbability d hd))
    {L : (ℝ × E) → U → ℝ} (hL : Continuous (Function.uncurry L))
    (g : (ℝ × E) → (ℝ × E) → ℝ) :
    variableTimeCost (fun t y ↦ endpointSlackRunningCost L (t, y))
      (fun z w ↦ g (z.1, z.2.1) (w.1, w.2.1)) a d hd y σ =
    variableTimeCost (fun t x ↦ L (t, x)) g a d hd
      (endpointSlackProjectPath y) σ.endpointSlackProject := by
  let f (z : ControlTime d × U) := L (a + z.1, (y z.1).1) z.2
  have hf : Continuous f := hL.comp
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      (y.continuous.fst.comp continuous_fst)).prodMk continuous_snd)
  let J := g (a, (y (timeZero d hd.le)).1) (a + d, (y (timeEnd d hd.le)).1)
  change J + d * ∫ z, f (z.1, z.2.1) ∂σ.measure =
    J + d * ∫ z, f z ∂(σ.mapControl Prod.fst measurable_fst).measure
  rw [σ.integral_mapControl Prod.fst measurable_fst f hf.stronglyMeasurable.aestronglyMeasurable]

end OptimalControl

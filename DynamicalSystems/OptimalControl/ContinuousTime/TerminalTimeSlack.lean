/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedTimeRescaling
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# A nonnegative terminal-time slack for occupation controls

A scalar state integrates a compact nonnegative control rate. An endpoint
equality between the final time and this slack can therefore enforce an
upper terminal-time bound. Projection preserves the original state equation
and Bolza cost.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction

namespace OptimalControl

namespace RelaxedControl

variable {T U V W : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSpace W] {ν : ProbabilityMeasure T}

/-- Push only the control coordinate of an occupation measure through a
measurable map. The original time marginal is preserved. -/
noncomputable def mapControl (ρ : RelaxedControl T U ν) (f : U → V) (hf : Measurable f) :
    RelaxedControl T V ν := by
  refine ⟨ρ.1.map (Prod.map id f), ?_⟩
  apply Subtype.ext
  change Measure.map Prod.fst (Measure.map (Prod.map id f) ρ.measure) = ν.toMeasure
  rw [Measure.map_map measurable_fst (measurable_id.prodMap hf)]
  exact ρ.fst_measure

@[simp]
theorem mapControl_measure (ρ : RelaxedControl T U ν) (f : U → V) (hf : Measurable f) :
    (ρ.mapControl f hf).measure = ρ.measure.map (Prod.map id f) := rfl

/-- Pushforward of the conditional laws agrees with the conditional law of
the pushed occupation measure, almost everywhere in the time marginal. -/
theorem kernel_mapControl_ae [StandardBorelSpace U] [Nonempty U]
    [StandardBorelSpace V] [Nonempty V] (ρ : RelaxedControl T U ν)
    (f : U → V) (hf : Measurable f) :
    ∀ᵐ t ∂ν.toMeasure, (ρ.mapControl f hf).kernel t = (ρ.kernel t).map f := by
  have h : (ρ.mapControl f hf).kernel =ᵐ[ν.toMeasure] ρ.kernel.map f := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [(ρ.mapControl f hf).disintegrate, mapControl_measure, Measure.compProd_map hf,
      ρ.disintegrate]
  exact h.mono fun t ht ↦ ht.trans (Kernel.map_apply _ hf t)

theorem mapControl_mapControl (ρ : RelaxedControl T U ν)
    (f : U → V) (hf : Measurable f) (g : V → W) (hg : Measurable g) :
    (ρ.mapControl f hf).mapControl g hg = ρ.mapControl (g ∘ f) (hg.comp hf) := by
  apply Subtype.ext
  apply Subtype.ext
  change (ρ.measure.map (Prod.map id f)).map (Prod.map id g) =
    ρ.measure.map (Prod.map id (g ∘ f))
  rw [Measure.map_map (measurable_id.prodMap hg) (measurable_id.prodMap hf)]
  rfl

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- On each measurable time restriction, occupation integration after a
control-coordinate pushforward equals integration of the pulled field. -/
theorem setIntegral_mapControl (ρ : RelaxedControl T U ν) (f : U → V) (hf : Measurable f)
    {s : Set T} (hs : MeasurableSet s) (g : T × V → A)
    (hg : AEStronglyMeasurable g (ρ.mapControl f hf).measure) :
    (∫ z in s ×ˢ univ, g z ∂(ρ.mapControl f hf).measure) =
      ∫ z in s ×ˢ univ, g (z.1, f z.2) ∂ρ.measure := by
  have hp : (Prod.map id f) ⁻¹' (s ×ˢ univ) = s ×ˢ (univ : Set U) := by
    ext z
    simp
  rw [mapControl_measure, setIntegral_map (μ := ρ.measure) (hs.prod MeasurableSet.univ) hg
    (measurable_id.prodMap hf).aemeasurable, hp]
  rfl

theorem integral_mapControl (ρ : RelaxedControl T U ν) (f : U → V) (hf : Measurable f)
    (g : T × V → A) (hg : AEStronglyMeasurable g (ρ.mapControl f hf).measure) :
    (∫ z, g z ∂(ρ.mapControl f hf).measure) = ∫ z, g (z.1, f z.2) ∂ρ.measure :=
  integral_map (measurable_id.prodMap hf).aemeasurable hg

end RelaxedControl

/-- Original controls paired with a bounded nonnegative slack rate. -/
abbrev TerminalTimeSlackControl (U : Type*) := U × Icc (0 : ℝ) 1

instance terminalTimeSlackControl_nonempty {U : Type*} [Nonempty U] :
    Nonempty (TerminalTimeSlackControl U) :=
  ⟨(Classical.choice ‹Nonempty U›, ⟨0, le_rfl, zero_le_one⟩)⟩

namespace RelaxedControl

variable {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {ν : ProbabilityMeasure T}

/-- Lift a law by using the same fixed slack rate at every original atom. -/
noncomputable def terminalTimeSlackLift (ρ : RelaxedControl T U ν) (w : Icc (0 : ℝ) 1) :
    RelaxedControl T (TerminalTimeSlackControl U) ν :=
  ρ.mapControl (fun u ↦ (u, w)) (measurable_id.prodMk measurable_const)

/-- Remove the slack coordinate from a law. -/
noncomputable def terminalTimeSlackProject (ρ : RelaxedControl T (TerminalTimeSlackControl U) ν) :
    RelaxedControl T U ν :=
  ρ.mapControl Prod.fst measurable_fst

@[simp]
theorem terminalTimeSlackProject_lift (ρ : RelaxedControl T U ν) (w : Icc (0 : ℝ) 1) :
    (ρ.terminalTimeSlackLift w).terminalTimeSlackProject = ρ := by
  rw [terminalTimeSlackProject, terminalTimeSlackLift, mapControl_mapControl]
  apply Subtype.ext
  apply Subtype.ext
  exact Measure.map_id

/-- Conditional laws of the lifted occupation measure use the original law
and the same constant slack coordinate. -/
theorem kernel_terminalTimeSlackLift_ae
    [StandardBorelSpace U] [Nonempty U] (ρ : RelaxedControl T U ν) (w : Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂ν.toMeasure, (ρ.terminalTimeSlackLift w).kernel t =
      (ρ.kernel t).map (fun u ↦ (u, w)) :=
  ρ.kernel_mapControl_ae (fun u ↦ (u, w)) (measurable_id.prodMk measurable_const)

end RelaxedControl

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] {d : ℝ}

/-- The physical field, augmented by the slack rate. -/
def terminalTimeSlackDynamics (k : ℝ) (F : (ℝ × E) → U → E)
    (z : ℝ × (E × ℝ)) (u : TerminalTimeSlackControl U) : E × ℝ :=
  (F (z.1, z.2.1) u.1, k * u.2)

/-- The running cost ignores the additional slack state and control. -/
def terminalTimeSlackRunningCost (L : (ℝ × E) → U → ℝ)
    (z : ℝ × (E × ℝ)) (u : TerminalTimeSlackControl U) : ℝ :=
  L (z.1, z.2.1) u.1

/-- Lift an original path with a slack that starts at zero and grows with
constant rate. Its time argument is elapsed time. -/
noncomputable def terminalTimeSlackPath (x : ControlTime d →ᵇ E)
    (k : ℝ) (w : Icc (0 : ℝ) 1) : ControlTime d →ᵇ (E × ℝ) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun s ↦ (x s, k * (w : ℝ) * (s : ℝ)),
      x.continuous.prodMk (continuous_const.mul continuous_subtype_val)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem terminalTimeSlackPath_apply (x : ControlTime d →ᵇ E) (k : ℝ) (w : Icc (0 : ℝ) 1)
    (s : ControlTime d) : terminalTimeSlackPath x k w s = (x s, k * (w : ℝ) * (s : ℝ)) := rfl

/-- Recover the physical path from the augmented path. -/
noncomputable def terminalTimeSlackProjectPath (y : ControlTime d →ᵇ (E × ℝ)) :
    ControlTime d →ᵇ E :=
  BoundedContinuousFunction.mkOfCompact ⟨fun s ↦ (y s).1, y.continuous.fst⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem terminalTimeSlackProjectPath_apply (y : ControlTime d →ᵇ (E × ℝ))
    (s : ControlTime d) : terminalTimeSlackProjectPath y s = (y s).1 := rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem terminalTimeSlackProjectPath_lift (x : ControlTime d →ᵇ E) (k : ℝ) (w : Icc (0 : ℝ) 1) :
    terminalTimeSlackProjectPath (terminalTimeSlackPath x k w) = x :=
  BoundedContinuousFunction.ext fun _ ↦ rfl

/-- A fixed slack rate lifts an actual trajectory to the augmented dynamics. -/
theorem terminalTimeSlackTrajectory_lift (a : ℝ) (hd : 0 < d) (x : ControlTime d →ᵇ E)
    (ρ : RelaxedControl (ControlTime d) U (horizonProbability d hd))
    (k : ℝ) (w : Icc (0 : ℝ) 1) {F : (ℝ × E) → U → E}
    (hF : Continuous (Function.uncurry F))
    (hx : IsRelaxedTrajectory hd (fun t y ↦ F (a + t, y)) (x (timeZero d hd.le)) x ρ) :
    IsRelaxedTrajectory hd (fun t y ↦ terminalTimeSlackDynamics k F (a + t, y))
      (terminalTimeSlackPath x k w (timeZero d hd.le)) (terminalTimeSlackPath x k w)
      (ρ.terminalTimeSlackLift w) := by
  let f (z : ControlTime d × U) := F (a + z.1, x z.1) z.2
  let g (z : ControlTime d × TerminalTimeSlackControl U) :=
    terminalTimeSlackDynamics k F (a + z.1, terminalTimeSlackPath x k w z.1) z.2
  have hf : Continuous f := hF.comp
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      (x.continuous.comp continuous_fst)).prodMk continuous_snd)
  have hg : Continuous g := (hf.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd.snd))
  intro t
  let s := Ioc (timeZero d hd.le) t
  have hmap := ρ.setIntegral_mapControl (fun u ↦ (u, w)) (measurable_id.prodMk measurable_const)
    (s := s) measurableSet_Ioc g hg.stronglyMeasurable.aestronglyMeasurable
  change terminalTimeSlackPath x k w t = terminalTimeSlackPath x k w (timeZero d hd.le) +
    d • ∫ z in s ×ˢ univ, g z ∂(ρ.terminalTimeSlackLift w).measure
  rw [show (ρ.terminalTimeSlackLift w) =
      ρ.mapControl (fun u ↦ (u, w)) (measurable_id.prodMk measurable_const) from rfl, hmap]
  change terminalTimeSlackPath x k w t = terminalTimeSlackPath x k w (timeZero d hd.le) +
    d • ∫ z in s ×ˢ univ, (f z, k * (w : ℝ)) ∂ρ.measure
  rw [integral_pair (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    |>.integrableOn) (integrable_const _)]
  apply Prod.ext
  · exact hx t
  · change k * (w : ℝ) * (t : ℝ) = k * (w : ℝ) * 0 +
      d * ∫ _ in s ×ˢ (univ : Set U), (k * (w : ℝ)) ∂ρ.measure
    rw [setIntegral_const, smul_eq_mul, measureReal_def, ρ.measure_prod_univ measurableSet_Ioc]
    have ht := scale_horizonProbability_real_Ioc d hd (timeZero d hd.le) t t.2.1
    change d * (horizonProbability d hd).toMeasure.real s = (t : ℝ) - 0 at ht
    rw [sub_zero] at ht
    change k * (w : ℝ) * (t : ℝ) = k * (w : ℝ) * 0 +
      d * ((horizonProbability d hd).toMeasure.real s * (k * (w : ℝ)))
    rw [← ht]
    ring

/-- Projecting an actual augmented trajectory recovers the original dynamics.
The integrated slack is always at least its initial value. -/
theorem terminalTimeSlackTrajectory_project (a : ℝ) (hd : 0 < d)
    (y : ControlTime d →ᵇ (E × ℝ))
    (σ : RelaxedControl (ControlTime d) (TerminalTimeSlackControl U) (horizonProbability d hd))
    (k : ℝ) (hk : 0 ≤ k) {F : (ℝ × E) → U → E}
    (hF : Continuous (Function.uncurry F))
    (hy : IsRelaxedTrajectory hd (fun t z ↦ terminalTimeSlackDynamics k F (a + t, z))
      (y (timeZero d hd.le)) y σ) :
    IsRelaxedTrajectory hd (fun t x ↦ F (a + t, x))
      ((y (timeZero d hd.le)).1) (terminalTimeSlackProjectPath y) σ.terminalTimeSlackProject ∧
      ∀ t, (y (timeZero d hd.le)).2 ≤ (y t).2 := by
  let f (z : ControlTime d × U) := F (a + z.1, (y z.1).1) z.2
  let g (z : ControlTime d × TerminalTimeSlackControl U) :=
    terminalTimeSlackDynamics k F (a + z.1, y z.1) z.2
  have hf : Continuous f := hF.comp
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      (y.continuous.fst.comp continuous_fst)).prodMk continuous_snd)
  have hg : Continuous g := (hf.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd.snd))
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
  · intro t
    let s := Ioc (timeZero d hd.le) t
    have he := congrArg Prod.snd (hy t)
    change (y t).2 = (y (timeZero d hd.le)).2 +
      d * (∫ z in s ×ˢ univ, g z ∂σ.measure).2 at he
    rw [snd_integral hi.integrableOn] at he
    have hn : 0 ≤ ∫ z in s ×ˢ univ, (g z).2 ∂σ.measure :=
      integral_nonneg fun z ↦ mul_nonneg hk z.2.2.2.1
    exact he ▸ le_add_of_nonneg_right (mul_nonneg hd.le hn)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Bolza cost on the augmented problem is exactly the projected physical
cost for every occupation pair. -/
theorem terminalTimeSlackCost_project (a : ℝ) (hd : 0 < d)
    (y : ControlTime d →ᵇ (E × ℝ))
    (σ : RelaxedControl (ControlTime d) (TerminalTimeSlackControl U) (horizonProbability d hd))
    {L : (ℝ × E) → U → ℝ} (hL : Continuous (Function.uncurry L))
    (g : (ℝ × E) → (ℝ × E) → ℝ) :
    variableTimeCost (fun t y ↦ terminalTimeSlackRunningCost L (t, y))
      (fun z w ↦ g (z.1, z.2.1) (w.1, w.2.1)) a d hd y σ =
    variableTimeCost (fun t x ↦ L (t, x)) g a d hd
      (terminalTimeSlackProjectPath y) σ.terminalTimeSlackProject := by
  let f (z : ControlTime d × U) := L (a + z.1, (y z.1).1) z.2
  have hf : Continuous f := hL.comp
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      (y.continuous.fst.comp continuous_fst)).prodMk continuous_snd)
  let J := g (a, (y (timeZero d hd.le)).1) (a + d, (y (timeEnd d hd.le)).1)
  change J + d * ∫ z, f (z.1, z.2.1) ∂σ.measure =
    J + d * ∫ z, f z ∂(σ.mapControl Prod.fst measurable_fst).measure
  rw [σ.integral_mapControl Prod.fst measurable_fst f hf.stronglyMeasurable.aestronglyMeasurable]

end OptimalControl

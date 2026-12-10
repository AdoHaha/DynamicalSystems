/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.ClockPMPAlgebra
public import DynamicalSystems.OptimalControl.ContinuousTime.CompactRelaxedField
import DynamicalSystems.OptimalControl.ContinuousTime.AffineControlPath
import DynamicalSystems.OptimalControl.ContinuousTime.OccupationHamiltonianMinimum
import Mathlib.MeasureTheory.Integral.Prod

/-! A clock-augmented Bolza problem in Mayer form. Its additional scalar state
stores the integral of the scaled running cost. -/

public section

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction Interval Topology ContDiff
open ContinuousLinearMap

namespace OptimalControl

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The state consists of the existing clock state and the accumulated cost. -/
abbrev ClockMayerState (E : Type*) := ClockState E × ℝ

local notation "Clock" => ClockState E
local notation "Mayer" => ClockMayerState E
local notation "PhysicalEndpoints" => (ℝ × E) × (ℝ × E)

/-- The clock system with its integrated cost coordinate. -/
@[expose] def clockMayerDynamics (F : (ℝ × E) → U → E) (L : (ℝ × E) → U → ℝ)
    (q : Mayer) (u : U) : Mayer :=
  (clockAugmentedDynamics (fun t x ↦ F (t, x)) q.1 u, clockAugmentedRunningCost L q.1 u)

/-- The augmented vector field is independent of the accumulated cost. -/
@[expose] noncomputable def clockMayerDynamicsDerivative
    (F : (ℝ × E) → U → E) (L : (ℝ × E) → U → ℝ)
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ) (q : Mayer) (u : U) : Mayer →L[ℝ] Mayer :=
  ((clockAugmentedDynamicsDerivative F DF q.1 u).prod
    (clockAugmentedRunningCostDerivative L DL q.1 u)).comp (fst ℝ Clock ℝ)

/-- The constraint sees the physical endpoint times and states. -/
@[expose] noncomputable def clockMayerEndpointProjection : Mayer × Mayer →L[ℝ] PhysicalEndpoints :=
  clockEndpointProjection.comp
    (((fst ℝ Clock ℝ).comp (fst ℝ Mayer Mayer)).prod
      ((fst ℝ Clock ℝ).comp (snd ℝ Mayer Mayer)))

/-- The physical endpoint coordinates are free directions of the projection. -/
theorem clockMayerEndpointProjection_surjective :
    Function.Surjective (clockMayerEndpointProjection (E := E)) := by
  intro z
  exact ⟨(((z.1, 0), 0), ((z.2, 0), 0)), rfl⟩

/-- Subtracting the initial cost coordinate accommodates its free initial
value while recovering the running cost between endpoints. -/
@[expose] noncomputable def clockMayerCostIncrement : Mayer × Mayer →L[ℝ] ℝ :=
  (snd ℝ Clock ℝ).comp (snd ℝ Mayer Mayer) - (snd ℝ Clock ℝ).comp (fst ℝ Mayer Mayer)

theorem hasFDerivAt_clockMayerDynamics {F : (ℝ × E) → U → E} {L : (ℝ × E) → U → ℝ}
    {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E} {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    {q : Mayer} {u : U} (hF : HasFDerivAt (F · u) (DF q.1.1 u) q.1.1)
    (hL : HasFDerivAt (L · u) (DL q.1.1 u) q.1.1) :
    HasFDerivAt (clockMayerDynamics F L · u) (clockMayerDynamicsDerivative F L DF DL q u) q :=
  ((hasFDerivAt_clockAugmentedDynamics hF).prodMk (hasFDerivAt_clockAugmentedRunningCost hL)).comp
    q (fst ℝ Clock ℝ).hasFDerivAt

section Continuous

variable [TopologicalSpace U]

theorem continuous_clockMayerDynamics {F : (ℝ × E) → U → E} {L : (ℝ × E) → U → ℝ}
    (hF : Continuous (Function.uncurry F)) (hL : Continuous (Function.uncurry L)) :
    Continuous (Function.uncurry (clockMayerDynamics F L)) := by
  have hp : Continuous (fun z : Mayer × U ↦ (z.1.1.1, z.2)) :=
    continuous_fst.fst.fst.prodMk continuous_snd
  exact ((continuous_fst.fst.snd.prodMk (continuous_fst.fst.snd.smul (hF.comp hp))).prodMk
    continuous_const).prodMk (continuous_fst.fst.snd.mul (hL.comp hp))

theorem continuous_clockMayerDynamicsDerivative
    {F : (ℝ × E) → U → E} {L : (ℝ × E) → U → ℝ}
    {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E} {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    (hF : Continuous (Function.uncurry F)) (hL : Continuous (Function.uncurry L))
    (hDF : Continuous (Function.uncurry DF)) (hDL : Continuous (Function.uncurry DL)) :
    Continuous (Function.uncurry (clockMayerDynamicsDerivative F L DF DL)) := by
  have hp : Continuous (fun z : Mayer × U ↦ (z.1.1, z.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have hd := (continuous_clockAugmentedDynamicsDerivative hF hDF).comp hp
  have hc := (continuous_clockAugmentedRunningCostDerivative hL hDL).comp hp
  exact ((prodL ℝ).continuous.comp (hd.prodMk hc)).clm_comp_const _

end Continuous

section Trajectory

variable [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "Time" => ControlTime 1
local notation "zeroTime" => timeZero 1 zero_le_one
local notation "endTime" => timeEnd 1 zero_le_one

/-- Recover the clock component of a cost-augmented trajectory. -/
@[expose] noncomputable def clockMayerProject (q : Time →ᵇ Mayer) : Time →ᵇ Clock :=
  BoundedContinuousFunction.mkOfCompact ⟨fun s ↦ (q s).1, q.continuous.fst⟩

omit [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] in
@[simp] theorem clockMayerProject_apply (q : Time →ᵇ Mayer) (s : Time) :
    clockMayerProject q s = (q s).1 := rfl

omit [Nonempty U] [CompleteSpace E] in
/-- The actual occupation dynamics split into their clock solution and the
primitive for the scalar cost coordinate. -/
theorem isRelaxedTrajectory_clockMayer_iff
    {F : (ℝ × E) → U → E} {L : (ℝ × E) → U → ℝ}
    (hF : Continuous (Function.uncurry F)) (hL : Continuous (Function.uncurry L))
    (q : Time →ᵇ Mayer) (ρ : RelaxedControl Time U (horizonProbability 1 zero_lt_one))
    (z₀ : Mayer) :
    IsRelaxedTrajectory zero_lt_one (fun _ ↦ clockMayerDynamics F L) z₀ q ρ ↔
      IsRelaxedTrajectory zero_lt_one (fun _ ↦ clockAugmentedDynamics (fun t x ↦ F (t, x)))
        z₀.1 (clockMayerProject q) ρ ∧
      ∀ s : Time, (q s).2 = z₀.2 + ∫ z in Ioc zeroTime s ×ˢ univ,
        clockAugmentedRunningCost L (q z.1).1 z.2 ∂ρ.measure := by
  have hI (s : Time) : IntegrableOn (fun z : Time × U ↦ clockMayerDynamics F L (q z.1) z.2)
      (Ioc zeroTime s ×ˢ univ) ρ.measure :=
    (((continuous_clockMayerDynamics hF hL).comp
      ((q.continuous.comp continuous_fst).prodMk continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
  have hsplit (s : Time) :
      (∫ z in Ioc zeroTime s ×ˢ univ, clockMayerDynamics F L (q z.1) z.2 ∂ρ.measure) =
        ((∫ z in Ioc zeroTime s ×ˢ univ,
          clockAugmentedDynamics (fun t x ↦ F (t, x)) (q z.1).1 z.2 ∂ρ.measure),
          ∫ z in Ioc zeroTime s ×ˢ univ,
          clockAugmentedRunningCost L (q z.1).1 z.2 ∂ρ.measure) := by
    exact integral_pair
      ((fst ℝ Clock ℝ).integrable_comp (hI s)) ((snd ℝ Clock ℝ).integrable_comp (hI s))
  constructor
  · intro h
    constructor
    · intro s
      have hh := h s
      rw [one_smul, hsplit] at hh
      simpa only [one_smul, clockMayerProject_apply,
        Prod.fst_add] using congrArg Prod.fst hh
    · intro s
      have hh := h s
      rw [one_smul, hsplit] at hh
      exact congrArg Prod.snd hh
  · rintro ⟨hclock, hcost⟩ s
    rw [one_smul, hsplit]
    exact Prod.ext (by
      simpa only [one_smul, clockMayerProject_apply,
        Prod.fst_add] using hclock s) (hcost s)

omit [CompleteSpace E] in
/-- Extend any clock trajectory by the primitive of its running cost. -/
theorem exists_clockMayer_lift
    {F : (ℝ × E) → U → E} {L : (ℝ × E) → U → ℝ}
    (hF : Continuous (Function.uncurry F)) (hL : Continuous (Function.uncurry L))
    (q : Time →ᵇ Clock) (ρ : RelaxedControl Time U (horizonProbability 1 zero_lt_one))
    (hsol : IsRelaxedTrajectory zero_lt_one
      (fun _ ↦ clockAugmentedDynamics (fun t x ↦ F (t, x))) (q zeroTime) q ρ) :
    ∃ ζ : Time →ᵇ Mayer, clockMayerProject ζ = q ∧
      IsRelaxedTrajectory zero_lt_one (fun _ ↦ clockMayerDynamics F L) (q zeroTime, 0) ζ ρ := by
  let f (z : Clock × U) := clockAugmentedRunningCost L z.1 z.2
  have hf : Continuous f :=
    continuous_fst.snd.mul (hL.comp (continuous_fst.fst.prodMk continuous_snd))
  let proj := projIcc (0 : ℝ) 1 zero_le_one
  let avg (t : Time) := ∫ u, f (q t,u) ∂ρ.kernel t
  let integralCost (t : ℝ) := ∫ s in 0..t, avg (proj s)
  have hi : IntervalIntegrable (fun s ↦ avg (proj s)) volume 0 1 :=
    intervalIntegrable_relaxed_average zero_lt_one (F := fun x u ↦ f (x,u)) hf ρ
      q.toContinuousMap
  have hc : ContinuousOn integralCost (Icc 0 1) :=
    uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff' (by simp)).mp hi)
  let ζ : Time →ᵇ Mayer := BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ (q t, integralCost t), q.continuous.prodMk hc.domRestrict⟩
  have he : clockMayerProject ζ = q := BoundedContinuousFunction.ext (fun _ ↦ rfl)
  refine ⟨ζ, he, (isRelaxedTrajectory_clockMayer_iff hF hL ζ ρ (q zeroTime, 0)).mpr
    ⟨he ▸ hsol, ?_⟩⟩
  intro t
  let g : Time × U → ℝ := fun z ↦ f (q z.1, z.2)
  have hg : Continuous g := hf.comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)
  have hgi : Integrable g ρ.measure :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := integral_horizon_prefix zero_lt_one avg t
  rw [one_smul, ρ.setIntegral_kernel measurableSet_Ioc hgi.integrableOn] at hs
  change integralCost t = 0 + ∫ z in Ioc zeroTime t ×ˢ univ, g z ∂ρ.measure
  simpa only [zero_add] using hs.symm

omit [CompleteSpace E] in
/-- The Mayer endpoint cost equals the original Bolza cost on each augmented
trajectory. The clock projection determines the endpoint constraint. -/
theorem clockMayerCost_eq_clockAugmentedCost
    {F : (ℝ × E) → U → E} {L : (ℝ × E) → U → ℝ}
    (hF : Continuous (Function.uncurry F)) (hL : Continuous (Function.uncurry L))
    (g : PhysicalEndpoints → ℝ)
    (q : Time →ᵇ Mayer) (ρ : RelaxedControl Time U (horizonProbability 1 zero_lt_one))
    (hsol : IsRelaxedTrajectory zero_lt_one (fun _ ↦ clockMayerDynamics F L) (q zeroTime) q ρ) :
    g (clockMayerEndpointProjection (q zeroTime, q endTime)) +
      clockMayerCostIncrement (q zeroTime, q endTime) =
        clockAugmentedCost (fun t x ↦ L (t, x)) (fun v w ↦ g (v, w)) (clockMayerProject q) ρ := by
  have h := (isRelaxedTrajectory_clockMayer_iff hF hL q ρ (q zeroTime)).mp hsol |>.2 endTime
  let f : Time × U → ℝ := fun z ↦ clockAugmentedRunningCost L (q z.1).1 z.2
  have hc : Continuous f :=
    (q.continuous.comp continuous_fst).fst.snd.mul (hL.comp
      ((q.continuous.comp continuous_fst).fst.fst.prodMk continuous_snd))
  have hi : Integrable f ρ.measure :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let avg (t : Time) := ∫ u, f (t,u) ∂ρ.kernel t
  have hv := integral_horizon_prefix zero_lt_one avg endTime
  rw [one_smul, ρ.setIntegral_kernel measurableSet_Ioc hi.integrableOn] at hv
  have hw := integral_horizon_eq_intervalIntegral zero_lt_one avg
  rw [one_smul, ρ.integral_kernel hi] at hw
  change _ = ∫ s in 0..1, avg (projIcc 0 1 zero_le_one s) at hv
  rw [← hw] at hv
  change (q endTime).2 = (q zeroTime).2 +
    ∫ z in Ioc zeroTime endTime ×ˢ univ, f z ∂ρ.measure at h
  change g ((q zeroTime).1.1, (q endTime).1.1) + ((q endTime).2 - (q zeroTime).2) =
    g ((q zeroTime).1.1, (q endTime).1.1) + ∫ z, f z ∂ρ.measure
  rw [h, hv]
  ring

end Trajectory

end OptimalControl

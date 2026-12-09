/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

import DynamicalSystems.OptimalControl.ContinuousTime.AffineControlPath
public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedTrajectories
import DynamicalSystems.OptimalControl.ContinuousTime.StateMultiplierCostate

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The interval form of the relaxed trajectory equation after disintegration. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction Interval Topology

namespace OptimalControl

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
  [CompactSpace U] [Nonempty U]

/-- Disintegration identifies an actual relaxed trajectory with the primitive
of its averaged field on the real horizon. The clamped extension inherits
absolute continuity and the differential equation almost everywhere. -/
theorem relaxedTrajectory_clamp_integral {T : ℝ} (hT : 0 < T)
    {f : ControlTime T → E → U → E}
    (hf : Continuous (fun z : (ControlTime T × E) × U ↦ f z.1.1 z.1.2 z.2))
    {x₀ : E} {x : ControlTime T →ᵇ E}
    {ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT)}
    (hx : IsRelaxedTrajectory hT f x₀ x ρ) :
    let xExt := fun t ↦ x (projIcc 0 T hT.le t)
    let v := fun t ↦ ∫ u, f (projIcc 0 T hT.le t) (xExt t) u ∂ρ.kernel (projIcc 0 T hT.le t)
    IntervalIntegrable v volume 0 T ∧
      (∀ s ∈ Icc (0 : ℝ) T, xExt s = x₀ + ∫ r in (0 : ℝ)..s, v r) ∧
      AbsolutelyContinuousOnInterval xExt 0 T ∧
      (∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) T → HasDerivAt xExt (v t) t) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let xExt := fun t ↦ x (projIcc 0 T hT.le t)
  let g : ControlTime T × U → E := fun z ↦ f z.1 (x z.1) z.2
  let avg : ControlTime T → E := fun t ↦ ∫ u, g (t,u) ∂ρ.kernel t
  let v : ℝ → E := fun t ↦ avg (projIcc 0 T hT.le t)
  have hc : Continuous g := hf.comp
    ((continuous_fst.prodMk (x.continuous.comp continuous_fst)).prodMk continuous_snd)
  have hi : Integrable g ρ.measure :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : Measurable avg := (ρ.stronglyMeasurable_average hc.stronglyMeasurable).measurable
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hM' (t : ControlTime T) : ‖avg t‖ ≤ M := by
    simpa [Measure.real, avg] using norm_integral_le_of_norm_le_const
      (μ := ρ.kernel t) (f := fun u ↦ g (t,u))
      (Eventually.of_forall fun u ↦ hM (t,u) (mem_univ _))
  have hv : IntervalIntegrable v volume 0 T :=
    intervalIntegrable_horizon_extend hT hm hM'
  have hprimitive (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      xExt s = x₀ + ∫ r in (0 : ℝ)..s, v r := by
    let t : ControlTime T := ⟨s, hs⟩
    have h := hx t
    change x t = x₀ + T • ∫ z in Ioc (timeZero T hT.le) t ×ˢ univ, g z ∂ρ.measure at h
    rw [← ρ.setIntegral_kernel measurableSet_Ioc hi.integrableOn,
      integral_horizon_prefix hT avg] at h
    change xExt s = x₀ + ∫ r in (0 : ℝ)..s, v r
    rw [show xExt s = x t from by
      unfold xExt
      exact congrArg x (projIcc_of_mem hT.le hs)]
    exact h
  have hvAC : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in (0 : ℝ)..s, v r) 0 T :=
    BoundedState.absolutelyContinuousOnInterval_integral hv
  have hxAC : AbsolutelyContinuousOnInterval xExt 0 T := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x₀) 0 T :=
      (LipschitzOnWith.of_dist_le_mul (K := 0) (by simp)).absolutelyContinuousOnInterval
    have h := hconst.fun_add hvAC
    apply h.congr
    rw [uIcc_of_le hT.le]
    exact fun s hs ↦ (hprimitive s hs).symm
  have hae : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) T → HasDerivAt xExt (v t) t := by
    filter_upwards [hv.ae_hasDerivAt_integral,
      (Ioo_ae_eq_Icc : Ioo (0 : ℝ) T =ᵐ[volume] Icc 0 T)] with t ht he htI
    have htIoo : t ∈ Ioo (0 : ℝ) T := by exact he.mpr htI
    have h := (ht (uIcc_of_le hT.le ▸ htI) 0 left_mem_uIcc).const_add x₀
    apply h.congr_of_eventuallyEq
    exact eventuallyEq_of_mem (Icc_mem_nhds htIoo.1 htIoo.2) fun s hs ↦ hprimitive s hs
  exact ⟨hv, hprimitive, hxAC, hae⟩

end OptimalControl

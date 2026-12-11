/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.InfiniteHorizonBellman
import DynamicalSystems.Stability.Barbalat
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotic convergence from a finite half-line cost

Barbălat's lemma applies to any feasible trajectory with finite cost and uniformly
continuous running cost. For an optimal trajectory the Bellman identity gives the
actual value decrease, even when differentiability fails at switches.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace OptimalControl.InfiniteHorizon

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace U] {P : InfiniteHorizon X U} {s : ℝ} {x₀ : X}
  {x : ℝ → X} {u : ℝ → U}

/-- Finite nonnegative cost gives integrability on the entire half-line. -/
theorem Admissible.integrable_stage (h : P.Admissible s x₀ x u)
    (hf : P.cost s x u < ∞) :
    IntegrableOn (fun t ↦ (P.stage t (x t) (u t) : ℝ)) (Ici s) :=
  integrable_toReal_of_lintegral_ne_top h.stage_measurable.coe_nnreal_ennreal hf.ne

/-- Under uniform continuity, a finite cost forces the running cost to vanish. -/
theorem Admissible.stage_tendsto_zero (h : P.Admissible s x₀ x u)
    (hf : P.cost s x u < ∞)
    (huc : UniformContinuousOn (fun t ↦ (P.stage t (x t) (u t) : ℝ)) (Ici s)) :
    Tendsto (fun t ↦ (P.stage t (x t) (u t) : ℝ)) atTop (𝓝 0) := by
  let f := fun t ↦ (P.stage t (x t) (u t) : ℝ)
  have hc : UniformContinuousOn (fun t ↦ f (s + t)) (Ici 0) :=
    huc.comp (uniformContinuous_const.add uniformContinuous_id).uniformContinuousOn
      (fun t ht ↦ le_add_of_nonneg_right ht)
  have hi : IntegrableOn f (Ioi s) := (h.integrable_stage hf).mono_set Ioi_subset_Ici_self
  have ht := intervalIntegral_tendsto_integral_Ioi s hi
    (tendsto_atTop_add_const_left atTop s tendsto_id)
  have hz := Barbalat.tendsto_zero_of_uniformContinuousOn_of_tendsto_intervalIntegral_real hc
    ⟨_, by simpa only [intervalIntegral.integral_comp_add_left, add_zero, id_eq] using ht⟩
  simpa [Function.comp_def, f] using hz.comp (tendsto_atTop_add_const_left atTop (-s) tendsto_id)

/-- An optimal pair gives the value identity on every interval and state convergence
under uniform continuity of the running cost and quadratic coercivity along the pair. -/
theorem Optimal.convergence (h : P.Optimal s x₀ x u)
    (huc : UniformContinuousOn (fun t ↦ (P.stage t (x t) (u t) : ℝ)) (Ici s))
    {c : ℝ} (hc : 0 < c)
    (hcoercive : ∀ t ∈ Ici s, c * ‖x t‖ ^ 2 ≤ (P.stage t (x t) (u t) : ℝ)) :
    (∀ a b, s ≤ a → a ≤ b →
      P.value a (x a) = P.prefixCost a b x u + P.value b (x b)) ∧
    Tendsto (fun t ↦ (P.stage t (x t) (u t) : ℝ)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) := by
  have hw := h.1.stage_tendsto_zero h.2.1 huc
  refine ⟨fun _ _ ha hb ↦ h.bellman ha hb, hw, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hz := Barbalat.tendsto_zero_of_tendsto_zero_of_sq_le
    (e := fun t ↦ ‖x (s + t)‖) hc (hw.comp (tendsto_atTop_add_const_left atTop s tendsto_id))
    (fun t ht ↦ hcoercive _ (le_add_of_nonneg_right ht))
  simpa [Function.comp_def] using hz.comp (tendsto_atTop_add_const_left atTop (-s) tendsto_id)

end OptimalControl.InfiniteHorizon

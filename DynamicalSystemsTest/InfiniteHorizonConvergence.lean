/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.InfiniteHorizonConvergence
import DynamicalSystems.Mathlib.Analysis.Calculus.ACIntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Scalar infinite-horizon LQR

For the integrator starting at one, the minimum integral of x² + u² is one. A competitor
with smaller cost would stay uniformly away from zero by the finite-interval energy
inequality, making its cost infinite. No limiting state is assumed for competitors.
-/

open Filter MeasureTheory Set Real OptimalControl InfiniteHorizon ACIntegrationByParts
open scoped ENNReal NNReal Topology

noncomputable section

namespace HalfLineLQR

/-- Scalar integrator with quadratic effort and state penalties. -/
def problem : InfiniteHorizon ℝ ℝ where
  dynamics _ _ u := u
  stage _ x u := ⟨x ^ 2 + u ^ 2, by positivity⟩
  controls := univ

private theorem energy_lower {x u : ℝ → ℝ} (ha : problem.Admissible 0 1 x u)
    {T : ℝ} (hT : 0 ≤ T)
    (hi : IntervalIntegrable (fun t ↦ x t ^ 2 + u t ^ 2) volume 0 T) :
    1 - x T ^ 2 ≤ ∫ t in (0 : ℝ)..T, x t ^ 2 + u t ^ 2 := by
  have hu : IntervalIntegrable u volume 0 T := ha.integrable 0 T le_rfl hT
  let y := fun t ↦ (1 : ℝ) + ∫ r in (0 : ℝ)..t, u r
  have he (t : ℝ) (ht : 0 ≤ t) : x t = y t := by
    simpa only [ha.initial, y, problem] using ha.evolution 0 t le_rfl ht
  have hy : ContinuousOn y (uIcc 0 T) :=
    (absolutelyContinuousOnInterval_primitive hu).continuousOn
  have hprod := integral_mul_add_mul_eq_sub_of_primitive (a₀ := 1) (c₀ := 1) hu hu
  have hm := intervalIntegral.integral_mono_on hT
    ((hu.mul_continuousOn hy).add (hu.continuousOn_mul hy)).neg hi (by
      intro t ht
      simp only [Pi.neg_apply, he t ht.1]
      nlinarith [sq_nonneg (u t + y t)])
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hm
  rw [he T hT]
  unfold y at *
  linarith

/-- Every admissible pair costs at least one, including nonsmooth and divergent pairs. -/
theorem cost_lower {x u : ℝ → ℝ} (ha : problem.Admissible 0 1 x u) :
    1 ≤ problem.cost 0 x u := by
  by_contra! h
  have hf := h.trans ENNReal.one_lt_top
  let g := fun t ↦ x t ^ 2 + u t ^ 2
  have hi : IntegrableOn g (Ici 0) := ha.integrable_stage hf
  let J := ∫ t in Ici 0, g t
  have hJ : J < 1 := by
    have hc : problem.cost 0 x u = ENNReal.ofReal J :=
      lintegral_coe_eq_integral (fun t ↦ problem.stage t (x t) (u t)) hi
    rw [hc, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h
  have hbound (T : ℝ) (hT : 0 ≤ T) : (∫ t in (0 : ℝ)..T, g t) ≤ J := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun t ↦ by
      change 0 ≤ g t
      unfold g
      positivity) (Filter.Eventually.of_forall fun _ hmem ↦ hmem.1.le)
  have hg (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable g volume 0 T :=
    IntegrableOn.intervalIntegrable (hi.mono_set (by
      rw [uIcc_of_le hT]
      exact Icc_subset_Ici_self))
  have hl (t : ℝ) (ht : 0 ≤ t) : 1 - J ≤ g t := by
    have he := (energy_lower ha ht (hg t ht)).trans (hbound t ht)
    unfold g
    nlinarith [sq_nonneg (u t)]
  have hd : 0 < 1 - J := sub_pos.mpr hJ
  have ht := (one_div_pos.mpr hd).le
  have hcontra := (intervalIntegral.integral_mono_on ht intervalIntegrable_const
    (hg _ ht) (fun t hmem ↦ hl t hmem.1)).trans (hbound _ ht)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_div_mul_cancel hd.ne'] at hcontra
  exact hJ.not_ge hcontra

/-- Optimal state with feedback u = -x. -/
def state (t : ℝ) := exp (-t)

private theorem running (t : ℝ) :
    (problem.stage t (state t) (-state t) : ℝ) = 2 * exp (-2 * t) := by
  change state t ^ 2 + (-state t) ^ 2 = _
  rw [show -2 * t = -t + -t by ring, exp_add]
  unfold state
  ring

private theorem feasible : problem.Admissible 0 1 state (-state) := by
  have hc : Continuous state := by unfold state; fun_prop
  refine ⟨le_rfl, by simp [state], hc.neg.aemeasurable, ?_, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ ↦ mem_univ _
  · exact ((hc.pow 2).add (hc.neg.pow 2)).subtype_mk _ |>.aemeasurable
  · exact fun a b _ _ ↦ hc.neg.intervalIntegrable a b
  · intro a b _ _
    have hd (t : ℝ) : HasDerivAt state (-state t) t := by
      unfold state
      simpa using (hasDerivAt_id' t).neg.exp
    change state b = state a + ∫ t in a..b, -state t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hd t) (hc.neg.intervalIntegrable _ _)]
    ring

private theorem state_cost : problem.cost 0 state (-state) = 1 := by
  have hi : IntegrableOn (fun t ↦ 2 * exp (-2 * t)) (Ici 0) := by
    rw [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul 2
  unfold cost
  rw [lintegral_coe_eq_integral (fun t ↦ problem.stage t (state t) ((-state) t))]
  · simp only [Pi.neg_apply, running, ← restrict_Ioi_eq_restrict_Ici,
      integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
    norm_num
  · simp only [Pi.neg_apply, running]
    exact hi

private theorem regular :
    UniformContinuousOn (fun t ↦ (problem.stage t (state t) ((-state) t) : ℝ)) (Ici 0) := by
  simp only [Pi.neg_apply, running]
  apply LipschitzOnWith.uniformContinuousOn (K := 4)
  apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun t ↦ 2 * (exp (-2 * t) * (-2)))
  · intro t _
    simpa using ((((hasDerivAt_id' t).const_mul (-2)).exp).const_mul 2).hasDerivWithinAt
  · intro t ht
    have hx : exp (-2 * t) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht)
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    norm_num [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    rw [neg_mul] at hx
    linarith

/-- The measured cost attains the infimum, the Bellman decrease holds on every finite
interval, and both the running cost and the state converge to zero. -/
theorem feedback_optimal :
    problem.Optimal 0 1 state (-state) ∧ problem.value 0 1 = 1 ∧
    (∀ a b, 0 ≤ a → a ≤ b →
      problem.value a (state a) = problem.prefixCost a b state (-state) +
        problem.value b (state b)) ∧
    Tendsto (fun t ↦ (problem.stage t (state t) ((-state) t) : ℝ)) atTop (𝓝 0) ∧
    Tendsto state atTop (𝓝 0) := by
  have ho : problem.Optimal 0 1 state (-state) :=
    optimal_iff.mpr ⟨feasible, state_cost.trans_lt ENNReal.one_lt_top,
      fun _ _ h ↦ state_cost.trans_le (cost_lower h)⟩
  refine ⟨ho, ho.2.2.symm.trans state_cost, ho.convergence regular zero_lt_one ?_⟩
  intro t _
  change 1 * ‖state t‖ ^ 2 ≤ state t ^ 2 + (-state t) ^ 2
  rw [one_mul, Real.norm_eq_abs, sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

#print axioms feedback_optimal

end HalfLineLQR

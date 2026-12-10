/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.LinearGrowthMayerPMP

open Set MeasureTheory OptimalControl
open scoped BoundedContinuousFunction

namespace LinearGrowthMayerRegression

private abbrev Control := Icc (-1 : ℝ) 1

private instance : Nonempty Control := ⟨⟨1, by norm_num⟩⟩

private noncomputable def problem : LinearGrowthProblem ℝ Control where
  horizon := 2
  horizon_pos := by norm_num
  initial := -1
  dynamics := fun _ x u ↦ x + (u : ℝ)
  dynamics_continuous := continuous_fst.snd.add (continuous_subtype_val.comp continuous_snd)
  growthConstant := 1
  growthRate := 1
  dynamics_growth := fun _ x u ↦ by
    have hu : ‖(u : ℝ)‖ ≤ 1 := by simpa [Real.norm_eq_abs] using abs_le.mpr u.2
    simpa [add_comm] using (norm_add_le x (u : ℝ)).trans (add_le_add_right hu ‖x‖)
  runningCost := fun _ _ _ ↦ 0
  runningCost_continuous := continuous_const
  terminalCost := id
  terminalCost_continuous := continuous_id
  target := univ
  target_closed := isClosed_univ
  stateConstraint := fun _ ↦ univ
  stateConstraint_closed := fun _ ↦ isClosed_univ

private noncomputable def constantPath : problem.Path := BoundedContinuousFunction.const _ (-1)

private theorem feasible : problem.OrdinaryAdmissible constantPath (fun _ ↦ ⟨1, by norm_num⟩) := by
  refine ⟨measurable_const, ?_, trivial, fun _ ↦ trivial⟩
  intro t
  change (-1 : ℝ) = -1 + (2 : ℝ) • ∫ _ in Ioc (timeZero 2 _) t,
    ((-1 : ℝ) + 1) ∂horizonProbability 2 _
  simp

/-- The existence theorem produces an actual relaxed minimizer of a
state-dependent problem and the normal PMP gives its nonzero terminal adjoint. -/
theorem exists_minimizer_with_negative_terminal_adjoint :
    ∃ γ ρ, problem.RelaxedAdmissible γ ρ ∧
      (∀ ζ σ, problem.RelaxedAdmissible ζ σ → problem.relaxedCost γ ρ ≤ problem.relaxedCost ζ σ) ∧
      problem.relaxedCost γ ρ ≤ -1 ∧ ∃ c : ℝ, 0 < c ∧ ∃ p : ℝ → ℝ, Continuous p ∧ p 2 = -c := by
  obtain ⟨γ, ρ, hadm, hmin, c, p, hc, hp, _, hterminal, _⟩ :=
    problem.exists_normalMayerPMP_of_linearGrowth rfl
      (continuous_fst.add (continuous_subtype_val.comp continuous_snd)) continuous_const
      (fun x u ↦ (hasFDerivAt_id x).add_const (u : ℝ)) rfl contDiff_id rfl (fun _ ↦ rfl)
      ⟨constantPath, _, feasible.to_relaxed⟩
  have hcost := hmin _ _ feasible.to_relaxed
  have hval : p 2 = -c := by
    have h := hterminal (1 : ℝ)
    change -(@inner ℝ ℝ _ (p 2) 1) = c * fderiv ℝ id (γ (timeEnd 2 _)) 1 at h
    simpa [Real.inner_apply, fderiv_id, neg_eq_iff_eq_neg] using h
  have hconstantCost (σ : problem.Relaxed) : problem.relaxedCost constantPath σ = -1 := by
    change -1 + 2 * (∫ _ : problem.Time × Control, (0 : ℝ) ∂σ.measure) = -1
    rw [integral_const, smul_zero, mul_zero, add_zero]
  exact ⟨γ, ρ, hadm, hmin, hcost.trans_eq (hconstantCost _), c, hc, p, hp, hval⟩

#print axioms exists_minimizer_with_negative_terminal_adjoint

end LinearGrowthMayerRegression

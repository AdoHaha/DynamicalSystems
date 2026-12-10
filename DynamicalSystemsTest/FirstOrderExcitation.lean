/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.ParameterAdaptation.FirstOrderExcitation

open ParameterAdaptation

private def alternating (k : ℕ) : ℝ := if k % 2 = 0 then 1 else 0

private theorem alternating_excitation : OrderTwoInputExcitation alternating 2 1 := by
  intro k c d
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  by_cases hk : k % 2 = 0
  · have h₁ : (k + 1) % 2 ≠ 0 := by omega
    have h₂ : (k + 1 + 1) % 2 = 0 := by omega
    simp [alternating, hk, h₁, h₂]
  · have h₁ : (k + 1) % 2 = 0 := by omega
    have h₂ : (k + 1 + 1) % 2 ≠ 0 := by omega
    simp [alternating, hk, h₁, h₂]
    linarith

/-- An actual order-two exciting input produces an exciting regressor for the
unit-delay plant, with a window of three samples. -/
theorem firstOrder_alternatingRegressor_excitation :
    let y : ℕ → ℝ := fun k ↦ alternating (k - 1)
    ∃ β > 0, ∀ k (θ : Fin 2 → ℝ), β * ∑ i, θ i ^ 2 ≤
      ∑ j : Fin 3, (∑ i, (![y (k + j.val), alternating (k + j.val)] : Fin 2 → ℝ) i * θ i) ^ 2 := by
  have hplant : ∀ k, alternating (k + 1 - 1) = 0 * alternating (k - 1) + 1 * alternating k := by
    intro k
    simp
  exact firstOrderRegressorExcitation (a := 0) (b := 1) (y := fun k ↦ alternating (k - 1))
    hplant one_ne_zero zero_lt_one alternating_excitation

/-- Cancellation of the entire numerator can leave the output identically
zero under the same exciting input, destroying regressor excitation. -/
theorem canceled_firstOrder_mode_losesExcitation :
    (∀ k, (0 : ℝ) = 2 * 0 + 0 * alternating k) ∧
    OrderTwoInputExcitation alternating 2 1 ∧
    ¬ ∃ (N : ℕ) (β : ℝ), 0 < β ∧ ∀ k (θ : Fin 2 → ℝ), β * ∑ i, θ i ^ 2 ≤
      ∑ j : Fin N, (∑ i, (![0, alternating (k + j.val)] : Fin 2 → ℝ) i * θ i) ^ 2 := by
  refine ⟨by simp, alternating_excitation, ?_⟩
  rintro ⟨N, β, hβ, h⟩
  have hc := h 0 ![1, 0]
  simp [Fin.sum_univ_two] at hc
  exact (not_le_of_gt hβ) hc

#print axioms firstOrder_alternatingRegressor_excitation
#print axioms canceled_firstOrder_mode_losesExcitation
#print axioms firstOrderParameterConvergence

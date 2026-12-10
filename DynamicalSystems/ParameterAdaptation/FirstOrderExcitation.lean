/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.ParameterAdaptation.Convergence
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

/-!
# Input excitation for a first-order polynomial plant

For `y(k+1) = a y(k) + b u(k)`, a nonzero constant numerator `b` makes the
degree-one denominator and numerator coprime. Order-two input excitation then
gives regressor excitation, by applying the plant's difference operator to a
linear combination of its output and input. This supplies the regressor
hypothesis in the parameter convergence result of Landau et al., Theorem 3.5.
-/

@[expose] public section

open Filter
open scoped Topology

namespace ParameterAdaptation

/-- Order-two excitation is a uniform quadratic lower bound on consecutive input pairs. -/
def OrderTwoInputExcitation (u : ℕ → ℝ) (N : ℕ) (α : ℝ) : Prop :=
  ∀ k c d, α * (c ^ 2 + d ^ 2) ≤ ∑ j ∈ Finset.range N,
    (c * u (k + j) + d * u (k + j + 1)) ^ 2

private theorem coefficients_bound (a b p q : ℝ) :
    b ^ 2 * (p ^ 2 + q ^ 2) ≤ (2 + 2 * a ^ 2 + b ^ 2) * ((b * p - a * q) ^ 2 + q ^ 2) := by
  let c := b * p - a * q
  have h : (b * p) ^ 2 ≤ 2 * c ^ 2 + 2 * (a * q) ^ 2 := by
    dsimp [c]
    nlinarith [sq_nonneg (b * p - 2 * a * q)]
  calc
    b ^ 2 * (p ^ 2 + q ^ 2) = (b * p) ^ 2 + b ^ 2 * q ^ 2 := by ring
    _ ≤ 2 * c ^ 2 + 2 * (a * q) ^ 2 + b ^ 2 * q ^ 2 := add_le_add_left h _
    _ ≤ (2 + 2 * a ^ 2 + b ^ 2) * (c ^ 2 + q ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg c), mul_nonneg (sq_nonneg b) (sq_nonneg c)]

/-- The first-order plant regressor has a uniform excitation bound over one
more sample than the input window. The constant is explicit in the plant coefficients. -/
theorem firstOrderRegressorExcitation {u y : ℕ → ℝ} {a b α : ℝ} {N : ℕ}
    (hplant : ∀ k, y (k + 1) = a * y k + b * u k) (hb : b ≠ 0) (hα : 0 < α)
    (hexc : OrderTwoInputExcitation u N α) :
    ∃ β > 0, ∀ k (θ : Fin 2 → ℝ), β * ∑ i, θ i ^ 2 ≤
      ∑ j : Fin (N + 1), (∑ i, (![y (k + j.val), u (k + j.val)] : Fin 2 → ℝ) i * θ i) ^ 2 := by
  let C := 2 + 2 * a ^ 2 + b ^ 2
  let D := 2 + 2 * a ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨α * b ^ 2 / (C * D), div_pos (mul_pos hα (sq_pos_of_ne_zero hb)) (mul_pos hC hD), ?_⟩
  intro k θ
  let p := θ 0
  let q := θ 1
  let r (j : ℕ) := y (k + j) * p + u (k + j) * q
  change (α * b ^ 2 / (C * D)) * ∑ i, θ i ^ 2 ≤ _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (α * b ^ 2 / (C * D)) * (p ^ 2 + q ^ 2) ≤ ∑ j : Fin (N + 1), r j.val ^ 2
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ r j ^ 2)]
  have hid (j : ℕ) : (b * p - a * q) * u (k + j) + q * u (k + j + 1) = r (j + 1) - a * r j := by
    dsimp [r]
    rw [← Nat.add_assoc, hplant]
    ring
  have hshift : (∑ j ∈ Finset.range N, r (j + 1) ^ 2) ≤ ∑ j ∈ Finset.range (N + 1), r j ^ 2 := by
    rw [Finset.sum_range_succ' (fun j ↦ r j ^ 2)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hfront : (∑ j ∈ Finset.range N, r j ^ 2) ≤ ∑ j ∈ Finset.range (N + 1), r j ^ 2 := by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hdiff : (∑ j ∈ Finset.range N, (r (j + 1) - a * r j) ^ 2) ≤
      D * ∑ j ∈ Finset.range (N + 1), r j ^ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, (2 * r (j + 1) ^ 2 + (2 * a ^ 2) * r j ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        nlinarith [sq_nonneg (r (j + 1) + a * r j)]
      _ ≤ D * ∑ j ∈ Finset.range (N + 1), r j ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, D, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hshift (by norm_num))
          (mul_le_mul_of_nonneg_left hfront (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hC hD), mul_comm _ (C * D), mul_assoc α, mul_assoc C]
  calc
    α * (b ^ 2 * (p ^ 2 + q ^ 2)) ≤ α * (C * ((b * p - a * q) ^ 2 + q ^ 2)) :=
      mul_le_mul_of_nonneg_left (coefficients_bound a b p q) hα.le
    _ ≤ C * (∑ j ∈ Finset.range N, (r (j + 1) - a * r j) ^ 2) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by simpa only [hid] using hexc k (b * p - a * q) q) hC.le
    _ ≤ C * (D * ∑ j ∈ Finset.range (N + 1), r j ^ 2) := mul_le_mul_of_nonneg_left hdiff hC.le

/-- For the first-order plant, input excitation supplies the regressor bound
in the existing dynamic parameter convergence theorem. -/
theorem firstOrderParameterConvergence {u y : ℕ → ℝ} {a b α : ℝ} {N : ℕ}
    (hplant : ∀ k, y (k + 1) = a * y k + b * u k) (hb : b ≠ 0) (hα : 0 < α)
    (hexc : OrderTwoInputExcitation u N α) (θ : ℕ → Fin 2 → ℝ)
    (herr : Tendsto (fun k ↦ y k * θ k 0 + u k * θ k 1) atTop (𝓝 0))
    (hstep : Tendsto (fun k ↦ ∑ i, (θ (k + 1) i - θ k i) ^ 2) atTop (𝓝 0))
    (hbounded : ∃ M, ∀ k, y k ^ 2 + u k ^ 2 ≤ M) :
    Tendsto (fun k ↦ ∑ i, θ k i ^ 2) atTop (𝓝 0) := by
  obtain ⟨β, hβ, hPE⟩ := firstOrderRegressorExcitation hplant hb hα hexc
  exact pe_parameter_convergence_dynamic (fun k ↦ ![y k, u k]) θ hβ hPE
    (by simpa [Fin.sum_univ_two] using herr) hstep
    (by simpa [Fin.sum_univ_two] using hbounded)

end ParameterAdaptation

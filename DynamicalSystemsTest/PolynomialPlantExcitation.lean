/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.ParameterAdaptation.PolynomialPlantExcitation
import Mathlib.Tactic

/-!
# A second-order polynomial plant with an exciting input

The plant `y(t) + y(t - 2) = u(t - 1)` has coprime delay polynomials
`1 + X ^ 2` and `X`. A three-periodic impulse train excites three input
lags. The higher-order theorem gives a five-sample regressor window.
-/

open Polynomial ParameterAdaptation

namespace PolynomialPlantExcitationExample

private noncomputable def A : ℝ[X] := 1 + X ^ 2
private noncomputable def B : ℝ[X] := X

private noncomputable def u (t : ℤ) : ℝ := if t % 3 = 0 then 1 else 0
private noncomputable def y (t : ℤ) : ℝ := if t % 3 = 0 then -(1 / 2) else 1 / 2

private theorem hA : A.degree = (2 : ℕ) := by
  unfold A
  rw [degree_add_eq_right_of_degree_lt]
  · simp
  · simp

private theorem hB : B.degree ≤ (1 : ℕ) := by simp [B]

private theorem coprime : IsCoprime A B := by
  refine ⟨1, -X, ?_⟩
  simp only [A, B]
  ring

private theorem plant (t : ℤ) : polynomialDelay A y t = polynomialDelay B u t := by
  have ha : A.natDegree < 3 := by
    rw [natDegree_eq_of_degree_eq_some hA]
    decide
  have hb : B.natDegree < 2 := by simp [B]
  rw [polynomialDelay_eq_sum ha, polynomialDelay_eq_sum hb]
  norm_num [A, B, Fin.sum_univ_three, Fin.sum_univ_two, coeff_add, coeff_X_pow, coeff_one]
  change y t + y (t - 2) = u (t - 1)
  unfold y u
  split_ifs <;> norm_num <;> omega

private theorem input_window : DelayedInputExcitation u 3 3 1 := by
  intro k c
  have hval (a b : ℕ) :
      u ((k + a : ℕ) - (b : ℤ)) = if ((k % 3 : ℕ) + (a : ℤ) - b) % 3 = 0 then 1 else 0 := by
    have hm : ((k + a : ℕ) - (b : ℤ)) % 3 = ((k % 3 : ℕ) + (a : ℤ) - b) % 3 := by omega
    simp only [u, hm]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, one_mul, hval]
  have hk : k % 3 ≤ 2 := by omega
  interval_cases h : k % 3 <;> norm_num <;> ring_nf <;> rfl

/-- Both output lags and the input lag are persistently excited. -/
theorem order_two_regressor_excited :
    ∃ β > (0 : ℝ), ∀ k : ℕ, ∀ θ : Fin (2 + 1) → ℝ, β * ∑ i, θ i ^ 2 ≤
      ∑ j : Fin (3 + 2), (∑ i, polynomialPlantRegressor 2 1 y u (k + j.val : ℕ) i * θ i) ^ 2 :=
  polynomialPlantRegressorExcitation hA hB coprime (fun t _ ↦ plant t)
    (by norm_num) input_window

end PolynomialPlantExcitationExample

#print axioms ParameterAdaptation.plantBezoutCoefficients_injective
#print axioms ParameterAdaptation.polynomialPlantRegressorExcitation
#print axioms ParameterAdaptation.polynomialPlantParameterConvergenceStatic
#print axioms ParameterAdaptation.polynomialPlantParameterConvergence
#print axioms PolynomialPlantExcitationExample.order_two_regressor_excited

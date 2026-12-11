/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.ParameterAdaptation.PolynomialPlantExcitation
import DynamicalSystems.ParameterAdaptation.RLSConvergence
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

open Filter Matrix
open scoped Topology

private abbrev V := Fin (2 + 1) → ℝ

private noncomputable def samples (k : ℕ) : V := polynomialPlantRegressor 2 1 y u k

private noncomputable def output (k : ℕ) := y (k + 1 : ℤ)

private noncomputable def estimate := rlsEstimate 1 samples output 0

private theorem hA₀ : A.coeff 0 = 1 := by simp [A]

private theorem hB₀ : B.coeff 0 = 0 := by simp [B]

private theorem bounded (k : ℕ) (i : Fin (2 + 1)) : |samples k i| ≤ 1 := by
  refine Fin.addCases (m := 2) (n := 1) ?_ ?_ i
  · intro j
    simp only [samples, polynomialPlantRegressor, Fin.addCases_left, y]
    split <;> norm_num
  · intro j
    simp only [samples, polynomialPlantRegressor, Fin.addCases_right, u]
    split <;> norm_num

/-- Starting at zero, identify the two denominator coefficients and the input gain.
Both a priori and posterior prediction errors vanish. -/
theorem recover_coefficients :
    estimate 0 ≠ plantParameters A B 2 1 ∧
    Tendsto estimate atTop (𝓝 (plantParameters A B 2 1)) ∧
    Tendsto (fun k ↦ estimate (k + 1) - estimate k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ aprioriError (output k) (estimate k) (samples k)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ aposterioriError (output k) (estimate (k + 1)) (samples k)) atTop (𝓝 0) := by
  obtain ⟨ht, hs, hp⟩ := polynomial_rls_convergence hA hB hA₀ hB₀ coprime
    (fun t _ ↦ plant t) (by norm_num) input_window PosDef.one 0
  have hy : ∀ k, output k = predictedOutput (plantParameters A B 2 1) (samples k) :=
    plant_next_sample hA hB hA₀ hB₀ (fun t _ ↦ plant t)
  refine ⟨?_, ht, hs, apriori_of_convergence _ ht hy bounded, hp⟩
  intro he
  have h := congrFun he (Fin.natAdd 2 (0 : Fin 1))
  simp only [plantParameters, Fin.addCases_right] at h
  simp [estimate, rlsEstimate, B] at h

/-- With zero input and zero history, distinct gains produce the same observations.
The computed estimate stays at its incorrect initial value at every step. -/
theorem no_excitation (k : ℕ) :
    let ψ := fun j : ℕ ↦ polynomialPlantRegressor 2 1 0 0 j
    let obs := fun _ : ℕ ↦ (0 : ℝ)
    plantParameters A B 2 1 ≠ plantParameters A (2 * B) 2 1 ∧
    (∀ j, obs j = predictedOutput (plantParameters A B 2 1) (ψ j) ∧
      obs j = predictedOutput (plantParameters A (2 * B) 2 1) (ψ j)) ∧
    rlsEstimate 1 ψ obs 0 k = 0 ∧ rlsEstimate 1 ψ obs 0 k ≠ plantParameters A B 2 1 := by
  intro ψ obs
  have hz (j : ℕ) : ψ j = 0 := by
    funext i
    refine Fin.addCases (m := 2) (n := 1) ?_ ?_ i <;>
      intro a <;> simp [ψ, polynomialPlantRegressor]
  have he : rlsEstimate 1 ψ obs 0 k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [rlsEstimate, ih, hz]; simp [rlsStep, paaStep]
  refine ⟨?_, fun j ↦ by simp [hz, predictedOutput, obs], he, ?_⟩
  · intro h
    have hh := congrFun h (Fin.natAdd 2 (0 : Fin 1))
    simp only [plantParameters, Fin.addCases_right] at hh
    norm_num [B] at hh
  · rw [he]
    intro h
    have hh := congrFun h (Fin.natAdd 2 (0 : Fin 1))
    simp only [plantParameters, Fin.addCases_right] at hh
    simp [B] at hh

#print axioms recover_coefficients
#print axioms no_excitation

end PolynomialPlantExcitationExample

#print axioms ParameterAdaptation.plantBezoutCoefficients_injective
#print axioms ParameterAdaptation.polynomialPlantRegressorExcitation
#print axioms ParameterAdaptation.polynomialPlantParameterConvergenceStatic
#print axioms ParameterAdaptation.polynomialPlantParameterConvergence
#print axioms PolynomialPlantExcitationExample.order_two_regressor_excited

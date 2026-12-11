/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.ParameterAdaptation.Convergence
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Input excitation for a coprime polynomial plant

Landau, Lozano, M'Saad and Karimi, *Adaptive Control*, 2nd ed., §3.4.3,
Theorem 3.5 (pp. 116–118). The Bézout coefficient map in (3.327) sends
the output and input error filters `P` and `Q` to `B * P + A * Q`.
Coprimeness makes this map injective at the denominator and numerator orders.
-/

@[expose] public noncomputable section

open Filter Polynomial
open scoped Topology

namespace ParameterAdaptation

/-- The unit delay on bi-infinite real sequences. -/
def unitDelay : Module.End ℝ (ℤ → ℝ) where
  toFun x t := x (t - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Apply a polynomial in the unit delay to a signal. -/
def polynomialDelay (P : ℝ[X]) (x : ℤ → ℝ) : ℤ → ℝ :=
  aeval unitDelay P x

private theorem unitDelay_pow_apply (x : ℤ → ℝ) (i : ℕ) (t : ℤ) :
    (unitDelay ^ i) x t = x (t - i) := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (unitDelay ^ i) x (t - 1) = x (t - (i + 1 : ℕ))
    rw [ih]
    congr 1
    push_cast
    ring

private theorem polynomialDelay_ofFn {n : ℕ} (p : Fin n → ℝ) (x : ℤ → ℝ) (t : ℤ) :
    polynomialDelay (ofFn n p) x t = ∑ i : Fin n, p i * x (t - i.val) := by
  rw [ofFn_eq_sum_monomial]
  simp only [polynomialDelay, map_sum, LinearMap.sum_apply, Finset.sum_apply, aeval_monomial,
    Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply, Pi.smul_apply, unitDelay_pow_apply, smul_eq_mul]

/-- Expand a polynomial delay as a finite sum of its weighted signal lags. -/
theorem polynomialDelay_eq_sum {P : ℝ[X]} {n : ℕ} (hP : P.natDegree < n)
    (x : ℤ → ℝ) (t : ℤ) :
    polynomialDelay P x t = ∑ i : Fin n, P.coeff i * x (t - i.val) := by
  conv_lhs => rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hP]
  exact polynomialDelay_ofFn (toFn n P) x t

private theorem polynomialDelay_add (P Q : ℝ[X]) (x : ℤ → ℝ) :
    polynomialDelay (P + Q) x = polynomialDelay P x + polynomialDelay Q x := by
  simp [polynomialDelay]

private theorem polynomialDelay_mul (P Q : ℝ[X]) (x : ℤ → ℝ) :
    polynomialDelay (P * Q) x = polynomialDelay P (polynomialDelay Q x) := by
  simp [polynomialDelay, Module.End.mul_apply]

private theorem polynomialDelay_add_signal (P : ℝ[X]) (x y : ℤ → ℝ) :
    polynomialDelay P (x + y) = polynomialDelay P x + polynomialDelay P y := by
  simp [polynomialDelay]

/-- The finite delay polynomial multiplying the output in the prediction error. -/
def outputErrorPolynomial (na nb : ℕ) : (Fin (na + nb) → ℝ) →ₗ[ℝ] ℝ[X] :=
  (ofFn na).comp (-LinearMap.pi (fun i ↦ LinearMap.proj (Fin.castAdd nb i)))

/-- The finite delay polynomial multiplying the input in the prediction error. -/
def inputErrorPolynomial (na nb : ℕ) : (Fin (na + nb) → ℝ) →ₗ[ℝ] ℝ[X] :=
  (ofFn nb).comp (LinearMap.pi (fun i ↦ LinearMap.proj (Fin.natAdd na i)))

/-- Coefficients of the input filter obtained after eliminating output from the
regressor error. The first `na` parameters multiply negated output lags. -/
def plantBezoutCoefficients (A B : ℝ[X]) (na nb : ℕ) :
    (Fin (na + nb) → ℝ) →ₗ[ℝ] (Fin (na + nb) → ℝ) :=
  (toFn (na + nb)).comp ((LinearMap.mulLeft ℝ B).comp (outputErrorPolynomial na nb) +
    (LinearMap.mulLeft ℝ A).comp (inputErrorPolynomial na nb))

private theorem degree_mul_lt_sum {P Q : ℝ[X]} {n m : ℕ}
    (hP : P.degree ≤ n) (hQ : Q.degree < m) : (P * Q).degree < (n + m : ℕ) := by
  obtain rfl | hp := eq_or_ne P 0
  · simp
  obtain rfl | hq := eq_or_ne Q 0
  · simp
  rw [degree_eq_natDegree hp] at hP
  rw [degree_eq_natDegree hq] at hQ
  rw [degree_eq_natDegree (mul_ne_zero hp hq), natDegree_mul hp hq, Nat.cast_lt]
  exact Nat.add_lt_add_of_le_of_lt (by exact_mod_cast hP) (by exact_mod_cast hQ)

private theorem errorPolynomial_degree {A B : ℝ[X]} {na nb : ℕ}
    (ha : A.degree ≤ na) (hb : B.degree ≤ nb) (θ : Fin (na + nb) → ℝ) :
    (B * outputErrorPolynomial na nb θ + A * inputErrorPolynomial na nb θ).degree <
      (na + nb : ℕ) := by
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · conv_rhs => rw [Nat.add_comm]
    exact degree_mul_lt_sum hb (ofFn_degree_lt _)
  · exact degree_mul_lt_sum ha (ofFn_degree_lt _)

private theorem degree_lt_of_toFn_eq_zero {P : ℝ[X]} {n : ℕ}
    (hP : P.degree < n) (hz : toFn n P = 0) : P = 0 := by
  by_contra hn
  rw [degree_eq_natDegree hn, Nat.cast_lt] at hP
  exact hn (by rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hP, hz, map_zero])

/-- Coprimeness and the exact denominator order give a nondegenerate
coefficient map, including the case of a zero-length parameter block. -/
theorem plantBezoutCoefficients_injective {A B : ℝ[X]} {na nb : ℕ}
    (ha : A.degree = na) (hb : B.degree ≤ nb) (hcoprime : IsCoprime A B) :
    Function.Injective (plantBezoutCoefficients A B na nb) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro θ hθ
  change toFn (na + nb) (B * outputErrorPolynomial na nb θ +
    A * inputErrorPolynomial na nb θ) = 0 at hθ
  have hL := degree_lt_of_toFn_eq_zero (errorPolynomial_degree ha.le hb θ) hθ
  have hP : outputErrorPolynomial na nb θ = 0 := by
    apply eq_zero_of_dvd_of_degree_lt (hcoprime.dvd_of_dvd_mul_left ?_)
    · rw [ha]
      exact ofFn_degree_lt _
    · have hprod : B * outputErrorPolynomial na nb θ = -(A * inputErrorPolynomial na nb θ) :=
        eq_neg_of_add_eq_zero_left hL
      rw [hprod, ← mul_neg]
      exact dvd_mul_right _ _
  have hA0 : A ≠ 0 := by
    intro h
    simp [h] at ha
  have hQ : inputErrorPolynomial na nb θ = 0 := by
    simp only [hP, mul_zero, zero_add] at hL
    exact (mul_eq_zero.mp hL).resolve_left hA0
  have hleft := injective_ofFn (R := ℝ) na (hP.trans (ofFn_zero na).symm)
  have hright := injective_ofFn (R := ℝ) nb (hQ.trans (ofFn_zero nb).symm)
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · have hj : -θ (j.castAdd nb) = 0 := congrFun hleft j
    exact neg_eq_zero.mp hj
  · exact congrFun hright j

private theorem plantBezoutCoefficients_bound {A B : ℝ[X]} {na nb : ℕ}
    (ha : A.degree = na) (hb : B.degree ≤ nb) (hcoprime : IsCoprime A B) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : Fin (na + nb) → ℝ, ∑ i, θ i ^ 2 ≤
      C * ∑ i, plantBezoutCoefficients A B na nb θ i ^ 2 := by
  let E := EuclideanSpace ℝ (Fin (na + nb))
  let e : E ≃ₗ[ℝ] (Fin (na + nb) → ℝ) := WithLp.linearEquiv 2 ℝ _
  let f : E →ₗ[ℝ] E :=
    e.symm.toLinearMap.comp ((plantBezoutCoefficients A B na nb).comp e.toLinearMap)
  have hf : Function.Injective f :=
    e.symm.injective.comp ((plantBezoutCoefficients_injective ha hb hcoprime).comp e.injective)
  obtain ⟨K, hK, hfK⟩ := f.injective_iff_antilipschitz.mp hf
  refine ⟨(K : ℝ) ^ 2, by positivity, fun θ ↦ ?_⟩
  have hle : ‖e.symm θ‖ ≤ (K : ℝ) * ‖f (e.symm θ)‖ :=
    ZeroHomClass.bound_of_antilipschitz f hfK (e.symm θ)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hmap : f (e.symm θ) = e.symm (plantBezoutCoefficients A B na nb θ) := by
    change e.symm (plantBezoutCoefficients A B na nb (e (e.symm θ))) = _
    rw [e.apply_symm_apply]
  have hvec (v : Fin (na + nb) → ℝ) (i : Fin (na + nb)) : (e.symm v) i = v i := rfl
  rw [hmap, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
  simpa only [hvec] using hsq

/-- Uniform sliding-window excitation of the `n` consecutive input lags,
starting at every nonnegative time. -/
def DelayedInputExcitation (u : ℤ → ℝ) (n N : ℕ) (α : ℝ) : Prop :=
  ∀ k : ℕ, ∀ c : Fin n → ℝ, α * ∑ i, c i ^ 2 ≤
    ∑ j : Fin N, (∑ i, c i * u ((k + j.val : ℕ) - (i.val : ℤ))) ^ 2

/-- Landau's regressor, with negated output lags followed by input lags. -/
def polynomialPlantRegressor (na nb : ℕ) (y u : ℤ → ℝ) (t : ℤ) : Fin (na + nb) → ℝ :=
  Fin.addCases (fun i ↦ -y (t - i.val)) (fun i ↦ u (t - i.val))

private theorem polynomialPlantRegressor_dot {na nb : ℕ} (u y : ℤ → ℝ)
    (θ : Fin (na + nb) → ℝ) (t : ℤ) :
    ∑ i, polynomialPlantRegressor na nb y u t i * θ i =
      polynomialDelay (outputErrorPolynomial na nb θ) y t +
        polynomialDelay (inputErrorPolynomial na nb θ) u t := by
  simp only [Fin.sum_univ_add, polynomialPlantRegressor, Fin.addCases_left, Fin.addCases_right,
    outputErrorPolynomial, inputErrorPolynomial, LinearMap.comp_apply, polynomialDelay_ofFn,
    LinearMap.neg_apply, LinearMap.pi_apply, LinearMap.proj_apply, Pi.neg_apply]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

private theorem polynomialDelay_of_degree_lt {P : ℝ[X]} {n : ℕ} (hP : P.degree < n)
    (x : ℤ → ℝ) (t : ℤ) :
    polynomialDelay P x t = ∑ i : Fin n, P.coeff i * x (t - i.val) := by
  obtain rfl | hn := eq_or_ne P 0
  · simp [polynomialDelay]
  rw [degree_eq_natDegree hn, Nat.cast_lt] at hP
  exact polynomialDelay_eq_sum hP x t

private theorem polynomialPlant_filtered_error {A B : ℝ[X]} {na nb : ℕ}
    (ha : A.degree ≤ na) (hb : B.degree ≤ nb) {u y : ℤ → ℝ}
    (hplant : ∀ t : ℤ, 0 ≤ t → polynomialDelay A y t = polynomialDelay B u t)
    (θ : Fin (na + nb) → ℝ) (t : ℤ) (ht : (na : ℤ) ≤ t) :
    polynomialDelay A (fun s ↦ ∑ i, polynomialPlantRegressor na nb y u s i * θ i) t =
      ∑ i : Fin (na + nb), plantBezoutCoefficients A B na nb θ i * u (t - i.val) := by
  let P := outputErrorPolynomial na nb θ
  let Q := inputErrorPolynomial na nb θ
  have hr : (fun s ↦ ∑ i, polynomialPlantRegressor na nb y u s i * θ i) =
      polynomialDelay P y + polynomialDelay Q u :=
    funext (polynomialPlantRegressor_dot u y θ)
  have hP : polynomialDelay P (polynomialDelay A y) t =
      polynomialDelay P (polynomialDelay B u) t := by
    unfold P outputErrorPolynomial
    simp only [LinearMap.comp_apply, polynomialDelay_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i.val : ℤ) ≤ na := by exact_mod_cast i.isLt.le
    rw [hplant _ (by omega)]
  rw [hr, polynomialDelay_add_signal]
  change polynomialDelay A (polynomialDelay P y) t +
      polynomialDelay A (polynomialDelay Q u) t = _
  rw [← polynomialDelay_mul A P, mul_comm A P, polynomialDelay_mul P A, hP,
    ← polynomialDelay_mul P B, mul_comm P B, ← polynomialDelay_mul A Q,
    ← Pi.add_apply, ← polynomialDelay_add]
  exact polynomialDelay_of_degree_lt (errorPolynomial_degree ha hb θ) u t

private theorem shifted_sq_window_le (r : ℤ → ℝ) (k N d : ℕ) (i : Fin (d + 1)) :
    ∑ j : Fin N, r ((k + d + j.val : ℕ) - (i.val : ℤ)) ^ 2 ≤
      ∑ j : Fin (N + d), r (k + j.val : ℕ) ^ 2 := by
  let e : Fin N ↪ Fin (N + d) :=
    ⟨fun j ↦ ⟨j.val + (d - i.val), by have := j.isLt; omega⟩,
      fun a b h ↦ Fin.ext (by have he := congrArg Fin.val h; dsimp at he; omega)⟩
  calc
    _ = ∑ j : Fin N, r (k + (e j).val : ℕ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      congr 2
      have hi := i.isLt
      change ((k + d + j.val : ℕ) : ℤ) - (i.val : ℤ) =
        ((k + (j.val + (d - i.val)) : ℕ) : ℤ)
      omega
    _ = ∑ j ∈ Finset.univ.map e, r (k + j.val : ℕ) ^ 2 := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ sq_nonneg _)

private theorem filtered_sq_window_le {A : ℝ[X]} {d : ℕ} (ha : A.natDegree ≤ d)
    (r : ℤ → ℝ) (k N : ℕ) :
    (∑ j : Fin N, polynomialDelay A r (k + d + j.val : ℕ) ^ 2) ≤
      (1 + (∑ i : Fin (d + 1), A.coeff i ^ 2) * (d + 1 : ℕ)) *
        ∑ j : Fin (N + d), r (k + j.val : ℕ) ^ 2 := by
  let c : ℝ := ∑ i : Fin (d + 1), A.coeff i ^ 2
  let E : ℝ := ∑ j : Fin (N + d), r (k + j.val : ℕ) ^ 2
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    _ ≤ ∑ j : Fin N, c * ∑ i : Fin (d + 1),
        r ((k + d + j.val : ℕ) - (i.val : ℤ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [polynomialDelay_eq_sum (Nat.lt_succ_of_le ha)]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = c * ∑ i : Fin (d + 1), ∑ j : Fin N, r ((k + d + j.val : ℕ) - (i.val : ℤ)) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ c * ∑ _ : Fin (d + 1), E := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hc
      exact shifted_sq_window_le r k N d i
    _ = (c * (d + 1 : ℕ)) * E := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hE

/-- Input excitation of order `na + nb` yields persistent excitation of the
coprime plant regressor. Filtering uses at most `na` extra samples per window. -/
theorem polynomialPlantRegressorExcitation {A B : ℝ[X]} {na nb N : ℕ} {u y : ℤ → ℝ} {α : ℝ}
    (ha : A.degree = na) (hb : B.degree ≤ nb) (hcoprime : IsCoprime A B)
    (hplant : ∀ t : ℤ, 0 ≤ t → polynomialDelay A y t = polynomialDelay B u t)
    (hα : 0 < α) (hexc : DelayedInputExcitation u (na + nb) N α) :
    ∃ β > 0, ∀ k : ℕ, ∀ θ : Fin (na + nb) → ℝ,
      β * ∑ i, θ i ^ 2 ≤ ∑ j : Fin (N + na),
        (∑ i, polynomialPlantRegressor na nb y u (k + j.val : ℕ) i * θ i) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := plantBezoutCoefficients_bound ha hb hcoprime
  let D : ℝ := 1 + (∑ i : Fin (na + 1), A.coeff i ^ 2) * (na + 1 : ℕ)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨α / (C * D), div_pos hα (mul_pos hC hD), fun k θ ↦ ?_⟩
  let r (t : ℤ) := ∑ i, polynomialPlantRegressor na nb y u t i * θ i
  let c := plantBezoutCoefficients A B na nb θ
  have hdeg : A.natDegree = na := natDegree_eq_of_degree_eq_some ha
  have hpe : α * ∑ i, c i ^ 2 ≤ ∑ j : Fin N, polynomialDelay A r (k + na + j.val : ℕ) ^ 2 := by
    calc
      _ ≤ ∑ j : Fin N, (∑ i, c i * u ((k + na + j.val : ℕ) - (i.val : ℤ))) ^ 2 :=
        hexc (k + na) c
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [polynomialPlant_filtered_error ha.le hb hplant θ _ (by omega)]
  have henergy := filtered_sq_window_le hdeg.le r k N
  change (α / (C * D)) * ∑ i, θ i ^ 2 ≤ ∑ j : Fin (N + na), r (k + j.val : ℕ) ^ 2
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hC hD), mul_comm _ (C * D), mul_assoc C]
  calc
    α * ∑ i, θ i ^ 2 ≤ α * (C * ∑ i, c i ^ 2) :=
      mul_le_mul_of_nonneg_left (hc θ) hα.le
    _ = C * (α * ∑ i, c i ^ 2) := mul_left_comm α C _
    _ ≤ C * (∑ j : Fin N, polynomialDelay A r (k + na + j.val : ℕ) ^ 2) :=
      mul_le_mul_of_nonneg_left hpe hC.le
    _ ≤ C * (D * ∑ j : Fin (N + na), r (k + j.val : ℕ) ^ 2) :=
      mul_le_mul_of_nonneg_left henergy hC.le

/-- A fixed parameter error of a coprime polynomial plant vanishes when its prediction
error tends to zero under excitation of the required input order. -/
theorem polynomialPlantParameterConvergenceStatic {A B : ℝ[X]} {na nb N : ℕ}
    {u y : ℤ → ℝ} {α : ℝ}
    (ha : A.degree = na) (hb : B.degree ≤ nb) (hcoprime : IsCoprime A B)
    (hplant : ∀ t : ℤ, 0 ≤ t → polynomialDelay A y t = polynomialDelay B u t)
    (hα : 0 < α) (hexc : DelayedInputExcitation u (na + nb) N α)
    (θ : Fin (na + nb) → ℝ)
    (herr : Tendsto (fun k : ℕ ↦ ∑ i, polynomialPlantRegressor na nb y u k i * θ i)
      atTop (𝓝 0)) :
    θ = 0 := by
  obtain ⟨_, hβ, hpe⟩ := polynomialPlantRegressorExcitation ha hb hcoprime hplant hα hexc
  exact pe_parameter_convergence_static (fun k ↦ polynomialPlantRegressor na nb y u k)
    θ hβ hpe herr

/-- Input excitation supplies the regressor hypothesis in dynamic parameter convergence
for coprime polynomial plants of arbitrary order. -/
theorem polynomialPlantParameterConvergence {A B : ℝ[X]} {na nb N : ℕ} {u y : ℤ → ℝ} {α : ℝ}
    (ha : A.degree = na) (hb : B.degree ≤ nb) (hcoprime : IsCoprime A B)
    (hplant : ∀ t : ℤ, 0 ≤ t → polynomialDelay A y t = polynomialDelay B u t)
    (hα : 0 < α) (hexc : DelayedInputExcitation u (na + nb) N α)
    (θ : ℕ → Fin (na + nb) → ℝ)
    (herr : Tendsto (fun k : ℕ ↦ ∑ i, polynomialPlantRegressor na nb y u k i * θ k i)
      atTop (𝓝 0))
    (hstep : Tendsto (fun k ↦ ∑ i, (θ (k + 1) i - θ k i) ^ 2) atTop (𝓝 0))
    (hbounded : ∃ M, ∀ k : ℕ, ∑ i, (polynomialPlantRegressor na nb y u k i) ^ 2 ≤ M) :
    Tendsto (fun k ↦ ∑ i, θ k i ^ 2) atTop (𝓝 0) := by
  obtain ⟨_, hβ, hpe⟩ := polynomialPlantRegressorExcitation ha hb hcoprime hplant hα hexc
  exact pe_parameter_convergence_dynamic (fun k ↦ polynomialPlantRegressor na nb y u k)
    θ hβ hpe herr hstep hbounded

end ParameterAdaptation

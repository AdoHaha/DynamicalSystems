/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Finite product expectations for independent Bernoulli switching -/

@[expose] public section

open scoped BigOperators

namespace DynamicalSystems

/-- State after applying a finite sequence of two-mode transitions in time order. -/
def switchedState {X : Type*} (step : Bool → X → X) :
    {k : ℕ} → (Fin k → Bool) → X → X
  | 0, _, x => x
  | _k + 1, mode, x => switchedState step (Fin.tail mode) (step (mode 0) x)

/-- Expected terminal value under the finite product of independent Bernoulli mode laws.
The product weight includes every mixed path and both constant-mode paths. -/
noncomputable def bernoulliExpectedValue {X : Type*} (p : ℝ) (step : Bool → X → X)
    (value : X → ℝ) (k : ℕ) (x : X) : ℝ :=
  ∑ mode : Fin k → Bool, (∏ i, if mode i then p else 1 - p) * value (switchedState step mode x)

@[simp] theorem bernoulliExpectedValue_zero {X : Type*} (p : ℝ) (step : Bool → X → X)
    (value : X → ℝ) (x : X) :
    bernoulliExpectedValue p step value 0 x = value x := by
  simp [bernoulliExpectedValue, switchedState]

/-- Condition the product expectation on the first independent mode. -/
theorem bernoulliExpectedValue_succ {X : Type*} (p : ℝ) (step : Bool → X → X)
    (value : X → ℝ) (k : ℕ) (x : X) :
    bernoulliExpectedValue p step value (k + 1) x =
      p * bernoulliExpectedValue p step value k (step true x) +
        (1 - p) * bernoulliExpectedValue p step value k (step false x) := by
  classical
  unfold bernoulliExpectedValue
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, switchedState, mul_assoc]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, Finset.mul_sum]
  have tail (b : Bool) (m : Fin k → Bool) :
      Fin.tail ((Fin.consEquiv (fun _ : Fin (k + 1) => Bool)) (b, m)) = m :=
    Fin.tail_cons _ _
  simp only [tail]

/-- A one-step contraction of the expected value gives a geometric bound on the
full product expectation. Individual modes may expand the value. -/
theorem bernoulliExpectedValue_le_pow_mul {X : Type*} {p c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c)
    (step : Bool → X → X) (value : X → ℝ)
    (hstep : ∀ x, p * value (step true x) + (1 - p) * value (step false x) ≤ c * value x)
    (k : ℕ) (x : X) :
    bernoulliExpectedValue p step value k x ≤ c ^ k * value x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [bernoulliExpectedValue_succ]
    calc
      _ ≤ p * (c ^ k * value (step true x)) + (1 - p) * (c ^ k * value (step false x)) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih _) hp0)
          (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp1))
      _ = c ^ k * (p * value (step true x) + (1 - p) * value (step false x)) := by ring
      _ ≤ c ^ k * (c * value x) := mul_le_mul_of_nonneg_left (hstep x) (pow_nonneg hc _)
      _ = _ := by rw [pow_succ, mul_assoc]

theorem bernoulliExpectedValue_const_one {X : Type*} (p : ℝ) (step : Bool → X → X)
    (k : ℕ) (x : X) : bernoulliExpectedValue p step (fun _ ↦ 1) k x = 1 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [bernoulliExpectedValue_succ, ih, ih]; ring

/-- Nonnegative terminal values have nonnegative expectation for a Bernoulli parameter. -/
theorem bernoulliExpectedValue_nonneg {X : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (step : Bool → X → X) (value : X → ℝ) (hv : ∀ x, 0 ≤ value x) (k : ℕ) (x : X) :
    0 ≤ bernoulliExpectedValue p step value k x := by
  refine Finset.sum_nonneg fun mode _ ↦ mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (hv _)
  split
  · exact hp0
  · exact sub_nonneg.mpr hp1

end DynamicalSystems

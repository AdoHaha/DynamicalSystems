/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Control.MPC.Estimation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Moving-horizon estimation with a quadratic arrival penalty

A candidate initial state determines a nominal trajectory. Each window fits
N+1 measurements and penalizes deviation from the propagated previous fit.
The real trajectory can have both process and measurement disturbances.
Unlike formulations optimizing over disturbance sequences, this output-error
estimator puts their aggregate effect into a window mismatch bound.
See Rawlings, Mayne and Diehl, Model Predictive Control, second edition, §4.3.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology NNReal

namespace MovingHorizon

variable {E Y : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Y]

/-- Dynamics, observation, admissible starting states and window parameters.
A zero lag still includes the current observation. -/
structure Model (E Y : Type*) where
  step : E → E
  observe : E → Y
  domain : Set E
  lag : ℕ
  weight : ℝ
  nonneg : 0 ≤ weight

variable (M : Model E Y) (y : ℕ → Y)

/-- The predicted measurement at offset i from a proposed initial state. -/
def predicted (i : ℕ) (u : E) := M.observe (M.step^[i] u)

/-- Sum of squared output residuals from time k through k + lag, inclusive. -/
def mismatch (k : ℕ) (u : E) :=
  ∑ i ∈ Finset.range (M.lag + 1), ‖predicted M i u - y (k + i)‖ ^ 2

/-- The quadratic arrival cost anchors the left end of the window to p. -/
def arrival (p u : E) := M.weight * ‖u - p‖ ^ 2

/-- Objective minimized when the observation at time k + lag arrives. -/
def objective (k : ℕ) (p u : E) := arrival M p u + mismatch M y k u

/-- A feasible globally optimal fit. No uniqueness is required. -/
def Fits (k : ℕ) (p u : E) : Prop :=
  u ∈ M.domain ∧ IsMinOn (objective M y k p) M.domain u

/-- Each shift propagates the previous fitted initial state forward by one sample. -/
def Runs (p : E) (u : ℕ → E) : Prop :=
  Fits M y 0 p (u 0) ∧ ∀ k, Fits M y (k + 1) (M.step (u k)) (u (k + 1))

/-- Uniform observability of the nominal trajectory on the admissible set. -/
def Observable (b : ℝ) : Prop :=
  ∀ u ∈ M.domain, ∀ v ∈ M.domain, b * ‖u - v‖ ^ 2 ≤
    ∑ i ∈ Finset.range (M.lag + 1), ‖predicted M i u - predicted M i v‖ ^ 2

/-- Nonempty compact constraints and continuity give an optimizer at every shift. -/
theorem exists_fit (hc : IsCompact M.domain) (hne : M.domain.Nonempty)
    (hf : Continuous M.step) (hh : Continuous M.observe) (k : ℕ) (p : E) :
    ∃ u, Fits M y k p u := by
  apply hc.exists_isMinOn hne
  apply Continuous.continuousOn
  apply Continuous.add
  · exact continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  · apply continuous_finsetSum
    intro i _
    exact ((hh.comp (hf.iterate i)).sub continuous_const).norm.pow 2

/-- An infinite sequence of overlapping fits exists for any measurement sequence. -/
theorem exists_run (hc : IsCompact M.domain) (hne : M.domain.Nonempty)
    (hf : Continuous M.step) (hh : Continuous M.observe) (p : E) :
    ∃ u, Runs M y p u := by
  choose fit hfit using exists_fit M y hc hne hf hh
  let u : ℕ → E := Nat.rec (fit 0 p) (fun k a ↦ fit (k + 1) (M.step a))
  exact ⟨u, hfit 0 p, fun k ↦ hfit (k + 1) (M.step (u k))⟩

private theorem sq_triangle {Z : Type*} [NormedAddCommGroup Z] (a b c : Z) :
    ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖c - b‖ ^ 2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub a b c
  rw [norm_sub_rev b c] at h
  nlinarith [sq_nonneg (‖a - b‖ - ‖c - b‖), norm_nonneg (a - c)]

variable {M y} {b : ℝ}

/-- The true state is a feasible competitor. Comparing costs and using
observability bounds the squared error of every minimizer. -/
theorem Fits.bound {k : ℕ} {p u x : E} (hu : Fits M y k p u)
    (ho : Observable M b) (hx : x ∈ M.domain) :
    b * ‖u - x‖ ^ 2 ≤ 2 * M.weight * ‖x - p‖ ^ 2 + 4 * mismatch M y k x := by
  have hc : objective M y k p u ≤ objective M y k p x := hu.2 hx
  have h : b * ‖u - x‖ ^ 2 ≤ 2 * mismatch M y k u + 2 * mismatch M y k x := by
    refine (ho u hu.1 x hx).trans ?_
    unfold mismatch
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ sq_triangle _ _ _
  unfold objective arrival at hc
  linarith [mul_nonneg M.nonneg (sq_nonneg ‖u - p‖)]

omit [NormedAddCommGroup Y] in
/-- Bound on the error at the newest sample. The final term accounts for
process disturbance accumulated over the nominal prediction horizon. -/
theorem current_bound (M : Model E Y) {L : ℝ≥0} (hl : LipschitzWith L M.step)
    (u x : ℕ → E) (k : ℕ) :
    ‖M.step^[M.lag] (u k) - x (k + M.lag)‖ ≤
      (L : ℝ) ^ M.lag * ‖u k - x k‖ + ‖M.step^[M.lag] (x k) - x (k + M.lag)‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (M.step^[M.lag] (x k)) _).trans
    (add_le_add_left ?_ _)
  simpa only [NNReal.coe_pow] using (hl.iterate M.lag).norm_sub_le (u k) (x k)

/-- Every optimizer sequence has a geometric transient and a disturbance floor.
W bounds squared one-step process defects, D bounds the summed squared output
mismatch of the true window start. The weight must yield a contraction. -/
theorem Runs.stability {u x : ℕ → E} {p : E} (hu : Runs M y p u)
    (hb : 0 < b) (ho : Observable M b) (hx : ∀ k, x k ∈ M.domain)
    {L : ℝ≥0} (hl : LipschitzWith L M.step) {W D : ℝ}
    (hw : ∀ k, ‖x (k + 1) - M.step (x k)‖ ^ 2 ≤ W)
    (hd : ∀ k, mismatch M y k (x k) ≤ D)
    (hr : 4 * M.weight * (L : ℝ) ^ 2 / b < 1) (k : ℕ) :
    let r := 4 * M.weight * (L : ℝ) ^ 2 / b
    let d := (4 * M.weight * W + 4 * D) / b
    ‖u k - x k‖ ^ 2 ≤ r ^ k * ‖u 0 - x 0‖ ^ 2 + d / (1 - r) := by
  intro r d
  have ha := M.nonneg
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hw0 := (sq_nonneg _).trans (hw 0)
  have hd0 : 0 ≤ D := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hd 0)
  have hden : 0 < 1 - r := sub_pos.mpr hr
  have hd' : 0 ≤ d := by unfold d; positivity
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_add_of_nonneg_right (div_nonneg hd' hden.le)
  | succ k ih =>
    have h := (hu.2 k).bound ho (hx (k + 1))
    have ht := sq_triangle (x (k + 1)) (M.step (x k)) (M.step (u k))
    have hf := pow_le_pow_left₀ (norm_nonneg _) (hl.norm_sub_le (u k) (x k)) 2
    rw [mul_pow] at hf
    have hp : ‖x (k + 1) - M.step (u k)‖ ^ 2 ≤
        2 * W + 2 * ((L : ℝ) ^ 2 * ‖u k - x k‖ ^ 2) := by linarith [hw k]
    have hs : ‖u (k + 1) - x (k + 1)‖ ^ 2 ≤ r * ‖u k - x k‖ ^ 2 + d := by
      unfold r d
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hb]
      linarith [mul_le_mul_of_nonneg_left hp ha, hd (k + 1)]
    refine hs.trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih hr0) d).trans_eq ?_)
    rw [pow_succ]
    field_simp
    ring

/-- Exact trajectories and observations imply asymptotic recovery. -/
theorem Runs.exact_convergence {u x : ℕ → E} {p : E} (hu : Runs M y p u)
    (hb : 0 < b) (ho : Observable M b) (hx : ∀ k, x k ∈ M.domain)
    {L : ℝ≥0} (hl : LipschitzWith L M.step)
    (hf : ∀ k, x (k + 1) = M.step (x k)) (hy : ∀ k, y k = M.observe (x k))
    (hr : 4 * M.weight * (L : ℝ) ^ 2 / b < 1) :
    Tendsto (fun k ↦ ‖u k - x k‖ ^ 2) atTop (𝓝 0) := by
  have hw (k) : ‖x (k + 1) - M.step (x k)‖ ^ 2 ≤ 0 := by simp [hf k]
  have hi (k i : ℕ) : M.step^[i] (x k) = x (k + i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, ← hf]; rfl
  have hd (k) : mismatch M y k (x k) ≤ 0 := by simp [mismatch, predicted, hi, hy]
  have h := hu.stability hb ho hx hl hw hd hr
  have ha := M.nonneg
  apply squeeze_zero (fun k ↦ sq_nonneg _)
    (g := fun k ↦ (4 * M.weight * (L : ℝ) ^ 2 / b) ^ k * ‖u 0 - x 0‖ ^ 2)
  · intro k
    simpa using h k
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).mul_const
      (‖u 0 - x 0‖ ^ 2)

end MovingHorizon

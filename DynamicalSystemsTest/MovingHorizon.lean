/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Control.MPC.MovingHorizon

/-! # Two-sample estimation after a corrupted first observation -/

open MovingHorizon Set

noncomputable section
namespace ShiftedMeasurements

def model : Model ℝ ℝ := ⟨id, id, univ, 1, 1/4, by norm_num⟩
def y (k : ℕ) : ℝ := if k = 0 then 0 else 1
def u (k : ℕ) : ℝ := 1 - 5/9 * (1/9) ^ k

private theorem cost {y : ℕ → ℝ} (k : ℕ) (p z : ℝ) :
    objective model y k p z = (z - p) ^ 2 / 4 + (z - y k) ^ 2 + (z - y (k + 1)) ^ 2 := by
  norm_num [objective, arrival, mismatch, model, predicted, Finset.sum_range_succ,
    Real.norm_eq_abs, sq_abs]
  ring

private theorem fit {y : ℕ → ℝ} (k : ℕ) (p z : ℝ)
    (hz : z = (p + 4 * (y k + y (k + 1))) / 9) : Fits model y k p z := by
  refine ⟨mem_univ _, ?_⟩
  intro v _
  change objective model y k p z ≤ objective model y k p v
  rw [cost, cost, hz]
  linarith [sq_nonneg (9 * v - (p + 4 * (y k + y (k + 1))))]

theorem run : Runs model y 0 u := by
  constructor
  · apply fit
    norm_num [y, u]
  · intro k
    apply fit
    norm_num [y, u, model, pow_succ]
    ring

private theorem observable : Observable model 2 := by
  intro a _ b _
  simp [model, predicted, two_mul]

/-- With true state one, the first two overlapping fits use observations
(0,1) and (1,1). The second prior is the first fit. -/
theorem stability (k : ℕ) :
    u 0 = 4/9 ∧ u 1 = 76/81 ∧
      ‖u k - 1‖ ^ 2 ≤ (1/2 : ℝ) ^ k * ‖u 0 - 1‖ ^ 2 + 4 := by
  have hd (j) : mismatch model y j 1 ≤ 1 := by
    cases j <;> norm_num [model, mismatch, y, predicted, Finset.sum_range_succ]
  refine ⟨by norm_num [u], by norm_num [u], ?_⟩
  have h := run.stability (x := fun _ ↦ 1) (by norm_num) observable
    (fun _ ↦ mem_univ _) (L := 1) (by intro a b; simp [model]) (W := 0)
    (fun _ ↦ by norm_num [model]) hd (by norm_num [model]) k
  norm_num [model] at h
  convert h using 1 <;> norm_num

/-- Without measurement sensitivity, positive observability fails. -/
example : ¬ Observable {model with observe := fun _ ↦ (0 : ℝ)} 2 := by
  intro h
  have ht := h 1 (mem_univ _) 0 (mem_univ _)
  norm_num [model, predicted, Finset.sum_range_succ] at ht

/-- The shifted sequence sees exact observations forever. -/
example : Filter.Tendsto (fun k ↦ ‖u (k + 1) - 1‖ ^ 2) Filter.atTop (nhds 0) := by
  have fit_one (i : ℕ) {j : ℕ} : Fits model (fun _ ↦ 1) j (u i) (u (i + 1)) := by
    apply fit
    rw [u, u, pow_succ]
    ring
  have hs : Runs model (fun _ ↦ 1) (u 0) (fun k ↦ u (k + 1)) := by
    constructor
    · apply fit_one 0
    · intro k
      exact fit_one (k + 1)
  exact hs.exact_convergence (x := fun _ ↦ 1) (by norm_num) observable
    (fun _ ↦ mem_univ _) (L := 1) (by intro a b; simp [model]) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (by norm_num [model])

end ShiftedMeasurements

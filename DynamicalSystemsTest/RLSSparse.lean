/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.ParameterAdaptation.RLSConvergence

/-! # Exact recovery from an increasingly sparse sequence of measurements -/

open Filter Matrix ParameterAdaptation
open scoped Topology

namespace SparseMeasurements

open Classical in
noncomputable def pulse (k : ℕ) (_ : Fin 1) : ℝ := if ∃ m : ℕ, m ^ 2 = k then 1 else 0

/-- Arbitrarily long windows contain no information at all. -/
theorem silent_window (N : ℕ) : ∃ k, ∀ i < N, pulse (k + i) = 0 := by
  refine ⟨N ^ 2 + 1, fun i hi ↦ ?_⟩
  have hn : ¬ ∃ m : ℕ, m ^ 2 = N ^ 2 + 1 + i := by
    rintro ⟨m, hm⟩
    rcases le_or_gt m N with h | h
    · nlinarith
    · nlinarith [show N + 1 ≤ m from h]
  funext j
  simp [pulse, hn]

private theorem accumulated (v : Fin 1 → ℝ) (m : ℕ) :
    (m : ℝ) * (v 0) ^ 2 ≤ ∑ j ∈ Finset.range (m ^ 2), (pulse j ⬝ᵥ v) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine le_trans (b := ∑ j ∈ Finset.range (m ^ 2 + 1), (pulse j ⬝ᵥ v) ^ 2) ?_
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by nlinarith [Nat.zero_le m]))
        (fun _ _ _ ↦ sq_nonneg _))
    have h : pulse (m ^ 2) ⬝ᵥ v = v 0 := by
      simp [pulse, dotProduct]
    rw [Finset.sum_range_succ, h, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left ih _

/-- Unit pulses at the squares suffice to identify a nonzero coefficient. -/
theorem recover :
    Tendsto (rlsEstimate 1 pulse (fun k ↦ 2 * pulse k 0) 0) atTop (𝓝 (fun _ ↦ 2)) := by
  apply rlsEstimate_of_unbounded_information _ PosDef.one
  · intro k
    simp [predictedOutput, dotProduct]
  · intro B _
    obtain ⟨m, hm⟩ := exists_nat_gt B
    refine ⟨m ^ 2, fun v ↦ ?_⟩
    rw [Fin.sum_univ_one]
    exact (mul_le_mul_of_nonneg_right hm.le (sq_nonneg _)).trans (accumulated v m)

end SparseMeasurements

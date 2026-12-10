/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.DiscreteRiccatiDetectability

open Filter Matrix
open scoped Topology

/-- With (A=2), feedback (K=-2) is a feasible stabilizer. The theorem
constructs the DARE limit and proves stability of the resulting optimal gain. -/
theorem unstable_scalar_has_stabilizing_dare :
    let N := Matrix (Fin 1) (Fin 1) ℝ
    ∃ P : N, P.PosDef ∧ dare 2 (1 : N) 1 1 P ∧
      Tendsto (DiscreteLQR.iterate 2 (1 : N) 1 1) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ ↦ ((2 : N) + 1 * DiscreteLQR.gain 2 (1 : N) 1 P) ^ k) atTop (𝓝 0) := by
  let N := Matrix (Fin 1) (Fin 1) ℝ
  apply DiscreteLQR.exists_stabilizing_dare_of_posDef
    (A := (2 : N)) (B := (1 : N)) PosDef.one PosDef.one (-2 : N)
  have heq : (2 : N) + 1 * (-2) = 0 := by rw [one_mul, add_neg_cancel]
  rw [heq]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  exact (zero_pow (by omega : k ≠ 0)).symm

/-- A zero state penalty is detectable for the zero plant. This exercises the
semidefinite existence theorem and forces the Riccati solution to be singular. -/
theorem zero_state_penalty_has_singular_stabilizing_dare :
    let N := Matrix (Fin 1) (Fin 1) ℝ
    ∃ P : N, P = 0 ∧ dare 0 (1 : N) 0 1 P ∧
      Tendsto (DiscreteLQR.iterate 0 (1 : N) 0 1) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ ↦ ((0 : N) + 1 * DiscreteLQR.gain 0 (1 : N) 1 P) ^ k) atTop (𝓝 0) := by
  let N := Matrix (Fin 1) (Fin 1) ℝ
  have hdet : DiscreteLQR.IsStateCostDetectable (0 : N) 0 := by
    intro z v hz he _
    have hz' : z ≠ 0 := by
      intro hzero
      norm_num [hzero] at hz
    have hv : z • v = 0 := by simpa [DiscreteLQR.complexify] using he.symm
    exact (smul_eq_zero.mp hv).resolve_left hz'
  have hschur : spectralRadius ℂ (DiscreteLQR.complexify ((0 : N) + 1 * 0)) < 1 := by
    have hzero : DiscreteLQR.complexify (0 : N) = 0 :=
      Matrix.map_zero (algebraMap ℝ ℂ) (map_zero _)
    rw [mul_zero, add_zero, hzero, spectrum.spectralRadius_zero]
    exact zero_lt_one
  obtain ⟨P, _, hD, hlim, _, hstable⟩ :=
    DiscreteLQR.exists_stabilizing_dare_of_detectable_schur_feedback
      (0 : N) 0 1 1 PosSemidef.zero PosDef.one hdet 0 hschur
  exact ⟨P, by simpa [dare] using hD, hD, hlim, hstable⟩

#print axioms unstable_scalar_has_stabilizing_dare
#print axioms zero_state_penalty_has_singular_stabilizing_dare

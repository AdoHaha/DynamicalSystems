/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Control.MPC.Stochastic
import Mathlib.Tactic.NormNum

/-! The two mixed paths of a two-step experiment contribute to its expectation. -/

open DynamicalSystems

example : bernoulliExpectedValue (1 / 2) (fun b (x : ℝ) ↦ if b then 3 * x else x + 1)
    (fun x ↦ x ^ 2) 2 1 = 71 / 2 := by
  change bernoulliExpectedValue (1 / 2) _ _ ((0 + 1) + 1) _ = _
  simp only [bernoulliExpectedValue_succ, bernoulliExpectedValue_zero]
  norm_num

#print axioms mpc_expectedQuadForm_geometric_bound
#print axioms mpc_expectedQuadForm_tendsto_zero
#print axioms exists_expectedLyapunov_contraction
#print axioms mpc_expectedQuadForm_tendsto_zero_of_strictLMI

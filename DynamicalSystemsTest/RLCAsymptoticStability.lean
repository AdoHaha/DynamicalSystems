/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Stability.RLCAsymptoticStability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter Set Topology

namespace DynamicalSystemsTest

private theorem linearCircuitField :
    IsLinearlyBddVectorField (fun x : ℝ × ℝ ↦ (x.2, -id x.2 - id x.1)) :=
  RLCCircuit.isLinearlyBddVectorField (f := id) (g := id)
    differentiable_id (C₁ := 1) (by simp) differentiable_id (C₂ := 1) (by simp)

/-- The normalized linear circuit has compact energy sublevels and converges to rest. -/
theorem linearCircuit_tendsto_zero (x : ℝ × ℝ) :
    Tendsto (RLCCircuit.circuitFlow (f := id) (g := id) linearCircuitField · x) atTop (𝓝 0) := by
  apply RLCCircuit.tendsto_circuitFlow_of_compact_energy_sublevel linearCircuitField
    continuous_id rfl (fun v ↦ mul_self_nonneg v) (fun v h ↦ mul_self_eq_zero.mp h)
    (fun q ↦ mul_self_nonneg q) (fun _ h ↦ h)
  have he (z : ℝ × ℝ) : RLCCircuit.energy id z = (z.1 ^ 2 + z.2 ^ 2) / 2 := by
    unfold RLCCircuit.energy
    simp [integral_id]
    ring
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le (RLCCircuit.differentiable_energy continuous_id).continuous continuous_const
  · refine (isBounded_iff_forall_norm_le).2 ⟨Real.sqrt (2 * RLCCircuit.energy id x), ?_⟩
    intro z hz
    change RLCCircuit.energy id z ≤ RLCCircuit.energy id x at hz
    have hc : 0 ≤ 2 * RLCCircuit.energy id x := by rw [he]; positivity
    have hs := Real.sq_sqrt hc
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    constructor
    · nlinarith [he z, abs_nonneg z.1, sq_abs z.1, sq_nonneg z.2,
        Real.sqrt_nonneg (2 * RLCCircuit.energy id x)]
    · nlinarith [he z, abs_nonneg z.2, sq_abs z.2, sq_nonneg z.1,
        Real.sqrt_nonneg (2 * RLCCircuit.energy id x)]

end DynamicalSystemsTest

#print axioms DynamicalSystemsTest.linearCircuit_tendsto_zero

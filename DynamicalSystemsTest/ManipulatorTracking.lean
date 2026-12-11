/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.InputOutput.ManipulatorTracking
import DynamicalSystems.InputOutput.PlanarArm

/-! # Tracking a rotating reference with the two-link arm -/

open Manipulator.Tracking Manipulator.PlanarArm Filter Real
open scoped Topology

noncomputable section
namespace ArmTracking

def target : Reference 2 where
  position t := ![t, -t]
  velocity _ := ![1, -1]
  accel _ := 0
  motion t _ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id t
    · exact (hasDerivAt_id t).neg
  rate t _ := hasDerivAt_const _ _

/-- Both joints start at rest, one radian off target in opposite directions.
The actual link model supplies invertibility for every configuration. -/
theorem follow :
    ∃ q v, q 0 = ![1, -1] ∧ v 0 = 0 ∧ q 0 ≠ target.position 0 ∧
      ClosedLoop robot target 1 q v ∧
      (∀ t : ℝ, 0 ≤ t → ‖q t - target.position t‖ + ‖v t - target.velocity t‖ ≤
        7 * exp (-t) * (‖q 0 - target.position 0‖ + ‖v 0 - target.velocity 0‖)) ∧
      Tendsto (q - target.position) atTop (𝓝 0) ∧ Tendsto (v - target.velocity) atTop (𝓝 0) := by
  obtain ⟨q, v, hq, hv, h⟩ := exists_closedLoop robot target 1 zero_lt_one ![1, -1] 0
  have hp := fun (t : ℝ) (_ : 0 ≤ t) ↦ inertia_posDef (q t)
  refine ⟨q, v, hq, hv, ?_, h, ?_, h.convergence hp zero_lt_one⟩
  · intro he
    have := congrFun (hq.symm.trans he) 0
    norm_num [target] at this
  · intro t ht
    simpa only [one_mul] using h.stability hp zero_lt_one t ht

/-- Cancellation alone leaves a constant initial offset when the gains vanish. -/
theorem zero_gain :
    ∃ q v, ClosedLoop robot target 0 q v ∧ ∀ t, q t - target.position t = ![1, 0] := by
  refine ⟨_, _, modes robot target 0 ![1, 0] 0, ?_⟩
  intro t
  simp

end ArmTracking

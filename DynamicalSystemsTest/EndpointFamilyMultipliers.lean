/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.EndpointFamilyMultipliers

open Set
open scoped RealInnerProductSpace

/-- The nonlinear equality (s^2=0) cuts the feasible set down to the
reference. Its derivative vanishes, and the decreasing cost forces the
extracted cost multiplier to vanish. -/
theorem nonlinear_endpoint_forces_abnormal_multiplier :
    ∃ w : ℝ × ℝ, ‖w‖ = 1 ∧ w.1 = 0 := by
  let J (s : ℝ) := -s
  let C (s : ℝ) := s ^ 2
  let DJ (_ : ℝ) : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
  let DC (s : ℝ) : ℝ →L[ℝ] ℝ := (2 * s) • ContinuousLinearMap.id ℝ ℝ
  have hopt (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) (hs : C s = C 0) : J 0 ≤ J s := by
    have hz : s = 0 := by dsimp [C] at hs; nlinarith
    simp [hz]
  have hDJ (s : ℝ) : HasFDerivAt J (DJ s) s := (hasFDerivAt_id s).neg
  have hDC (s : ℝ) : HasFDerivAt C (DC s) s := by
    convert ((hasDerivAt_id s).pow 2).hasFDerivAt using 1
    · rfl
    · ext
      simp [DC, mul_comm, pow_one]
  have hDCc : Continuous DC :=
    (continuous_const.mul continuous_id).smul continuous_const
  obtain ⟨w, hw, hw₀, hwv⟩ := EndpointFamily.exists_normalized_multiplier
    isCompact_Icc (convex_Icc 0 1) (by simp) hopt (fun s _ ↦ hDJ s) (fun s _ ↦ hDC s)
    continuous_const.continuousWithinAt hDCc.continuousWithinAt
  have h := hwv 1 (by simp)
  have hw₁ : w.1 ≤ 0 := by simpa [DJ, DC, mul_neg] using h
  exact ⟨w, hw, le_antisymm hw₁ hw₀⟩

#print axioms nonlinear_endpoint_forces_abnormal_multiplier

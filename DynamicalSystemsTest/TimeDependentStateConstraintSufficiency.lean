/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.TimeDependentStateConstraintSufficiency

open ContinuousLinearMap

namespace OptimalControl.BoundedState.TimeDependentConstraintExample

noncomputable def mixedConstraint (q : ℝ × ℝ) : ℝ := q.1 * q.2

private theorem mixedConstraint_fderiv (q : ℝ × ℝ) :
    fderiv ℝ mixedConstraint q = q.1 • snd ℝ ℝ ℝ + q.2 • fst ℝ ℝ ℝ :=
  ((fst ℝ ℝ ℝ).hasFDerivAt.mul (snd ℝ ℝ ℝ).hasFDerivAt).fderiv

private theorem mixedConstraint_gradient (t x : ℝ) :
    constraintStateDerivative mixedConstraint t x = t • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  simp [constraintStateDerivative, mixedConstraint_fderiv, smul_eq_mul]

/-- At zero state velocity the true constraint rate still contains the
explicit time term. The mixed Hessian contributes a nonzero costate term. -/
theorem mixed_constraint_rate_and_normal_derivative :
    fderiv ℝ mixedConstraint (3, 2) (1, 0) = 2 ∧
      constraintStateDerivativeDifferential mixedConstraint 3 2 (1, 0) 1 = 1 := by
  constructor
  · simp [mixedConstraint_fderiv, smul_eq_mul]
  · have hs : ContDiff ℝ 2 mixedConstraint := by unfold mixedConstraint; fun_prop
    have hg := hasFDerivAt_constraintStateDerivative mixedConstraint hs 3 2
    have he : (fun q : ℝ × ℝ ↦ constraintStateDerivative mixedConstraint q.1 q.2) =
        fun q ↦ q.1 • ContinuousLinearMap.id ℝ ℝ := by
      funext q
      exact mixedConstraint_gradient q.1 q.2
    rw [he] at hg
    have hd := (fst ℝ ℝ ℝ).hasFDerivAt (x := (3, 2))
    have hj := hd.smul (hasFDerivAt_const (ContinuousLinearMap.id ℝ ℝ) (3, 2))
    have hdiff := hg.unique hj
    rw [hdiff]
    simp

end OptimalControl.BoundedState.TimeDependentConstraintExample

open OptimalControl.BoundedState.TimeDependentConstraintExample in
#print axioms mixed_constraint_rate_and_normal_derivative

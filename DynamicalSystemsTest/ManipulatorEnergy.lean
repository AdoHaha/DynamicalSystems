/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.InputOutput.ManipulatorEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped Matrix.Norms.Elementwise

namespace TwoLinkEnergyRegression

private abbrev Joints := Fin 2 → ℝ
private abbrev Inertia := Matrix (Fin 2) (Fin 2) ℝ

private noncomputable def inertiaConstant : Inertia := !![2, 1 / 2; 1 / 2, 1 / 2]
private noncomputable def inertiaVariable : Inertia := !![1, 1 / 2; 1 / 2, 0]
private noncomputable def inertia (q : Joints) : Inertia :=
  inertiaConstant + Real.cos (q 1) • inertiaVariable

private noncomputable def inertiaDerivative (q : Joints) : Joints →L[ℝ] Inertia :=
  ((-Real.sin (q 1)) • (ContinuousLinearMap.proj 1 : Joints →L[ℝ] ℝ)).smulRight inertiaVariable

private theorem hasFDerivAt_inertia (q : Joints) : HasFDerivAt inertia (inertiaDerivative q) q := by
  have h := (ContinuousLinearMap.proj 1 : Joints →L[ℝ] ℝ).hasFDerivAt (x := q)
  exact (h.cos.smul_const inertiaVariable).const_add inertiaConstant

private theorem inertia_symmetric (q : Joints) : (inertia q)ᵀ = inertia q := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def path (t : ℝ) : Joints := ![t, t]
private def velocity : Joints := ![1, 1]

private noncomputable def force (t : ℝ) : Joints :=
  Manipulator.coriolisVector (inertiaDerivative (path t)) velocity

/-- A normalized planar two-link inertia varies with the second joint angle.
For uniform joint rates, the nonzero velocity-dependent force delivers
exactly the kinetic energy change. -/
theorem forcePower_at_rightAngle :
    HasDerivAt (fun t ↦ Manipulator.energy inertia (fun _ ↦ 0) (path t) velocity) (-1) (Real.pi / 2) ∧
      velocity ⬝ᵥ force (Real.pi / 2) = -1 := by
  have hq (t : ℝ) : HasDerivAt path velocity t := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i <;> exact hasDerivAt_id t
  have hp : velocity ⬝ᵥ force (Real.pi / 2) = -1 := by
    rw [force, Manipulator.dotProduct_coriolisVector]
    norm_num [inertiaDerivative, path, velocity, inertiaVariable, dotProduct, mulVec,
      Fin.sum_univ_two, ContinuousLinearMap.smulRight_apply, Matrix.smul_apply]
  refine ⟨?_, hp⟩
  rw [← hp]
  exact Manipulator.hasDerivAt_energy_of_dynamics (hq _) (hasDerivAt_const _ _)
    (hasFDerivAt_inertia _) (hasFDerivAt_const 0 _) (inertia_symmetric _) (by
      have hzero : Manipulator.gradientVector (0 : Joints →L[ℝ] ℝ) = 0 := by
        funext i
        simp [Manipulator.gradientVector]
      simp [force, hzero])

#print axioms forcePower_at_rightAngle
#print axioms Manipulator.integral_forcePower_ge_neg_energy

end TwoLinkEnergyRegression

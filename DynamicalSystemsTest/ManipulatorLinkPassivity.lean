/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.InputOutput.ManipulatorLinkPassivity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Work, storage and viscous loss on a translating link -/

open Matrix MeasureTheory Set Manipulator
open scoped Matrix.Norms.Elementwise

namespace PrismaticLinkRegression

private abbrev Joints := Fin 1 → ℝ
private abbrev JointMatrix := Matrix (Fin 1) (Fin 1) ℝ
private abbrev SpatialMatrix := Matrix (Fin 3) (Fin 3) ℝ

private def translation : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]

private noncomputable def link : RigidLink 1 where
  mass := 2
  mass_nonneg := by norm_num
  bodyInertia := 1
  bodyInertia_posSemidef := PosSemidef.one
  centerOfMass q := translation *ᵥ q
  linearJacobian _ := translation
  angularJacobian _ := 0
  hasFDerivAt_centerOfMass _ := translation.mulVecLin.toContinuousLinearMap.hasFDerivAt
  differentiable_linearJacobian := differentiable_const _
  differentiable_angularJacobian := differentiable_const _
  linearDrag := (3 : ℝ) • (1 : SpatialMatrix)
  angularDrag := 0
  linearDrag_posSemidef := PosSemidef.one.smul (by norm_num)
  angularDrag_posSemidef := PosSemidef.zero

private noncomputable def robot : RigidManipulator (Fin 1) 1 where
  link _ := link
  gravityGradient := ![1, 0, 0]
  potentialReference _ := 1
  jointViscosity _ := 4
  jointViscosity_nonneg _ := by norm_num

private def configuration (r : ℝ) : Joints := ![r]
private def velocity (_ : ℝ) : Joints := ![1]
private def force (_ : ℝ) : Joints := ![9]

private theorem inertia_eq (q : Joints) : robot.inertia q = (2 : JointMatrix) := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [RigidManipulator.inertia, robot, link, translation, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.ofNat_apply, Fin.sum_univ_three]

private theorem damping_eq (q : Joints) : robot.damping q = (7 : JointMatrix) := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [RigidManipulator.damping, robot, link, translation, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.ofNat_apply, Fin.sum_univ_three, Matrix.diagonal]

private theorem potential_eq (q : Joints) : robot.potential q = 2 * (q 0 - 1) := by
  norm_num [RigidManipulator.potential, robot, link, translation, dotProduct, mulVec,
    Fin.sum_univ_three]

private theorem potential_gradient (q : Joints) :
    gradientVector (fderiv ℝ robot.potential q) = ![2] := by
  have hg := (((ContinuousLinearMap.proj 0 : Joints →L[ℝ] ℝ).hasFDerivAt
    (x := q)).sub_const 1).const_smul (2 : ℝ)
  change HasFDerivAt (fun x : Joints ↦ 2 * (x 0 - 1)) _ q at hg
  rw [funext potential_eq, hg.fderiv]
  ext i
  fin_cases i
  simp [gradientVector]

private theorem trajectory : robot.IsTrajectoryOn 1 2 configuration velocity force := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r _
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    exact hasDerivAt_id r
  · intro r _
    exact differentiableAt_const _
  · intro r _
    have hM : fderiv ℝ (fun _ : Joints ↦ (2 : JointMatrix)) (configuration r) = 0 :=
      (hasFDerivAt_const (2 : JointMatrix) (configuration r)).fderiv
    have hv : deriv velocity r = 0 := (hasDerivAt_const r (![1] : Joints)).deriv
    have hcor : coriolisVector (0 : Joints →L[ℝ] JointMatrix) (velocity r) = 0 := by
      simp [coriolisVector, show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl]
    rw [inertia_eq, damping_eq, potential_gradient, funext inertia_eq, hM, hv, hcor]
    ext i
    fin_cases i
    norm_num [velocity, force, dotProduct, mulVec, Matrix.ofNat_apply]
  · have h : (fun r ↦ velocity r ⬝ᵥ force r) = fun _ ↦ (9 : ℝ) := by
      funext r
      norm_num [velocity, force, dotProduct]
    rw [h]
    exact intervalIntegrable_const

/-- A mass-two prismatic link moves uphill with unit velocity. Viscous drag
removes seven units of work and the shifted gravitational storage increases by two. -/
theorem work_spends_storage_and_viscosity :
    (∫ r in (1 : ℝ)..2, velocity r ⬝ᵥ force r) = 9 ∧
    robot.storage (configuration 1) (velocity 1) = 1 ∧
    robot.storage (configuration 2) (velocity 2) = 3 ∧
    (∫ r in (1 : ℝ)..2, robot.dissipationPower (configuration r) (velocity r)) = 7 := by
  have hstorage (r : ℝ) : robot.storage (configuration r) (velocity r) = 1 + 2 * (r - 1) := by
    rw [RigidManipulator.storage, energy, inertia_eq, potential_eq]
    norm_num [velocity, configuration, dotProduct, mulVec, Matrix.ofNat_apply]
  have hloss : (fun r ↦ robot.dissipationPower (configuration r) (velocity r)) =
      fun _ ↦ (7 : ℝ) := by
    funext r
    rw [RigidManipulator.dissipationPower, damping_eq]
    norm_num [velocity, dotProduct, mulVec, Matrix.ofNat_apply]
  have hLossIntegral :
      (∫ r in (1 : ℝ)..2, robot.dissipationPower (configuration r) (velocity r)) = 7 := by
    rw [hloss, intervalIntegral.integral_const]
    norm_num
  have hwork := RigidManipulator.work_eq_storage_change_add_dissipation (by norm_num) trajectory
  rw [hstorage, hstorage, hLossIntegral] at hwork
  exact ⟨by linarith, by norm_num [hstorage], by norm_num [hstorage], hLossIntegral⟩

example : -robot.storage (configuration 1) (velocity 1) ≤
    ∫ r in (1 : ℝ)..2, velocity r ⬝ᵥ force r := by
  apply RigidManipulator.neg_storage_le_work (by norm_num) trajectory
  intro i
  norm_num [robot, link, configuration, translation, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

#print axioms RigidManipulator.inertia_posDef_of_velocity_coverage
#print axioms RigidManipulator.exists_potentialReference_of_isCompact
#print axioms RigidManipulator.hasFDerivAt_potential
#print axioms RigidManipulator.dissipationPower_eq_joint_add_link_sum
#print axioms RigidManipulator.work_eq_storage_change_add_dissipation
#print axioms RigidManipulator.isDissipativeWith_forceVelocityRelation
#print axioms work_spends_storage_and_viscosity

end PrismaticLinkRegression

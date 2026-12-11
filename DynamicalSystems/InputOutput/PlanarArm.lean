/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.InputOutput.RotationKinematics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Algebra.Order.Star.Real

/-!
# Two revolute links in a horizontal plane

Both masses, both distances from proximal joint to center of mass, the
inter-joint length, the axial body inertias and the joint damping coefficients
are one. The second joint angle is relative to the first link.
-/

@[expose] public noncomputable section

open Matrix Real
open scoped Matrix.Norms.Elementwise

namespace Manipulator.PlanarArm

open Rotation

abbrev Joint := Fin 2 → ℝ
abbrev Point := Fin 3 → ℝ
abbrev Jacobian := Matrix (Fin 3) (Fin 2) ℝ

/-- Absolute angle of each link. -/
def angle (i : Fin 2) : Joint →L[ℝ] ℝ :=
  if i = 0 then ContinuousLinearMap.proj 0 else
    (ContinuousLinearMap.proj 0 : Joint →L[ℝ] ℝ) + (ContinuousLinearMap.proj 1 : Joint →L[ℝ] ℝ)

def orientation (i : Fin 2) : Joint → Spatial := yaw ∘ angle i

/-- Both link orientations are proper rotations at every configuration. -/
theorem rotation (i : Fin 2) (q : Joint) :
    (orientation i q)ᵀ * orientation i q = 1 ∧ (orientation i q).det = 1 :=
  ⟨yaw_orthogonal _, yaw_det _⟩

/-- Unit offset from a joint to the corresponding mass center. -/
def offset (i : Fin 2) (q : Joint) : Point := ![cos (angle i q), sin (angle i q), 0]

theorem offset_eq (i : Fin 2) (q : Joint) :
    offset i q = orientation i q *ᵥ ![1, 0, 0] := by
  ext j
  fin_cases j <;> simp [offset, orientation, yaw, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

def tangent (i : Fin 2) (q : Joint) : Jacobian :=
  Matrix.of fun r c ↦ ![-sin (angle i q), cos (angle i q), 0] r * angle i (Pi.single c 1)

theorem tangent_mul (i : Fin 2) (q v : Joint) (r : Fin 3) :
    (tangent i q *ᵥ v) r = ![-sin (angle i q), cos (angle i q), 0] r * angle i v := by
  simp only [tangent, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  conv_rhs => rw [show v = ∑ j, v j • (Pi.single j 1 : Joint) by
    ext j; simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]]
  simp [map_smul, mul_comm]

theorem offset_deriv (i : Fin 2) (q : Joint) :
    HasFDerivAt (offset i) (tangent i q).mulVecLin.toContinuousLinearMap q := by
  have ha := (angle i).hasFDerivAt (x := q)
  apply hasFDerivAt_pi'.mpr
  intro r
  fin_cases r
  · apply ha.cos.congr_fderiv
    ext v
    exact (tangent_mul i q v 0).symm
  · apply ha.sin.congr_fderiv
    ext v
    exact (tangent_mul i q v 1).symm
  · apply (hasFDerivAt_const (0 : ℝ) q).congr_fderiv
    ext v
    change 0 = (tangent i q *ᵥ v) 2
    rw [tangent_mul]
    simp

theorem tangent_diff (i : Fin 2) : Differentiable ℝ (tangent i) := by
  apply differentiable_pi.mpr
  intro r
  apply differentiable_pi.mpr
  intro j
  apply Differentiable.mul_const
  fin_cases r
  · exact (angle i).differentiable.sin.neg
  · exact (angle i).differentiable.cos
  · exact differentiable_const _

def center (i : Fin 2) (q : Joint) : Point :=
  if i = 0 then offset 0 q else offset 0 q + offset 1 q

def linear (i : Fin 2) (q : Joint) : Jacobian :=
  if i = 0 then tangent 0 q else tangent 0 q + tangent 1 q

theorem center_deriv (i : Fin 2) (q : Joint) :
    HasFDerivAt (center i) (linear i q).mulVecLin.toContinuousLinearMap q := by
  fin_cases i
  · exact offset_deriv 0 q
  · apply ((offset_deriv 0 q).add (offset_deriv 1 q)).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    exact (add_mulVec (tangent 0 q) (tangent 1 q) v).symm

/-- Link angular velocity is obtained by differentiating its actual rotation. -/
def link (i : Fin 2) : RigidLink 2 where
  mass := 1
  mass_nonneg := zero_le_one
  bodyInertia := 1
  bodyInertia_posSemidef := PosSemidef.one
  centerOfMass := center i
  linearJacobian := linear i
  angularJacobian := bodyJacobian (orientation i)
  hasFDerivAt_centerOfMass := center_deriv i
  differentiable_linearJacobian := by
    fin_cases i
    · exact tangent_diff 0
    · exact (tangent_diff 0).add (tangent_diff 1)
  differentiable_angularJacobian := by
    unfold orientation
    rw [show bodyJacobian (yaw ∘ angle i) = _ from funext (yaw_jacobian (angle i))]
    exact differentiable_const _
  linearDrag := 0
  angularDrag := 0
  linearDrag_posSemidef := PosSemidef.zero
  angularDrag_posSemidef := PosSemidef.zero

def robot : RigidManipulator (Fin 2) 2 where
  link := link
  gravityGradient := 0
  potentialReference := 0
  jointViscosity _ := 1
  jointViscosity_nonneg _ := zero_le_one

theorem angular (i : Fin 2) (q : Joint) :
    (link i).angularJacobian q = if i = 0 then !![0, 0; 0, 0; 1, 0]
      else !![0, 0; 0, 0; 1, 1] := by
  change bodyJacobian (yaw ∘ angle i) q = _
  rw [yaw_jacobian]
  ext r j
  fin_cases i <;> fin_cases r <;> fin_cases j <;> norm_num [angle, Pi.single_apply]

theorem inertia_posDef (q : Joint) : (robot.inertia q).PosDef := by
  apply RigidManipulator.inertia_posDef_of_velocity_coverage
  intro v hv
  change ∃ i, _ ∨ 0 < ((link i).angularJacobian q *ᵥ v) ⬝ᵥ
    ((1 : Spatial) *ᵥ ((link i).angularJacobian q *ᵥ v))
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro hz
      apply hv
      funext i
      fin_cases i <;> assumption
    refine ⟨1, Or.inr ?_⟩
    norm_num [angular, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.one_apply, h]
    exact h1
  · refine ⟨0, Or.inr ?_⟩
    norm_num [angular, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.one_apply]
    exact h

/-- The elbow configuration controls the inertial coupling of the two joints. -/
theorem inertia (q : Joint) :
    robot.inertia q = !![5 + 2 * cos (q 1), 2 + cos (q 1); 2 + cos (q 1), 2] := by
  have he (i : Fin 2) : (link i).linearJacobian q = linear i q := rfl
  have hm (i : Fin 2) : (link i).mass = 1 := rfl
  have hb (i : Fin 2) : (link i).bodyInertia = 1 := rfl
  simp only [RigidManipulator.inertia, show robot.link = link from rfl, Fin.sum_univ_two,
    he, hm, hb, one_smul, angular, Matrix.mul_one]
  have h := Real.cos_sub (q 0 + q 1) (q 0)
  rw [add_sub_cancel_left] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [linear, tangent, angle, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] <;>
    nlinarith [sin_sq_add_cos_sq (q 0), sin_sq_add_cos_sq (q 0 + q 1)]

theorem damping (q : Joint) : robot.damping q = 1 := by
  simp [RigidManipulator.damping, robot, link, Matrix.diagonal_one]

theorem loss (q v : Joint) : robot.dissipationPower q v = v 0 ^ 2 + v 1 ^ 2 := by
  rw [RigidManipulator.dissipationPower, damping, one_mulVec]
  simp [dotProduct, Fin.sum_univ_two, sq]

theorem potential (q : Joint) : robot.potential q = 0 := by
  simp [RigidManipulator.potential, robot]

/-- Every solution of the damped arm equations satisfies the supplied-work bound. -/
theorem work {s t : ℝ} {q v f : ℝ → Joint} (hst : s ≤ t)
    (ht : robot.IsTrajectoryOn s t q v f) :
    -robot.storage (q s) (v s) ≤ ∫ r in s..t, v r ⬝ᵥ f r := by
  apply RigidManipulator.neg_storage_le_work hst ht
  intro i
  simp [robot]

end Manipulator.PlanarArm

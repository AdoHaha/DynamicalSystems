/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.InputOutput.PlanarArm

/-! # Work and rotational energy along a uniform turn of the extended arm -/

open Manipulator Manipulator.Rotation Manipulator.PlanarArm Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

noncomputable section
namespace ArmTurn

def position (t : ℝ) : Joint := ![t, 0]
def speed (_ : ℝ) : Joint := ![1, 0]
def torque (t : ℝ) := robot.inertia (position t) *ᵥ (0 : Joint) +
    coriolisVector (fderiv ℝ robot.inertia (position t)) (speed t) +
    gradientVector (fderiv ℝ robot.potential (position t)) + robot.damping (position t) *ᵥ speed t

theorem motion (t : ℝ) : HasDerivAt position (speed t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_id t
  · exact hasDerivAt_const _ _

/-- Both links rotate and each contributes half a unit of rotational energy. -/
theorem rotating (i : Fin 2) (t : ℝ) :
    let w := (link i).angularJacobian (position t) *ᵥ speed t
    hat w = (orientation i (position t))ᵀ * deriv (orientation i ∘ position) t ∧
      (w ⬝ᵥ ((link i).bodyInertia *ᵥ w)) / 2 = 1/2 := by
  constructor
  · apply along_path (R := orientation i) (fun q ↦ (rotation i q).1) _ (motion t)
    exact ((yaw_derivative _).hasFDerivAt.comp _ (angle i).hasFDerivAt).differentiableAt
  · rw [angular, show (link i).bodyInertia = 1 from rfl, one_mulVec]
    fin_cases i <;>
      norm_num [speed, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]

example : robot.inertia (position 0) ≠ robot.inertia ![0, Real.pi] := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
  norm_num [inertia, position] at he

theorem storage (t : ℝ) : robot.storage (position t) (speed t) = 7/2 := by
  rw [RigidManipulator.storage, energy, inertia, potential]
  norm_num [position, speed, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem power (t : ℝ) : speed t ⬝ᵥ torque t = 1 := by
  have hd := robot.hasDerivAt_storage_of_dampedDynamics (v := speed) (f := torque t)
    (motion t) (hasDerivAt_const _ _) rfl
  simp_rw [storage] at hd
  have h := hd.unique (hasDerivAt_const t _)
  rw [loss, show speed t 0 = 1 from rfl, show speed t 1 = 0 from rfl] at h
  rw [one_pow, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  exact sub_eq_zero.mp h

theorem trace : robot.IsTrajectoryOn 0 1 position speed torque where
  configuration_derivative r _ := motion r
  velocity_differentiable r _ := (hasDerivAt_const r _).differentiableAt
  force_balance r _ := by
    rw [show deriv speed r = 0 from (hasDerivAt_const r _).deriv]
    rfl
  power_integrable := by simp_rw [power]; exact intervalIntegrable_const

theorem work_and_loss :
    -robot.storage (position 0) (speed 0) ≤ ∫ r in (0 : ℝ)..1, speed r ⬝ᵥ torque r ∧
    (∫ r in (0 : ℝ)..1, robot.dissipationPower (position r) (speed r)) = 1 := by
  refine ⟨work zero_le_one trace, ?_⟩
  simp [loss, speed]

end ArmTurn

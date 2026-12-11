/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.InputOutput.ManipulatorEnergy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Rigid-link storage and manipulator passivity

The link inertia assembly uses the center-of-mass Jacobian and the angular
Jacobian expressed in body coordinates. This is the form of the kinetic
energy in Spong, Hutchinson and Vidyasagar, *Robot Modeling and Control*,
§7.2, with the rotation absorbed into the angular Jacobian. A lower
reference for each gravitational potential and viscous damping at the
links and joints give a nonnegative storage and an exact dissipation balance.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise

namespace Manipulator

/-- Inertial, kinematic, and viscous data for a rigid link. The center-of-mass
velocity is measured in world coordinates and the angular velocity is measured
in the same body frame as the rotational inertia and drag tensor. -/
structure RigidLink (n : ℕ) where
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  bodyInertia : Matrix (Fin 3) (Fin 3) ℝ
  bodyInertia_posSemidef : bodyInertia.PosSemidef
  centerOfMass : (Fin n → ℝ) → Fin 3 → ℝ
  linearJacobian : (Fin n → ℝ) → Matrix (Fin 3) (Fin n) ℝ
  angularJacobian : (Fin n → ℝ) → Matrix (Fin 3) (Fin n) ℝ
  hasFDerivAt_centerOfMass : ∀ q,
    HasFDerivAt centerOfMass (linearJacobian q).mulVecLin.toContinuousLinearMap q
  differentiable_linearJacobian : Differentiable ℝ linearJacobian
  differentiable_angularJacobian : Differentiable ℝ angularJacobian
  linearDrag : Matrix (Fin 3) (Fin 3) ℝ
  angularDrag : Matrix (Fin 3) (Fin 3) ℝ
  linearDrag_posSemidef : linearDrag.PosSemidef
  angularDrag_posSemidef : angularDrag.PosSemidef

/-- Robot link data, gravity, per-link potential references, and joint viscosity.
`gravityGradient` is the world-frame potential gradient per unit mass, so its
negative is the gravitational acceleration. Each reference is in units of
potential per unit mass. -/
structure RigidManipulator (ι : Type*) (n : ℕ) where
  link : ι → RigidLink n
  gravityGradient : Fin 3 → ℝ
  potentialReference : ι → ℝ
  jointViscosity : Fin n → ℝ
  jointViscosity_nonneg : ∀ j, 0 ≤ jointViscosity j

namespace RigidManipulator

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The generalized inertia assembled from translational and rotational link inertia. -/
def inertia (robot : RigidManipulator ι n) (q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, let L := robot.link i
    L.mass • ((L.linearJacobian q)ᵀ * L.linearJacobian q) +
      (L.angularJacobian q)ᵀ * L.bodyInertia * L.angularJacobian q

/-- The gravitational potential relative to the chosen per-link references. -/
def potential (robot : RigidManipulator ι n) (q : Fin n → ℝ) : ℝ :=
  ∑ i, (robot.link i).mass *
    (robot.gravityGradient ⬝ᵥ (robot.link i).centerOfMass q - robot.potentialReference i)

/-- The generalized viscous damping assembles joint damping with the link drag tensors. -/
def damping (robot : RigidManipulator ι n) (q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal robot.jointViscosity + ∑ i, let L := robot.link i
    (L.linearJacobian q)ᵀ * L.linearDrag * L.linearJacobian q +
      (L.angularJacobian q)ᵀ * L.angularDrag * L.angularJacobian q

/-- The mechanical storage relative to the per-link potential references. -/
def storage (robot : RigidManipulator ι n) (q v : Fin n → ℝ) : ℝ :=
  energy robot.inertia robot.potential q v

/-- The instantaneous power dissipated by link and joint viscosity. -/
def dissipationPower (robot : RigidManipulator ι n) (q v : Fin n → ℝ) : ℝ :=
  v ⬝ᵥ (robot.damping q *ᵥ v)

private theorem transpose_mul_mul_posSemidef
    {a b : ℕ} {S : Matrix (Fin a) (Fin a) ℝ} (hS : S.PosSemidef)
    (J : Matrix (Fin a) (Fin b) ℝ) : (Jᵀ * S * J).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same J

/-- Nonnegative link masses and positive semidefinite body inertias give a positive
semidefinite joint inertia at every configuration. -/
theorem inertia_posSemidef (robot : RigidManipulator ι n) (q : Fin n → ℝ) :
    (robot.inertia q).PosSemidef := by
  refine posSemidef_sum Finset.univ fun i _ ↦ ?_
  let L := robot.link i
  have hlin : ((L.linearJacobian q)ᵀ * L.linearJacobian q).PosSemidef := by
    simpa only [Matrix.mul_one] using
      transpose_mul_mul_posSemidef (Matrix.PosSemidef.one (n := Fin 3) (R := ℝ))
        (L.linearJacobian q)
  exact (hlin.smul L.mass_nonneg).add
    (transpose_mul_mul_posSemidef L.bodyInertia_posSemidef (L.angularJacobian q))

/-- The relative gravitational potential is nonnegative wherever every link
is above its reference in the direction of increasing potential. -/
theorem potential_nonneg (robot : RigidManipulator ι n) {q : Fin n → ℝ}
    (href : ∀ i, robot.potentialReference i ≤
      robot.gravityGradient ⬝ᵥ (robot.link i).centerOfMass q) : 0 ≤ robot.potential q :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (robot.link i).mass_nonneg (sub_nonneg.mpr (href i))

/-- Mechanical storage is nonnegative under per-link lower bounds on gravitational potential. -/
theorem storage_nonneg (robot : RigidManipulator ι n) {q v : Fin n → ℝ}
    (href : ∀ i, robot.potentialReference i ≤
      robot.gravityGradient ⬝ᵥ (robot.link i).centerOfMass q) : 0 ≤ robot.storage q v :=
  energy_nonneg (robot.inertia_posSemidef q) (robot.potential_nonneg href)

omit [Fintype ι] in
/-- Every compact configuration set admits per-link potential references. -/
theorem exists_potentialReference_of_isCompact (robot : RigidManipulator ι n)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    ∃ reference : ι → ℝ, ∀ q ∈ K, ∀ i,
      reference i ≤ robot.gravityGradient ⬝ᵥ (robot.link i).centerOfMass q := by
  have hbounded (i : ι) :
      BddBelow ((fun q ↦ robot.gravityGradient ⬝ᵥ (robot.link i).centerOfMass q) '' K) := by
    have hc : Continuous (robot.link i).centerOfMass :=
      (show Differentiable ℝ (robot.link i).centerOfMass from
        fun q ↦ ((robot.link i).hasFDerivAt_centerOfMass q).differentiableAt).continuous
    exact (hK.image (continuous_const.dotProduct hc)).bddBelow
  choose reference hreference using hbounded
  exact ⟨reference, fun q hq i ↦ hreference i ⟨q, hq, rfl⟩⟩

/-- The assembled damping is positive semidefinite. -/
theorem damping_posSemidef (robot : RigidManipulator ι n) (q : Fin n → ℝ) :
    (robot.damping q).PosSemidef := by
  refine (PosSemidef.diagonal robot.jointViscosity_nonneg).add
    (posSemidef_sum Finset.univ fun i _ ↦ ?_)
  let L := robot.link i
  exact (transpose_mul_mul_posSemidef L.linearDrag_posSemidef (L.linearJacobian q)).add
    (transpose_mul_mul_posSemidef L.angularDrag_posSemidef (L.angularJacobian q))

/-- Viscous damping always removes or preserves mechanical energy. -/
theorem dissipationPower_nonneg (robot : RigidManipulator ι n) (q v : Fin n → ℝ) :
    0 ≤ robot.dissipationPower q v := by
  simpa only [dissipationPower, star_trivial] using
    (robot.damping_posSemidef q).dotProduct_mulVec_nonneg v

private theorem dotProduct_congruence {a b : ℕ} (J : Matrix (Fin a) (Fin b) ℝ)
    (S : Matrix (Fin a) (Fin a) ℝ) (v : Fin b → ℝ) :
    v ⬝ᵥ ((Jᵀ * S * J) *ᵥ v) = (J *ᵥ v) ⬝ᵥ (S *ᵥ (J *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

/-- Joint kinetic energy is the sum of translational and rotational link energies. -/
theorem inertia_quadratic_eq_link_sum (robot : RigidManipulator ι n) (q v : Fin n → ℝ) :
    v ⬝ᵥ (robot.inertia q *ᵥ v) = ∑ i, let L := robot.link i
      let u := L.linearJacobian q *ᵥ v
      let ω := L.angularJacobian q *ᵥ v
      L.mass * (u ⬝ᵥ u) + ω ⬝ᵥ (L.bodyInertia *ᵥ ω) := by
  unfold inertia
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_congruence]
  have hlin := dotProduct_congruence ((robot.link i).linearJacobian q)
    (1 : Matrix (Fin 3) (Fin 3) ℝ) v
  rw [Matrix.mul_one, one_mulVec] at hlin
  rw [hlin]

/-- Joint inertia is positive definite if every nonzero joint velocity gives
a positive translational or rotational contribution at some link. -/
theorem inertia_posDef_of_velocity_coverage (robot : RigidManipulator ι n) (q : Fin n → ℝ)
    (hcover : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ i : ι, let L := robot.link i
      (0 < L.mass ∧ L.linearJacobian q *ᵥ v ≠ 0) ∨
        0 < (L.angularJacobian q *ᵥ v) ⬝ᵥ (L.bodyInertia *ᵥ (L.angularJacobian q *ᵥ v))) :
    (robot.inertia q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (robot.inertia_posSemidef q).isHermitian ?_
  intro v hv
  simp only [star_trivial]
  rw [inertia_quadratic_eq_link_sum]
  let translational (i : ι) := (robot.link i).mass *
    (((robot.link i).linearJacobian q *ᵥ v) ⬝ᵥ ((robot.link i).linearJacobian q *ᵥ v))
  let rotational (i : ι) := ((robot.link i).angularJacobian q *ᵥ v) ⬝ᵥ
    ((robot.link i).bodyInertia *ᵥ ((robot.link i).angularJacobian q *ᵥ v))
  have htrans (i : ι) : 0 ≤ translational i := by
    apply mul_nonneg (robot.link i).mass_nonneg
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hrot (i : ι) : 0 ≤ rotational i := by
    simpa only [rotational, star_trivial] using
      (robot.link i).bodyInertia_posSemidef.dotProduct_mulVec_nonneg
        ((robot.link i).angularJacobian q *ᵥ v)
  change 0 < ∑ i, (translational i + rotational i)
  refine Finset.sum_pos' (fun i _ ↦ add_nonneg (htrans i) (hrot i)) ?_
  obtain ⟨i, hm | hr⟩ := hcover v hv
  · refine ⟨i, Finset.mem_univ _, add_pos_of_pos_of_nonneg (mul_pos hm.1 ?_) (hrot i)⟩
    exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
      (Ne.symm (fun h ↦ hm.2 (dotProduct_self_eq_zero.mp h)))
  · exact ⟨i, Finset.mem_univ _, add_pos_of_nonneg_of_pos (htrans i) hr⟩

/-- Viscous power splits into joint losses and the link drag quadratic forms. -/
theorem dissipationPower_eq_joint_add_link_sum (robot : RigidManipulator ι n)
    (q v : Fin n → ℝ) :
    robot.dissipationPower q v = (∑ j, robot.jointViscosity j * (v j) ^ 2) +
      ∑ i, let L := robot.link i
        let u := L.linearJacobian q *ᵥ v
        let ω := L.angularJacobian q *ᵥ v
        u ⬝ᵥ (L.linearDrag *ᵥ u) + ω ⬝ᵥ (L.angularDrag *ᵥ ω) := by
  unfold dissipationPower damping
  rw [add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum]
  congr 1
  · simp only [dotProduct, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [add_mulVec, dotProduct_add, dotProduct_congruence]

private theorem differentiable_matrix_product {a b c : ℕ}
    {F : (Fin n → ℝ) → Matrix (Fin a) (Fin b) ℝ}
    {G : (Fin n → ℝ) → Matrix (Fin b) (Fin c) ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) :
    Differentiable ℝ (fun q ↦ F q * G q) := by
  intro q
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
  change DifferentiableAt ℝ (fun p ↦ ∑ k, F p i k * G p k j) q
  apply DifferentiableAt.fun_sum
  intro k _
  exact ((differentiableAt_pi.mp (differentiableAt_pi.mp (hF q) i) k)).mul
    (differentiableAt_pi.mp (differentiableAt_pi.mp (hG q) k) j)

private theorem differentiable_matrix_transpose {a b : ℕ}
    {F : (Fin n → ℝ) → Matrix (Fin a) (Fin b) ℝ} (hF : Differentiable ℝ F) :
    Differentiable ℝ (fun q ↦ (F q)ᵀ) := by
  intro q
  exact differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
    differentiableAt_pi.mp (differentiableAt_pi.mp (hF q) j) i

private theorem differentiable_matrix_congruence {a : ℕ}
    {J : (Fin n → ℝ) → Matrix (Fin a) (Fin n) ℝ}
    (hJ : Differentiable ℝ J) (S : Matrix (Fin a) (Fin a) ℝ) :
    Differentiable ℝ (fun q ↦ (J q)ᵀ * S * J q) :=
  differentiable_matrix_product
    (differentiable_matrix_product (differentiable_matrix_transpose hJ)
      (differentiable_const S)) hJ

private theorem continuous_matrix_congruence {a : ℕ}
    {J : (Fin n → ℝ) → Matrix (Fin a) (Fin n) ℝ}
    (hJ : Continuous J) (S : Matrix (Fin a) (Fin a) ℝ) :
    Continuous (fun q ↦ (J q)ᵀ * S * J q) :=
  (hJ.matrix_transpose.matrix_mul continuous_const).matrix_mul hJ

/-- Differentiable link kinematics give a differentiable joint inertia. -/
theorem differentiable_inertia (robot : RigidManipulator ι n) :
    Differentiable ℝ robot.inertia := by
  apply Differentiable.fun_sum
  intro i _
  let L := robot.link i
  have hlin := differentiable_matrix_product
    (differentiable_matrix_transpose L.differentiable_linearJacobian)
    L.differentiable_linearJacobian
  exact (hlin.const_smul L.mass).add
    (differentiable_matrix_congruence L.differentiable_angularJacobian L.bodyInertia)

/-- The derivative of the assembled gravity potential is obtained from the
center-of-mass Jacobians. The potential references contribute zero derivative. -/
theorem hasFDerivAt_potential (robot : RigidManipulator ι n) (q : Fin n → ℝ) :
    HasFDerivAt robot.potential
      (∑ i, (robot.link i).mass •
        (((dotProductBilin ℝ ℝ robot.gravityGradient).toContinuousLinearMap).comp
          ((robot.link i).linearJacobian q).mulVecLin.toContinuousLinearMap)) q := by
  apply HasFDerivAt.fun_sum
  intro i _
  let g := (dotProductBilin ℝ ℝ robot.gravityGradient).toContinuousLinearMap
  exact ((g.hasFDerivAt.comp q ((robot.link i).hasFDerivAt_centerOfMass q)).sub_const
    (robot.potentialReference i)).const_smul (robot.link i).mass

/-- Continuous link kinematics give continuous joint damping. -/
theorem continuous_damping (robot : RigidManipulator ι n) : Continuous robot.damping := by
  refine continuous_const.add (continuous_finsetSum _ fun i _ ↦ ?_)
  let L := robot.link i
  exact (continuous_matrix_congruence L.differentiable_linearJacobian.continuous L.linearDrag).add
    (continuous_matrix_congruence L.differentiable_angularJacobian.continuous L.angularDrag)

/-- For link data and viscous damping, supplied power is the storage derivative
plus instantaneous dissipation. -/
theorem hasDerivAt_storage_of_dampedDynamics (robot : RigidManipulator ι n)
    {q v : ℝ → Fin n → ℝ} {t : ℝ} {a f : Fin n → ℝ}
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t)
    (hdynamics : robot.inertia (q t) *ᵥ a +
        coriolisVector (fderiv ℝ robot.inertia (q t)) (v t) +
        gradientVector (fderiv ℝ robot.potential (q t)) + robot.damping (q t) *ᵥ v t = f) :
    HasDerivAt (fun r ↦ robot.storage (q r) (v r))
      (v t ⬝ᵥ f - robot.dissipationPower (q t) (v t)) t := by
  have hM := (robot.differentiable_inertia (q t)).hasFDerivAt
  have hV := (robot.hasFDerivAt_potential (q t)).differentiableAt.hasFDerivAt
  have hsym : (robot.inertia (q t))ᵀ = robot.inertia (q t) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (robot.inertia_posSemidef (q t)).isHermitian.eq
  have hd := hasDerivAt_energy_of_dynamics hq hv hM hV hsym (eq_sub_of_add_eq hdynamics)
  simpa only [storage, dissipationPower, dotProduct_sub] using hd

/-- A force-velocity trajectory on an interval, using the inertia, gravity,
and damping obtained from the rigid links. -/
structure IsTrajectoryOn (robot : RigidManipulator ι n) (s t : ℝ)
    (q v f : ℝ → Fin n → ℝ) : Prop where
  configuration_derivative : ∀ r ∈ Icc s t, HasDerivAt q (v r) r
  velocity_differentiable : ∀ r ∈ Icc s t, DifferentiableAt ℝ v r
  force_balance : ∀ r ∈ Icc s t,
    robot.inertia (q r) *ᵥ deriv v r +
      coriolisVector (fderiv ℝ robot.inertia (q r)) (v r) +
      gradientVector (fderiv ℝ robot.potential (q r)) + robot.damping (q r) *ᵥ v r = f r
  power_integrable : IntervalIntegrable (fun r ↦ v r ⬝ᵥ f r) volume s t

/-- Work supplied by the applied generalized force is the change in mechanical
storage plus the integral of the link and joint dissipation power. -/
theorem work_eq_storage_change_add_dissipation {robot : RigidManipulator ι n}
    {s t : ℝ} {q v f : ℝ → Fin n → ℝ} (hst : s ≤ t)
    (htrace : robot.IsTrajectoryOn s t q v f) :
    (∫ r in s..t, v r ⬝ᵥ f r) =
      robot.storage (q t) (v t) - robot.storage (q s) (v s) +
        ∫ r in s..t, robot.dissipationPower (q r) (v r) := by
  have hq : ContinuousOn q (Icc s t) := fun r hr ↦
    (htrace.configuration_derivative r hr).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc s t) := fun r hr ↦
    (htrace.velocity_differentiable r hr).continuousAt.continuousWithinAt
  have hc : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      robot.dissipationPower p.1 p.2) :=
    continuous_snd.dotProduct
      ((robot.continuous_damping.comp continuous_fst).matrix_mulVec continuous_snd)
  have hint : IntervalIntegrable (fun r ↦ robot.dissipationPower (q r) (v r)) volume s t :=
    (hc.comp_continuousOn (hq.prodMk hv)).intervalIntegrable_of_Icc hst
  have hbalance := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ robot.storage (q r) (v r))
    (f' := fun r ↦ v r ⬝ᵥ f r - robot.dissipationPower (q r) (v r))
    (by
      rw [uIcc_of_le hst]
      intro r hr
      exact robot.hasDerivAt_storage_of_dampedDynamics (htrace.configuration_derivative r hr)
        ((htrace.velocity_differentiable r hr).hasDerivAt) (htrace.force_balance r hr))
    (htrace.power_integrable.sub hint)
  rw [intervalIntegral.integral_sub htrace.power_integrable hint] at hbalance
  exact eq_add_of_sub_eq hbalance

/-- The change in storage is bounded by the supplied work. -/
theorem storage_change_le_work {robot : RigidManipulator ι n}
    {s t : ℝ} {q v f : ℝ → Fin n → ℝ} (hst : s ≤ t)
    (htrace : robot.IsTrajectoryOn s t q v f) :
    robot.storage (q t) (v t) - robot.storage (q s) (v s) ≤ ∫ r in s..t, v r ⬝ᵥ f r := by
  rw [work_eq_storage_change_add_dissipation hst htrace]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg_of_forall hst fun r ↦
      robot.dissipationPower_nonneg (q r) (v r))

/-- A manipulator can return at most its initial storage as net work when
the terminal potential references are admissible. -/
theorem neg_storage_le_work {robot : RigidManipulator ι n}
    {s t : ℝ} {q v f : ℝ → Fin n → ℝ} (hst : s ≤ t)
    (htrace : robot.IsTrajectoryOn s t q v f)
    (href : ∀ i, robot.potentialReference i ≤
      robot.gravityGradient ⬝ᵥ (robot.link i).centerOfMass (q t)) :
    -robot.storage (q s) (v s) ≤ ∫ r in s..t, v r ⬝ᵥ f r := by
  apply le_trans _ (storage_change_le_work hst htrace)
  simpa only [zero_sub] using
    (sub_le_sub (robot.storage_nonneg (v := v t) href) (le_refl (robot.storage (q s) (v s))))

/-- Applied-force and velocity traces of the rigid-link model on a fixed
horizon, with a bound on initial storage and admissible potential references. -/
def forceVelocityRelation (robot : RigidManipulator ι n) (s t storageBound : ℝ) :
    SetRel (ℝ → Fin n → ℝ) (ℝ → Fin n → ℝ) :=
  {p | ∃ q, robot.IsTrajectoryOn s t q p.2 p.1 ∧
      robot.storage (q s) (p.2 s) ≤ storageBound ∧
      ∀ r ∈ Icc s t, ∀ i, robot.potentialReference i ≤
        robot.gravityGradient ⬝ᵥ (robot.link i).centerOfMass (q r)}

/-- The force-velocity relation is dissipative in the library's negative
supplied-power convention. -/
theorem isDissipativeWith_forceVelocityRelation (robot : RigidManipulator ι n)
    {s t storageBound : ℝ} (hst : s ≤ t) :
    SetRel.IsDissipativeWith (fun f v ↦ -(v ⬝ᵥ f))
      (s := fun (_ : Unit) ↦ Ioc s t) (robot.forceVelocityRelation s t storageBound)
      (-storageBound) (fun _ _ ↦ True) := by
  apply isDissipativeWith_of_work_bound (fun _ ↦ hst)
  intro _ f v hv
  obtain ⟨q, htrace, hbound, href⟩ := hv.2
  exact (neg_le_neg hbound).trans (neg_storage_le_work hst htrace (href t ⟨hst, le_rfl⟩))

end RigidManipulator
end Manipulator

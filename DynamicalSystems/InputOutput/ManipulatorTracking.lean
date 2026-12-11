/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.InputOutput.ManipulatorLinkPassivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

/-!
# Computed torque tracking for a damped rigid manipulator

The implemented input cancels the exact model terms and uses proportional
and derivative gains 2a² and 3a. The two closed-loop rates are a and 2a.
See Spong, Hutchinson and Vidyasagar, Robot Modeling and Control, §8.2.
-/

@[expose] public noncomputable section

open Matrix Set Filter Real
open scoped Matrix.Norms.Elementwise Topology

namespace Manipulator.Tracking

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "Vec" => Fin n → ℝ

/-- Desired joint position, velocity and acceleration. -/
structure Reference (n : ℕ) where
  position : ℝ → Fin n → ℝ
  velocity : ℝ → Fin n → ℝ
  accel : ℝ → Fin n → ℝ
  motion : ∀ t : ℝ, 0 ≤ t → HasDerivAt position (velocity t) t
  rate : ∀ t : ℝ, 0 ≤ t → HasDerivAt velocity (accel t) t

variable (M : RigidManipulator ι n) (r : Reference n) (a : ℝ)

/-- The input uses the reference acceleration and measured position and
velocity, with exact cancellation of Coriolis, gravity and damping terms. -/
def torque (t : ℝ) (q v : Vec) : Vec :=
  M.inertia q *ᵥ (r.accel t - (3 * a) • (v - r.velocity t) -
    (2 * a ^ 2) • (q - r.position t)) +
  coriolisVector (fderiv ℝ M.inertia q) v +
  gradientVector (fderiv ℝ M.potential q) + M.damping q *ᵥ v

/-- Existence hypothesis on the positive half-line, in physical coordinates. -/
structure ClosedLoop (q v : ℝ → Fin n → ℝ) : Prop where
  motion : ∀ t : ℝ, 0 ≤ t → HasDerivAt q (v t) t
  rate : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ v t
  balance : ∀ t : ℝ, 0 ≤ t →
    M.inertia (q t) *ᵥ deriv v t +
      coriolisVector (fderiv ℝ M.inertia (q t)) (v t) +
      gradientVector (fderiv ℝ M.potential (q t)) + M.damping (q t) *ᵥ v t =
      torque M r a t (q t) (v t)

variable {M r a} {q v : ℝ → Fin n → ℝ}

/-- Injectivity of the inertia turns torque balance into the tracking equation. -/
theorem ClosedLoop.error_dynamics (H : ClosedLoop M r a q v)
    (hp : ∀ t : ℝ, 0 ≤ t → (M.inertia (q t)).PosDef) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (q - r.position) ((v - r.velocity) t) t ∧
    HasDerivAt (v - r.velocity)
      ((-(3 * a)) • ((v - r.velocity) t) - (2 * a ^ 2) • ((q - r.position) t)) t := by
  have he := H.balance t ht
  unfold torque at he
  have hd := Matrix.mulVec_injective_of_isUnit (hp t ht).isUnit
    (add_right_cancel (add_right_cancel (add_right_cancel he)))
  refine ⟨(H.motion t ht).sub (r.motion t ht), ?_⟩
  have h := (H.rate t ht).hasDerivAt.sub (r.rate t ht)
  rw [hd] at h
  convert h using 1
  simp only [Pi.sub_apply]
  module

private theorem decay {w : ℝ → Fin n → ℝ} {b : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → HasDerivAt w ((-b) • w s) s) (t : ℝ) (ht : 0 ≤ t) :
    w t = exp (-(b * t)) • w 0 := by
  let g := fun s ↦ exp (b * s) • w s
  have hg (s : ℝ) (hs : 0 ≤ s) : HasDerivAt g 0 s := by
    have d := (((hasDerivAt_id' s).const_mul b).exp).smul (h s hs)
    convert d using 1
    module
  have hc : g t = g 0 := by
    exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hg s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by simpa using
        (hg s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs))
      ht le_rfl
  simp only [g, mul_zero, exp_zero, one_smul] at hc
  rw [← hc, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]

omit [Fintype ι] in
private theorem tracking_estimate {e d : ℝ → Fin n → ℝ}
    (ha : 0 < a) (h : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (d t) t ∧
      HasDerivAt d ((-(3 * a)) • d t - (2 * a ^ 2) • e t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    a * ‖e t‖ + ‖d t‖ ≤ 7 * exp (-(a * t)) * (a * ‖e 0‖ + ‖d 0‖) := by
  let w := fun s ↦ d s + a • e s
  let z := fun s ↦ d s + (2 * a) • e s
  have hw (s : ℝ) (hs : 0 ≤ s) : HasDerivAt w ((-(2 * a)) • w s) s := by
    convert (h s hs).2.add ((h s hs).1.const_smul a) using 1
    unfold w
    module
  have hz (s : ℝ) (hs : 0 ≤ s) : HasDerivAt z ((-a) • z s) s := by
    convert (h s hs).2.add ((h s hs).1.const_smul (2 * a)) using 1
    unfold z
    module
  have he : a • e t = z t - w t := by unfold z w; module
  have hd : d t = (2 : ℝ) • w t - z t := by unfold z w; module
  have h1 := norm_sub_le (z t) (w t)
  have h2 := norm_sub_le ((2 : ℝ) • w t) (z t)
  rw [← he, norm_smul, Real.norm_of_nonneg ha.le] at h1
  rw [← hd, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
  have h3 : ‖w t‖ ≤ exp (-(a * t)) * (‖d 0‖ + a * ‖e 0‖) := by
    rw [decay hw t ht, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    apply mul_le_mul _ _ (norm_nonneg _) (exp_pos _).le
    · exact exp_le_exp.mpr (by nlinarith)
    · simpa only [norm_smul, Real.norm_of_nonneg ha.le] using norm_add_le (d 0) (a • e 0)
  have h4 : ‖z t‖ ≤ exp (-(a * t)) * (‖d 0‖ + 2 * a * ‖e 0‖) := by
    rw [decay hz t ht, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    simpa only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * a)]
      using norm_add_le (d 0) ((2 * a) • e 0)
  linarith [mul_nonneg (exp_pos (-(a * t))).le (norm_nonneg (d 0))]

/-- Uniform exponential stability in the weighted position and velocity error. -/
theorem ClosedLoop.stability (H : ClosedLoop M r a q v)
    (hp : ∀ t : ℝ, 0 ≤ t → (M.inertia (q t)).PosDef) (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) :
    a * ‖q t - r.position t‖ + ‖v t - r.velocity t‖ ≤
      7 * exp (-(a * t)) * (a * ‖q 0 - r.position 0‖ + ‖v 0 - r.velocity 0‖) :=
  tracking_estimate (e := q - r.position) (d := v - r.velocity) ha (H.error_dynamics hp) t ht

/-- Both tracking errors vanish on every such trajectory. -/
theorem ClosedLoop.convergence (H : ClosedLoop M r a q v)
    (hp : ∀ t : ℝ, 0 ≤ t → (M.inertia (q t)).PosDef) (ha : 0 < a) :
    Tendsto (q - r.position) atTop (𝓝 0) ∧ Tendsto (v - r.velocity) atTop (𝓝 0) := by
  have he : Tendsto (fun t ↦ exp (-(a * t))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id))
  have hs : Tendsto (fun t ↦ a * ‖q t - r.position t‖ + ‖v t - r.velocity t‖)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ H.stability hp ha t ht) ?_
    simpa using (he.const_mul 7).mul_const (a * ‖q 0 - r.position 0‖ + ‖v 0 - r.velocity 0‖)
  constructor
  · have hq := squeeze_zero (fun t ↦ mul_nonneg ha.le (norm_nonneg (q t - r.position t)))
      (fun t ↦ le_add_of_nonneg_right (norm_nonneg (v t - r.velocity t))) hs
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Pi.sub_apply, inv_mul_cancel_left₀ ha.ne', mul_zero] using hq.const_mul a⁻¹
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun _ ↦ le_add_of_nonneg_left (mul_nonneg ha.le (norm_nonneg _))) hs)

variable (M r a)

/-- Exact tracking solutions with two free decaying modes. -/
theorem modes (A B : Vec) :
    let x := fun t ↦ exp (-(a * t)) • A
    let y := fun t ↦ exp (-(2 * a * t)) • B
    ClosedLoop M r a (r.position + x + y)
      (r.velocity + (-a) • x + (-(2 * a)) • y) := by
  intro x y
  have dx (t) : HasDerivAt x ((-a) • x t) t := by
    convert (((hasDerivAt_id' t).const_mul a).neg.exp.smul_const A) using 1
    unfold x
    module
  have dy (t) : HasDerivAt y ((-(2 * a)) • y t) t := by
    convert (((hasDerivAt_id' t).const_mul (2 * a)).neg.exp.smul_const B) using 1
    unfold y
    module
  have dv (t : ℝ) (ht : 0 ≤ t) :=
    ((r.rate t ht).add ((dx t).const_smul (-a))).add ((dy t).const_smul (-(2 * a)))
  refine ⟨fun t ht ↦ ((r.motion t ht).add (dx t)).add (dy t),
    fun t ht ↦ (dv t ht).differentiableAt, ?_⟩
  intro t ht
  rw [(dv t ht).deriv, torque]
  simp only [Pi.add_apply, Pi.smul_apply]
  congr 4
  module

/-- The implemented feedback admits a global forward solution for arbitrary
initial position and velocity. This construction needs no compactness assumption. -/
theorem exists_closedLoop (ha : 0 < a) (q₀ v₀ : Vec) :
    ∃ q v, q 0 = q₀ ∧ v 0 = v₀ ∧ ClosedLoop M r a q v := by
  let e := q₀ - r.position 0
  let d := a⁻¹ • (v₀ - r.velocity 0)
  have he : a • d = v₀ - r.velocity 0 := smul_inv_smul₀ ha.ne' _
  refine ⟨_, _, ?_, ?_, modes M r a ((2 : ℝ) • e + d) (-e - d)⟩
  · simp only [Pi.add_apply, mul_zero, neg_zero, exp_zero, one_smul, e]
    module
  · simp only [Pi.add_apply, Pi.smul_apply, mul_zero, neg_zero, exp_zero, one_smul]
    calc
      _ = r.velocity 0 + a • d := by module
      _ = v₀ := by rw [he]; abel

end Manipulator.Tracking

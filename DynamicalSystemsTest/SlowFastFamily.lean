/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Stability.FrozenLyapunov
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A coupled family with a nonzero boundary layer

For `x' = 1 + z - x` and `ε z' = x - z + ε (1 + z - x)`, both cross derivatives are
nonzero for `0 < ε ≤ 1/2`. The initial conditions are `x(0) = 0`, `z(0) = 1`.
The mismatch decays as `exp(-t/ε)` and changes the slow trajectory. The reduced solution
is `t`. We construct all bounds for the family theorem independently of ε.
-/

open Set SlowFast
open scoped RealInnerProductSpace
noncomputable section

namespace SlowFastFamily

def model : Model ℝ ℝ where
  slow := fun _ x z _ ↦ 1 + (z - x)
  fast := fun _ x z ε ↦ x - z + ε * (1 + (z - x))
  equilibrium := Prod.snd
  equilibrium_root := fun _ _ ↦ by simp

/-- Transient in physical time. -/
def layer (ε t : ℝ) : ℝ := Real.exp (-t / ε)

/-- Full slow trajectory with the integrated initial layer. -/
def slow (ε t : ℝ) : ℝ := t + ε * (1 - layer ε t)

/-- Full fast trajectory. -/
def fast (ε t : ℝ) : ℝ := slow ε t + layer ε t

private theorem mismatch (ε t : ℝ) : model.fastError (slow ε) (fast ε) t = layer ε t := by
  simp [Model.fastError, model, fast]

private theorem speed (ε t : ℝ) :
    model.slow t (slow ε t) (fast ε t) ε = 1 + layer ε t := by
  simp [model, fast]

private theorem speed_bound {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    ‖1 + layer ε t‖ ≤ 2 := by
  have he : layer ε t ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ht) hε.le)
  have hp : 0 < layer ε t := Real.exp_pos _
  rw [Real.norm_of_nonneg (by positivity)]
  linarith

private theorem layer_deriv {ε : ℝ} (t : ℝ) :
    HasDerivAt (layer ε) (layer ε t * (-1 / ε)) t :=
  ((hasDerivAt_id' t).neg.div_const ε).exp

private theorem slow_deriv {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (slow ε) (model.slow t (slow ε t) (fast ε t) ε) t := by
  rw [speed]
  convert (hasDerivAt_id' t).add (((layer_deriv (ε := ε) t).const_sub 1).const_mul ε)
    using 1
  · rfl
  field_simp

private theorem fast_deriv {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (fast ε) (ε⁻¹ • model.fast t (slow ε t) (fast ε t) ε) t := by
  convert (slow_deriv hε t).add (layer_deriv (ε := ε) t) using 1
  · rfl
  rw [speed, smul_eq_mul]
  simp only [model, fast]
  field_simp
  ring

private def projection : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private theorem perturb_bound {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖model.fast t (slow ε t) (fast ε t) ε - model.fast t (slow ε t) (fast ε t) 0‖ ≤ ε * 2 := by
    have hd : model.fast t (slow ε t) (fast ε t) ε - model.fast t (slow ε t) (fast ε t) 0 =
        ε * (1 + layer ε t) := by simp [model, fast]
    rw [hd, norm_mul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left (speed_bound hε ht.1) hε.le

private def certificate (ε : ℝ) (hε : 0 < ε) :
    FastLyapunovCertificate model (slow ε) (fast ε) 1 ε where
  lower := 1
  upper := 1
  decay := 2
  lower_pos := zero_lt_one
  upper_pos := zero_lt_one
  decay_pos := by norm_num
  slowEnergyDrift := 0
  fastEnergyGradient := 2
  fastParameterLipschitz := 2
  equilibriumSpeed := 2
  energy := fun p ↦ ‖p.2.2‖ ^ 2
  energyDerivative := fun p ↦ 2 • (innerSL ℝ p.2.2).comp projection
  equilibriumDerivative := fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ
  energy_hasFDerivAt := fun t _ ↦
    (projection.hasFDerivAt (x := (t, slow ε t, model.fastError (slow ε) (fast ε) t))).norm_sq
  equilibrium_hasFDerivAt := fun _ _ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  sandwich := fun _ _ ↦ by simp
  frozen_dissipation := fun t _ ↦ by
    let e := model.fastError (slow ε) (fast ε) t
    have he : model.fast t (slow ε t) (fast ε t) 0 = -e := by
      simp [e, Model.fastError, model]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul]
    change 2 * ⟪e, model.fast t (slow ε t) (fast ε t) 0⟫ ≤ -2 * ‖e‖ ^ 2
    rw [he, inner_neg_right, real_inner_self_eq_norm_sq]
    exact le_of_eq (by ring)
  slow_energy_drift := fun _ _ ↦ by simp [projection]
  fast_energy_gradient := fun t _ v ↦ by
    let e := model.fastError (slow ε) (fast ε) t
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul]
    change 2 * ⟪e, v⟫ ≤ 2 * ‖e‖ * ‖v‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm e v) (by norm_num)
  fast_parameter_bound := perturb_bound hε
  equilibrium_speed_bound := fun t ht ↦ by
    rw [speed]
    exact speed_bound hε ht.1

/-- A single pair of error constants controls every positive ε up to one half.
The fast estimate holds throughout the nonempty interval [1/2, 1]. -/
theorem uniform_tracking :
    ∃ cs cf : ℝ, 0 ≤ cs ∧ 0 ≤ cf ∧
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), slow ε 0 = 0 ∧ fast ε 0 = 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖slow ε t - t‖ ≤ ε * cs) ∧
        ∀ t ∈ Icc (1 / 2 : ℝ) 1, ‖fast ε t - t‖ ≤ ε * cf := by
  obtain ⟨cs, cf, hs, hf, hall⟩ := coupled_tracking_uniform_family
    (S := model) (x := slow) (z := fast) (xr := id) (T := 1) (εmax := 1 / 2)
    (δ := 1 / 2) (rate := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun ε hε ↦ certificate ε hε.1)
    (fun ε hε ↦ by norm_num [certificate])
    (fun _ hε t _ ↦ slow_deriv hε.1 t)
    (fun _ hε t _ ↦ fast_deriv hε.1 t)
    (fun t _ ↦ by simpa [Model.reducedField, model] using hasDerivAt_id t)
    0 1 0 1 0 1 8
    (fun _ _ ↦ by simp [Model.reducedField, model])
    (fun _ _ ↦ LipschitzWith.id)
    (fun ε _ t _ ↦ by simp [model, Model.reducedField, Model.fastError])
    (fun _ _ ↦ by simp [slow, layer])
    (fun _ _ ↦ by
      norm_num [FastLyapunovCertificate.initialLayer, certificate, mismatch, layer])
    (fun _ _ ↦ by norm_num [FastLyapunovCertificate.rate, certificate])
    (fun _ _ ↦ by
      norm_num [FastLyapunovCertificate.bias, FastLyapunovCertificate.rate, certificate])
  refine ⟨cs, cf, hs, hf, fun ε hε ↦ ?_⟩
  exact ⟨by simp [slow, layer], by simp [fast, slow, layer], hall ε hε⟩

#print axioms uniform_tracking

/-- The fast equation in equilibrium coordinates is dy/dτ = -y. -/
def frozen : FrozenFlow model where
  domain := univ
  isOpen := isOpen_univ
  flow p s := Real.exp (-s) * p.2.2
  D _ s := Real.exp (-s) • projection
  K := 1
  rate := 1
  L := 1
  B := 1
  K_pos := zero_lt_one
  rate_pos := zero_lt_one
  L_nonneg := zero_le_one
  B_nonneg := zero_le_one
  initial := by simp
  ode := fun p _ s _ ↦ by
    convert ((hasDerivAt_id' s).neg.exp.mul_const p.2.2) using 1
    simp [Model.frozen, model]
  shift := fun p _ s _ h _ ↦ by rw [neg_add, Real.exp_add]; ring
  stable := fun p _ s _ ↦ by simp [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  field_bound := fun p _ ↦ by simp [Model.frozen, model]
  continuous := fun _ _ ↦ by fun_prop
  continuous_D := fun _ _ ↦ by fun_prop
  smooth := fun p _ s _ ↦ (projection.hasFDerivAt (x := p)).const_smul (Real.exp (-s))
  sensitivity := fun _ _ s hs ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))).trans ?_
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [projection, Prod.norm_def]
  slow := fun p _ s _ r x ↦ by
    change ‖Real.exp (-s) * (0 : ℝ)‖ ≤ _
    rw [mul_zero, norm_zero]
    positivity

/-- Only graph, speed and perturbation data are supplied along the actual path.
All energy estimates are produced by the finite-integral construction. -/
def constructed {ε : ℝ} (hε : 0 < ε) :
    FastLyapunovCertificate model (slow ε) (fast ε) 1 ε :=
  frozen.certificate (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt) 2 2 2
    (fun t ht ↦ by
      rw [speed, Prod.norm_def]
      exact max_le (by norm_num) (speed_bound hε ht.1))
    (perturb_bound hε)
    (fun t ht ↦ by
      rw [speed]
      change ‖fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, slow ε t) _‖ ≤ _
      rw [(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv]
      exact speed_bound hε ht.1)

theorem constructed_tracking {ε t : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 96))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let B := constructed hε.1
    ‖layer ε t‖ ≤ fastBound (B.rate / ε) (ε * B.bias) B.initialLayer t := by
  intro B
  rw [← mismatch]
  apply B.fast_tracking hε.1 _ (fun s _ ↦ slow_deriv hε.1 s) (fun s _ ↦ fast_deriv hε.1 s) ht
  change 2 * ε * (frozen.factor * (2 : ℝ)) ≤ 1
  norm_num [FrozenFlow.factor, FrozenFlow.weight, FrozenFlow.horizon, frozen]
  linarith [hε.2]

end SlowFastFamily

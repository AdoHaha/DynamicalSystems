/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Stability.SlowFastReduction
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A bidirectionally coupled slow–fast regression

The full system is x' = z and ε z' = 2x - z on a real Hilbert space.
For ε = 1 the initial data x(0) = z(0) yield the full solution exp(t) • x(0)
and the reduced solution exp(2t) • x(0).
-/

open Set SlowFast
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def system : Model E E where
  slow := fun _ _ z _ ↦ z
  fast := fun _ x z _ ↦ (2 : ℝ) • x - z
  equilibrium := fun p ↦ (2 : ℝ) • p.2
  equilibrium_root := fun _ _ ↦ sub_self _

private def full (q : E) (t : ℝ) : E := Real.exp t • q

private def reduced (q : E) (t : ℝ) : E := Real.exp (2 * t) • q

private theorem full_deriv (q : E) (t : ℝ) : HasDerivAt (full q) (full q t) t :=
  (Real.hasDerivAt_exp t).smul_const q

private def fastProjection : (ℝ × E × E) →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))

private def certificate (q : E) : FastLyapunovCertificate system (full q) (full q) 1 1 where
  lower := 1
  upper := 1
  decay := 2
  lower_pos := zero_lt_one
  upper_pos := zero_lt_one
  decay_pos := by norm_num
  slowEnergyDrift := 0
  fastEnergyGradient := 2
  fastParameterLipschitz := 0
  equilibriumSpeed := ⟨2 * Real.exp 1 * ‖q‖, by positivity⟩
  energy := fun p ↦ ‖p.2.2‖ ^ 2
  energyDerivative := fun p ↦ 2 • (innerSL ℝ p.2.2).comp fastProjection
  equilibriumDerivative := fun _ ↦ 2 • ContinuousLinearMap.snd ℝ ℝ E
  energy_hasFDerivAt := fun t _ ↦ by
    change HasFDerivAt (fun p ↦ ‖fastProjection p‖ ^ 2) _ _
    exact (fastProjection.hasFDerivAt (x := (t, full q t, system.fastError (full q) (full q) t))
      ).norm_sq
  equilibrium_hasFDerivAt := fun _ _ ↦
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.const_smul (2 : ℝ)
  sandwich := fun t _ ↦ by simp
  frozen_dissipation := fun t _ ↦ by
    let e := system.fastError (full q) (full q) t
    have he : (2 : ℝ) • full q t - full q t = -e := by
      simp [e, Model.fastError, system]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul]
    change 2 * ⟪e, (2 : ℝ) • full q t - full q t⟫ ≤ -2 * ‖e‖ ^ 2
    rw [he, inner_neg_right, real_inner_self_eq_norm_sq]
    nlinarith
  slow_energy_drift := fun _ _ ↦ by
    simp [fastProjection]
  fast_energy_gradient := fun t _ v ↦ by
    let e := system.fastError (full q) (full q) t
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul]
    change 2 * ⟪e, v⟫ ≤ 2 * ‖e‖ * ‖v‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm e v) (by norm_num)
  fast_parameter_bound := fun _ _ ↦ by simp [system]
  equilibrium_speed_bound := fun t ht ↦ by
    change ‖(2 : ℝ) • (Real.exp t • q)‖ ≤ 2 * Real.exp 1 * ‖q‖
    rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht.2) (by norm_num)) (norm_nonneg _)

private theorem scale_lipschitz : LipschitzWith 2 (fun p : E ↦ (2 : ℝ) • p) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [dist_eq_norm, ← smul_sub, norm_smul]

/-- The general theorem applies to genuinely coupled dynamics with a distinct evolving
slow reference and an initial fast mismatch, in arbitrary real Hilbert dimension. -/
theorem coupledSlowFast_regression (q : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖full q t - (2 : ℝ) • full q t‖ ≤
      ‖q‖ * Real.exp (-(1 / 2) * t) + 4 * Real.exp 1 * ‖q‖ ∧
      ‖full q t - reduced q t‖ ≤
        Real.exp (2 * t) * (2 * ‖q‖ + 4 * Real.exp 1 * ‖q‖ * t) := by
  let B := certificate q
  have hr (s : ℝ) : HasDerivAt (reduced q) (system.reducedField s (reduced q s)) s := by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul 2).exp
    change HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t) • q) ((2 : ℝ) • Real.exp (2 * s) • q) s
    simpa [mul_smul] using he.smul_const q
  have hfull (s : ℝ) :
      HasDerivAt (full q) ((1 : ℝ)⁻¹ • system.fast s (full q s) (full q s) 1) s := by
    simpa [system, two_smul] using full_deriv q s
  have hslow (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) :
      ‖system.slow s (full q s) (full q s) 1 - system.reducedField s (full q s)‖ ≤
        1 * ‖system.fastError (full q) (full q) s‖ + 1 * 0 := by
    simp [system, Model.reducedField, Model.fastError]
  have h := coupled_tracking B zero_lt_one (by norm_num [B, certificate])
    (fun s _ ↦ full_deriv q s) (fun s _ ↦ hfull s) (fun s _ ↦ hr s) 2 1 0 2
    (fun _ _ ↦ scale_lipschitz) (fun _ _ ↦ scale_lipschitz)
    (fun s hs ↦ by simpa using hslow s hs) ht
  have hrate : B.rate = 1 / 2 := by norm_num [B, FastLyapunovCertificate.rate, certificate]
  have hinit : B.initialLayer = ‖q‖ := by
    simp [B, FastLyapunovCertificate.initialLayer, certificate, Model.fastError, system,
      full, two_smul]
  have hb : B.bias = 4 * Real.exp 1 * ‖q‖ := by
    norm_num [B, FastLyapunovCertificate.bias, FastLyapunovCertificate.rate, certificate,
      NNReal.coe_mk]
    change (2 * Real.exp 1 * ‖q‖) / (1 / 2) = _
    ring
  have h0 : full q 0 = reduced q 0 := by simp [full, reduced]
  constructor
  · have hfast := h.1
    rw [hrate, hinit, hb] at hfast
    simpa [Model.fastError, system, fastBound] using hfast
  · simpa [slowBound, hrate, hinit, hb, h0, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using h.2.1

#print axioms SlowFast.FastLyapunovCertificate.fast_tracking
#print axioms SlowFast.coupled_tracking_uniform
#print axioms SlowFast.coupled_tracking_uniform_family
#print axioms SlowFast.Model.exists_global_trajectories
#print axioms coupledSlowFast_regression

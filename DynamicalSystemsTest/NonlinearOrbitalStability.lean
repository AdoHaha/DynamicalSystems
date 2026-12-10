/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Stability.NonlinearOrbitalStability
import DynamicalSystems.Mathlib.Analysis.ODE.GlobalExistenceContinuation
import DynamicalSystems.Mathlib.Analysis.ODE.Duhamel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Filter Set Function
open scoped Topology ContDiff NNReal

noncomputable section

private abbrev E := ℝ × ℝ

private def rot : E →L[ℝ] E :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

private def qnorm (x : E) : ℝ := x.1 ^ 2 + x.2 ^ 2
private def damp (x : E) : ℝ := (qnorm x - 1) / (1 + qnorm x)
private def field (x : E) : E := rot x - damp x • x

private theorem smooth_field : ContDiff ℝ 1 field := by
  have hq : ContDiff ℝ 1 qnorm := by unfold qnorm; fun_prop
  have hd : ContDiff ℝ 1 damp :=
    (hq.sub contDiff_const).div (contDiff_const.add hq) fun x ↦ by unfold qnorm; positivity
  exact rot.contDiff.sub (hd.smul contDiff_id)

private theorem complete_field : IsCompleteVectorField (fun _ ↦ field) := by
  apply smooth_field.locallyLipschitz.uniformlyLocallyLipschitz.isCompleteVectorField_of_bound
    (C := 2) (C' := 0) (smooth_field.continuous.comp continuous_snd)
  intro t x
  have hd : ‖damp x‖ ≤ 1 := by
    rw [damp, Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ 1 + qnorm x by unfold qnorm; positivity),
      div_le_iff₀ (by unfold qnorm; positivity), one_mul, abs_le]
    constructor <;> unfold qnorm <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have hr : ‖rot x‖ = ‖x‖ := by simp [rot, Prod.norm_def, max_comm]
  calc
    ‖field x‖ ≤ ‖rot x‖ + ‖damp x • x‖ := norm_sub_le _ _
    _ ≤ 2 * ‖x‖ := by rw [hr, norm_smul]; nlinarith [mul_le_of_le_one_left (norm_nonneg x) hd]
    _ = _ := by norm_num

private def p0 : E := (1, 0)
private def circle (t : ℝ) : E := (Real.cos t, Real.sin t)
private def period : ℝ := 2 * Real.pi
private def normal : E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem circle_0 : circle 0 = p0 := by simp [circle, p0]
private theorem circle_periodic : Periodic circle period := fun t ↦
  Prod.ext (Real.cos_periodic t) (Real.sin_periodic t)

private theorem circle_derivative (t : ℝ) : HasDerivAt circle (rot (circle t)) t := by
  change HasDerivAt (fun s : ℝ ↦ (Real.cos s, Real.sin s)) (-Real.sin t, Real.cos t) t
  exact (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)

private theorem circle_solves_field : IsIntegralCurve circle (fun _ ↦ field) := by
  intro t
  have hq : qnorm (circle t) = 1 := Real.cos_sq_add_sin_sq t
  simpa [field, damp, hq] using circle_derivative t

private theorem radial_derivative_on_circle (t : ℝ) :
    fderiv ℝ field (circle t) (circle t) = rot (circle t) - circle t := by
  let q := circle t
  let d (s : ℝ) := (s ^ 2 - 1) / (1 + s ^ 2) * s
  have hq : qnorm q = 1 := Real.cos_sq_add_sin_sq t
  have hd : HasDerivAt d 1 1 := by
    have hp := hasDerivAt_pow (x := (1 : ℝ)) 2
    convert ((hp.sub_const 1).div (hp.const_add 1) (by norm_num)).mul (hasDerivAt_id 1) using 1
    · rfl
    · norm_num [Pi.div_apply, id_eq]
  have hline (s : ℝ) : field (s • q) = s • rot q - d s • q := by
    have hsq : qnorm (s • q) = s ^ 2 := by
      calc qnorm (s • q) = s ^ 2 * qnorm q := by simp [qnorm]; ring
        _ = s ^ 2 := by rw [hq, mul_one]
    simp [field, damp, hsq, d, smul_smul]
  have h₁ : HasDerivAt (fun s : ℝ ↦ field (s • q)) (rot q - q) 1 := by
    have hp := ((hasDerivAt_id (1 : ℝ)).smul (hasDerivAt_const _ (rot q))).sub
      (hd.smul (hasDerivAt_const _ q))
    change HasDerivAt (fun s : ℝ ↦ s • rot q - d s • q) _ (1 : ℝ) at hp
    simpa only [smul_zero, one_smul, zero_add, ← hline] using hp
  have h₂ : HasDerivAt (fun s : ℝ ↦ field (s • q)) (fderiv ℝ field q q) 1 := by
    have hq' : HasDerivAt (fun s : ℝ ↦ s • q) q 1 := by
      have hp := (hasDerivAt_id (1 : ℝ)).smul (hasDerivAt_const _ q)
      change HasDerivAt (fun s : ℝ ↦ s • q) _ (1 : ℝ) at hp
      simpa only [smul_zero, one_smul, zero_add] using hp
    have hF : HasFDerivAt field (fderiv ℝ field q) ((1 : ℝ) • q) := by
      simpa only [one_smul] using (smooth_field.differentiable (by simp) q).hasFDerivAt
    exact hF.comp_hasDerivAt (1 : ℝ) hq'
  exact h₂.unique h₁

/-- The saturating radial oscillator has the unit circle as a periodic orbit.
Its radial monodromy is `exp (-2π)` and the orbital stability theorem yields
asymptotic stability for the genuine nonlinear flow. -/
theorem radial_oscillator_is_orbitally_asymptotically_stable :
    ∃ Φ : Flow ℝ E, (∀ y, IsIntegralCurve (Φ · y) (fun _ ↦ field)) ∧
      (∀ t, Φ t p0 = circle t) ∧ Poincare.IsOrbitallyAsymptoticallyStable Φ p0 := by
  let Φ := complete_field.flow smooth_field.locallyLipschitz
  have hsol (y : E) : IsIntegralCurve (Φ · y) (fun _ ↦ field) :=
    complete_field.isIntegralCurve_flow smooth_field.locallyLipschitz y
  have horbit : (Φ · p0) = circle := (hsol p0).eq_of_uniformlyLocallyLipschitz (t₀ := 0)
    smooth_field.locallyLipschitz.uniformlyLocallyLipschitz circle_solves_field
    ((Φ.map_zero_apply p0).trans circle_0.symm)
  have hper : Φ period p0 = p0 := by
    have he := circle_periodic 0
    rw [zero_add, circle_0] at he
    exact (congrFun horbit period).trans he
  let L (t : ℝ) := fderiv ℝ field (Φ t p0)
  have hT : 0 < period := by unfold period; positivity
  have hLc : Continuous L := (smooth_field.continuous_fderiv (by simp)).comp
    (Φ.continuous continuous_id continuous_const)
  have hLp : IsPeriodicOperator L period := fun t ↦ by simp only [L, Φ.map_add, hper]
  obtain ⟨X, hX, _⟩ := exists_linearPropagator_of_periodic hLc hT.ne' hLp
  let w (t : ℝ) := Real.exp (-t) • circle t
  have hw : IsIntegralCurve w (L · ·) := by
    intro t
    have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).smul
      (circle_derivative t)
    have hLw : L t (w t) = Real.exp (-t) • (rot (circle t) - circle t) := by
      change fderiv ℝ field (Φ t p0) (Real.exp (-t) • circle t) = _
      rw [show Φ t p0 = circle t from congrFun horbit t, map_smul]
      exact congrArg (Real.exp (-t) • ·) (radial_derivative_on_circle t)
    change HasDerivAt w (L t (w t)) t
    rw [hLw, smul_sub]
    change HasDerivAt w _ t at h
    simpa [Function.comp_def, mul_neg, sub_eq_add_neg, add_comm] using h
  have he := (hX.isFundamentalSolution.isIntegralCurve 0 p0).eq_of_uniformlyLocallyLipschitz
    (t₀ := 0) hLc.uniformlyLocallyLipschitz_clm hw (by simp [hX.initial_apply, w, circle_0])
  have hM : monodromyOperator X period p0 = Real.exp (-period) • p0 := by
    simpa only [monodromyOperator, w, show circle period = p0 from (congrFun horbit period).symm.trans hper] using
      congrFun he period
  have hv : field p0 = (0, 1) := by norm_num [field, rot, damp, qnorm, p0]
  have hn : normal (field p0) = 1 := by rw [hv]; rfl
  let D := Poincare.transverseOperator normal (field p0) hn (monodromyOperator X period)
  have hD : D = Real.exp (-period) • 1 := by
    apply ContinuousLinearMap.ext
    intro z
    apply Subtype.ext
    have hz : (z : E) = (z : E).1 • p0 := by
      have hy : (z : E).2 = 0 := z.property
      ext <;> simp [p0, hy]
    change (Poincare.sectionProjection normal (field p0) hn (monodromyOperator X period (z : E)) : E)
      = Real.exp (-period) • (z : E)
    have hp₀ : normal p0 = 0 := rfl
    rw [Poincare.sectionProjection_coe, hz, map_smul, hM]
    simp only [map_smul, hp₀, smul_zero, zero_smul, sub_zero]
    rw [smul_comm]
  have hpow : Tendsto (fun n : ℕ ↦ D ^ n) atTop (𝓝 0) := by
    let r := Real.exp (-period)
    have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
    rw [hD]
    have he : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr
    have hp := he.smul (tendsto_const_nhds (x := (1 : normal.ker →L[ℝ] normal.ker)))
    have hzero : (0 : ℝ) • (1 : normal.ker →L[ℝ] normal.ker) = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      simp
    rw [hzero] at hp
    change Tendsto (fun n : ℕ ↦ (r • (1 : normal.ker →L[ℝ] normal.ker)) ^ n) atTop (𝓝 0)
    have hPow (n : ℕ) : (r • (1 : normal.ker →L[ℝ] normal.ker)) ^ n = r ^ n • 1 := by
      induction n with
      | zero =>
        apply ContinuousLinearMap.ext
        intro z
        simp
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        apply ContinuousLinearMap.ext
        intro z
        change r ^ n • (r • z) = (r ^ n * r) • z
        rw [smul_smul]
    simpa only [hPow] using hp
  exact ⟨Φ, hsol, congrFun horbit,
    Poincare.isOrbitallyAsymptoticallyStable_of_transverse_power_decay Φ smooth_field hsol p0 hT
      hper hX normal hn hpow⟩

#print axioms Poincare.isOrbitallyAsymptoticallyStable_of_transverse_spectralRadius
#print axioms radial_oscillator_is_orbitally_asymptotically_stable

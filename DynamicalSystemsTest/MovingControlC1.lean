/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
For each fixed control, a time-dependent field can be smooth in state off a
single exceptional time. The measurable control (u(t)=t) can follow those
exceptions, producing a state derivative which exists but is discontinuous.
This illustrates the quantifiers in Berkovitz–Medhin Assumption 6.3.1(iii).
-/

open Filter MeasureTheory
open scoped Topology

namespace MovingControlC1Regression

private noncomputable def field (t x z : ℝ) : ℝ :=
  x ^ 2 * Real.sin (x / (x ^ 2 + (t - z) ^ 2))

private noncomputable def oscillatory (x : ℝ) : ℝ := x ^ 2 * Real.sin x⁻¹

private theorem field_diagonal (t : ℝ) : (fun x ↦ field t x t) = oscillatory := by
  funext x
  by_cases hx : x = 0
  · simp [hx, field, oscillatory]
  · simp only [field, oscillatory, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    rw [show x / x ^ 2 = x⁻¹ by field_simp [hx]]

private theorem smooth_for_fixed_control (z : ℝ) :
    ∀ᵐ t : ℝ, ContDiff ℝ 1 (fun x ↦ field t x z) := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) z] with t ht
  have hd (x : ℝ) : x ^ 2 + (t - z) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))).ne'
  exact (contDiff_id.pow 2).mul
    (Real.contDiff_sin.comp (contDiff_id.div ((contDiff_id.pow 2).add contDiff_const) hd))

private theorem field_derivative_at_zero (t z : ℝ) :
    HasDerivAt (fun x ↦ field t x z) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Tendsto (fun x : ℝ ↦ |x|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [abs_zero] using
      (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  apply squeeze_zero (fun _ ↦ abs_nonneg _) _ h
  intro x
  simp only [zero_add, field, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero, smul_eq_mul]
  have hm : x⁻¹ * (x ^ 2 * Real.sin (x / (x ^ 2 + (t - z) ^ 2))) =
      x * Real.sin (x / (x ^ 2 + (t - z) ^ 2)) := by
    by_cases hx : x = 0
    · simp [hx]
    · field_simp [hx]
  rw [hm, abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg x)

private theorem oscillatory_derivative (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt oscillatory (2 * x * Real.sin x⁻¹ - Real.cos x⁻¹) x := by
  have h₁ : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1
    · rfl
    · simp
  have h₂ : HasDerivAt (fun y : ℝ ↦ Real.sin y⁻¹)
      (Real.cos x⁻¹ * (-1 / x ^ 2)) x := by
    simpa using ((hasDerivAt_id x).inv hx).sin
  convert h₁.mul h₂ using 1
  · rfl
  · field_simp [hx]
    ring

private theorem oscillatory_not_C1 : ¬ ContDiffAt ℝ 1 oscillatory 0 := by
  intro h
  let L : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have hfc := h.continuousAt_fderiv (by norm_num)
  have hc : ContinuousAt (deriv oscillatory) 0 := by
    change ContinuousAt (fun x ↦ L (fderiv ℝ oscillatory x)) 0
    exact L.continuous.continuousAt.comp hfc
  let period (k : ℕ) := ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
  let x (k : ℕ) := (period k)⁻¹
  have hperiod (k : ℕ) : 0 < period k := by
    dsimp [period]
    positivity
  have hx (k : ℕ) : x k ≠ 0 := inv_ne_zero (hperiod k).ne'
  have htend : Tendsto x atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    have hbase := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact hbase.atTop_mul_const (by positivity)
  have hsin (k : ℕ) : Real.sin ((x k)⁻¹) = 0 := by
    rw [show (x k)⁻¹ = period k from inv_inv _]
    dsimp only [period]
    rw [show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by
      push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have hcos (k : ℕ) : Real.cos ((x k)⁻¹) = 1 := by
    rw [show (x k)⁻¹ = period k from inv_inv _]
    exact Real.cos_nat_mul_two_pi (k + 1)
  have hneg (k : ℕ) : deriv oscillatory (x k) = -1 := by
    rw [(oscillatory_derivative (x k) (hx k)).deriv, hsin k, hcos k, mul_zero, zero_sub]
  have hzero : deriv oscillatory 0 = 0 := by
    have hh := field_derivative_at_zero 0 0
    rw [field_diagonal] at hh
    exact hh.deriv
  have hlim := hc.tendsto.comp htend
  rw [hzero, show deriv oscillatory ∘ x = fun _ : ℕ ↦ (-1 : ℝ) from funext hneg] at hlim
  have hb : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 (-1)) := tendsto_const_nhds
  have he := tendsto_nhds_unique hb hlim
  norm_num at he

private theorem field_derivative_bound (t x z : ℝ) :
    DifferentiableAt ℝ (fun y ↦ field t y z) x ∧
      |deriv (fun y ↦ field t y z) x| ≤ 2 * |x| + 1 := by
  by_cases hx : x = 0
  · subst x
    exact ⟨(field_derivative_at_zero t z).differentiableAt, by
      rw [(field_derivative_at_zero t z).deriv]; norm_num⟩
  let den (y : ℝ) := y ^ 2 + (t - z) ^ 2
  have hden : 0 < den x := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have h₁ : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1
    · rfl
    · simp
  have hd : HasDerivAt den (2 * x) x := h₁.add_const _
  have hθ : HasDerivAt (fun y ↦ y / den y)
      (((t - z)^2 - x^2) / (den x)^2) x := by
    convert (hasDerivAt_id x).div hd hden.ne' using 1
    · rfl
    · congr 1
      dsimp [den]
      ring
  have hf := h₁.mul hθ.sin
  change HasDerivAt (fun y ↦ field t y z)
    (2 * x * Real.sin (x / den x) +
      x ^ 2 * (Real.cos (x / den x) * (((t - z)^2 - x^2) / (den x)^2))) x at hf
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.deriv]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg x))
  · have hnum : |(t - z) ^ 2 - x ^ 2| ≤ den x := by
      dsimp [den]
      exact abs_le.mpr ⟨by linarith [sq_nonneg (t - z)], by linarith [sq_nonneg x]⟩
    have hxx : x ^ 2 ≤ den x := le_add_of_nonneg_right (sq_nonneg _)
    have hdiv : |(t - z)^2 - x^2| / (den x)^2 ≤ (den x)⁻¹ := by
      apply (div_le_iff₀ (sq_pos_of_pos hden)).2
      rwa [show (den x)⁻¹ * (den x) ^ 2 = den x by field_simp [hden.ne']]
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (sq_nonneg x),
      abs_of_nonneg (sq_nonneg (den x))]
    calc
      _ ≤ x ^ 2 * (1 * (den x)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.abs_cos_le_one _) hdiv (div_nonneg (abs_nonneg _) (sq_nonneg _))
            zero_le_one) (sq_nonneg _)
      _ ≤ _ := by
        rw [one_mul, ← div_eq_mul_inv]
        exact (div_le_one hden).2 hxx

private theorem field_norm_bound (t x z : ℝ) : |field t x z| ≤ x ^ 2 := by
  rw [field, abs_mul, abs_of_nonneg (sq_nonneg x)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (sq_nonneg _)

private theorem field_jointly_continuous :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ field q.1 q.2.1 q.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have hpow : Continuous (fun r : ℝ × ℝ × ℝ ↦ r.2.1 ^ 2) := continuous_snd.fst.pow 2
  have hd : Continuous (fun r : ℝ × ℝ × ℝ ↦ r.2.1 ^ 2 + (r.1 - r.2.2) ^ 2) :=
    hpow.add ((continuous_fst.sub continuous_snd.snd).pow 2)
  by_cases hx : q.2.1 = 0
  · change Tendsto (fun r : ℝ × ℝ × ℝ ↦ field r.1 r.2.1 r.2.2) (𝓝 q)
      (𝓝 (field q.1 q.2.1 q.2.2))
    rw [show field q.1 q.2.1 q.2.2 = 0 by simp [hx, field]]
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have ht : Tendsto (fun r : ℝ × ℝ × ℝ ↦ r.2.1 ^ 2) (𝓝 q) (𝓝 0) := by
      have hh := (hpow.continuousAt (x := q)).tendsto
      change Tendsto _ _ (𝓝 (q.2.1 ^ 2)) at hh
      simpa [hx] using hh
    exact squeeze_zero (fun r ↦ abs_nonneg _)
      (fun r ↦ field_norm_bound r.1 r.2.1 r.2.2) ht
  · have hden : q.2.1 ^ 2 + (q.1 - q.2.2) ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)).ne'
    have hθ : ContinuousAt (fun r : ℝ × ℝ × ℝ ↦ r.2.1 / (r.2.1 ^ 2 + (r.1 - r.2.2) ^ 2)) q :=
      continuous_snd.fst.continuousAt.div hd.continuousAt hden
    exact hpow.continuousAt.mul (Real.continuous_sin.continuousAt.comp hθ)

/-- The order of the almost-everywhere and fixed-control quantifiers cannot be
exchanged. Every moving diagonal state derivative exists at zero, yet none of
the corresponding state slices are (C¹) there. -/
theorem fixedControl_commonAE_C1_counterexample :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ field q.1 q.2.1 q.2.2) ∧
    (∀ z : ℝ, ∀ᵐ t : ℝ, ContDiff ℝ 1 (fun x ↦ field t x z)) ∧
    (∀ t x z, |field t x z| ≤ x ^ 2 ∧ DifferentiableAt ℝ (fun y ↦ field t y z) x ∧
      |deriv (fun y ↦ field t y z) x| ≤ 2 * |x| + 1) ∧
    Measurable (id : ℝ → ℝ) ∧
    ∀ t : ℝ, HasDerivAt (fun x ↦ field t x t) 0 0 ∧
      ¬ ContDiffAt ℝ 1 (fun x ↦ field t x t) 0 := by
  refine ⟨field_jointly_continuous, smooth_for_fixed_control,
    fun t x z ↦ ⟨field_norm_bound t x z, field_derivative_bound t x z⟩, measurable_id,
    fun t ↦ ⟨field_derivative_at_zero t t, ?_⟩⟩
  rw [field_diagonal]
  exact oscillatory_not_C1

#print axioms fixedControl_commonAE_C1_counterexample

end MovingControlC1Regression

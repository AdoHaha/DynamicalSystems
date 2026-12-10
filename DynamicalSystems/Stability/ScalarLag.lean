/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tracking by a stable scalar lag

The tracking bound separates the initial mismatch, which decays on the fast
time scale, and the error caused by the slope of the prescribed input.
-/

@[expose] public noncomputable section

open Set

namespace ScalarLag

/-- A solution of `ε z' = u - z` tracks the reduced state `u` with a decaying
initial error and an input-induced error bounded by `ε L`. -/
theorem tracking_bound {ε L t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    {z u du : ℝ → ℝ}
    (hz : ∀ s ∈ Icc 0 t, HasDerivAt z ((u s - z s) / ε) s)
    (hu : ∀ s ∈ Icc 0 t, HasDerivAt u (du s) s)
    (hdu : ∀ s ∈ Icc 0 t, |du s| ≤ L) :
    |z t - u t| ≤ Real.exp (-(t / ε)) * |z 0 - u 0| + ε * L * (1 - Real.exp (-(t / ε))) := by
  let e (s : ℝ) := Real.exp (s / ε)
  have he (s : ℝ) : HasDerivAt e (e s / ε) s := by
    simpa [e, div_eq_mul_inv] using ((hasDerivAt_id s).div_const ε).exp
  have he₀ : e 0 = 1 := by simp [e]
  have hf (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun r ↦ e r * (z r - u r)) (-(e s * du s)) s := by
    convert (he s).mul ((hz s hs).sub (hu s hs)) using 1
    simp only [Pi.sub_apply]
    field_simp; ring
  have hsign (sgn : ℝ) (hsgn : |sgn| = 1) :
      sgn * (e t * (z t - u t)) ≤ sgn * (z 0 - u 0) + ε * L * (e t - 1) := by
    let F (s : ℝ) := ε * L * (e s - 1) - sgn * (e s * (z s - u s))
    have hF (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt F (e s * (L + sgn * du s)) s := by
      convert ((he s).sub_const 1 |>.const_mul (ε * L)).sub ((hf s hs).const_mul sgn) using 1
      field_simp; ring
    have hmono : MonotoneOn F (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs ↦ (hF s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hF s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      intro s hs
      have hs' := interior_subset hs
      rw [(hF s hs').deriv]
      apply mul_nonneg (Real.exp_nonneg _)
      have habs : |sgn * du s| ≤ L := by simpa [abs_mul, hsgn] using hdu s hs'
      linarith [(abs_le.mp habs).1]
    have h := hmono (by simp [ht] : 0 ∈ Icc 0 t) (by simp [ht] : t ∈ Icc 0 t) ht
    simp only [F, he₀, sub_self, mul_zero, one_mul, zero_sub] at h
    linarith
  have hbound : |e t * (z t - u t)| ≤ |z 0 - u 0| + ε * L * (e t - 1) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := hsign (-1) (by norm_num)
      simp only [neg_one_mul] at h
      linarith [neg_le_abs (z 0 - u 0)]
    · have h := hsign 1 (by norm_num)
      simp only [one_mul] at h
      linarith [le_abs_self (z 0 - u 0)]
  have het : 0 < e t := Real.exp_pos _
  rw [abs_mul, abs_of_pos het] at hbound
  have hprod : Real.exp (-(t / ε)) * e t = 1 := by
    rw [show e t = Real.exp (t / ε) from rfl, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hprod' : (e t - 1) * Real.exp (-(t / ε)) = 1 - Real.exp (-(t / ε)) := by
    rw [sub_mul, one_mul, mul_comm (e t), hprod]
  convert mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg (-(t / ε))) using 1
  · rw [← mul_assoc, hprod, one_mul]
  · rw [mul_add, mul_comm (Real.exp (-(t / ε))) (ε * L * (e t - 1))]
    rw [mul_assoc (ε * L), hprod']

/-- Exact scalar response to the affine input `offset + slope * t`. -/
def rampResponse (ε offset slope initial t : ℝ) : ℝ :=
  offset + slope * t - ε * slope + (initial - offset + ε * slope) * Real.exp (-(t / ε))

theorem rampResponse_initial (ε offset slope initial : ℝ) :
    rampResponse ε offset slope initial 0 = initial := by
  simp [rampResponse]

theorem hasDerivAt_rampResponse {ε : ℝ} (hε : 0 < ε) (offset slope initial t : ℝ) :
    HasDerivAt (rampResponse ε offset slope initial)
      ((offset + slope * t - rampResponse ε offset slope initial t) / ε) t := by
  have he := (((hasDerivAt_id t).div_const ε).neg.exp).const_mul (initial - offset + ε * slope)
  have hu := ((hasDerivAt_id t).const_mul slope).const_add offset
  convert (hu.sub_const (ε * slope)).add he using 1
  · funext s
    simp only [rampResponse, Pi.add_apply, Pi.neg_apply, id_eq]
  · simp only [rampResponse, Pi.neg_apply, id_eq, mul_one]
    field_simp; ring

end ScalarLag

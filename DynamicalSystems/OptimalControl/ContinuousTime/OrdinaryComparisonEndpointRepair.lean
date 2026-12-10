/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.EndpointRepair

/-!
# First-order endpoint repair for ordinary comparisons

A continuous parameter family of ordinary comparisons approximates a relaxed
family on slices whose correction radius is proportional to the radial scale.
Brouwer's theorem finds an exactly feasible ordinary comparison on each
sufficiently small slice while preserving the radial first variation.
-/

open Set Filter Asymptotics ContinuousLinearMap
open scoped Topology

namespace OptimalControl

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Repair the endpoint of a uniformly approximable radial comparison. The
ordinary comparison may depend on the scale and the requested error. The
linear radial variation is tangent to the endpoint equality, while the
linear correction spans the endpoint space. -/
theorem exists_ordinary_comparison_firstOrder_of_uniformApprox
    {z : ℝ × E → Z} {Dz : (ℝ × E) →L[ℝ] Z} {d : Z} {R : E →L[ℝ] Z}
    (hz : HasFDerivAt z Dz 0) (hDz : ∀ s y, Dz (s, y) = s • d + R y)
    {H : Z → E} {DH : Z →L[ℝ] E} (hH : HasFDerivAt H DH (z 0))
    (hHcont : ∃ ρ > 0, ContinuousOn H (Metric.ball (z 0) ρ))
    (hHd : DH d = 0) (hHR : DH.comp R = .id ℝ E)
    {S : Set Z} {r : ℝ} (hr : 0 < r)
    (hApprox : ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ x : E → Z,
      ContinuousOn x (Metric.closedBall 0 (r * s)) ∧ MapsTo x (Metric.closedBall 0 (r * s)) S ∧
      ∀ y ∈ Metric.closedBall 0 (r * s), ‖x y - z (s, y)‖ ≤ η * s) :
    ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∃ x ∈ S, H x = H (z 0) ∧ ‖x - z 0 - s • d‖ ≤ ε * s := by
  intro ε hε
  let δ := min r (min 1 (ε / (2 * (‖R‖ + 1))))
  have hδ : 0 < δ := lt_min hr (lt_min zero_lt_one (div_pos hε (by positivity)))
  have hδr : δ ≤ r := min_le_left _ _
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδR : ‖R‖ * δ ≤ ε / 2 := by
    have hb : δ ≤ ε / (2 * (‖R‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hb' := (le_div_iff₀ (by positivity : 0 < 2 * (‖R‖ + 1))).mp hb
    nlinarith only [hb', hδ.le]
  let η := min 1 (min (ε / 4) (δ / (8 * (‖DH‖ + 1))))
  have hη : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (div_pos hδ (by positivity)))
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : 2 * η ≤ ε / 2 := by
    have hb : η ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hηδ : ‖DH‖ * (2 * η) ≤ δ / 4 := by
    have hb : η ≤ δ / (8 * (‖DH‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hb' := (le_div_iff₀ (by positivity : 0 < 8 * (‖DH‖ + 1))).mp hb
    nlinarith only [hb', hη.le]
  let M := ‖d‖ + ‖R‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hβ : 0 < δ / (4 * M) := div_pos hδ (by positivity)
  obtain ⟨ρ, hρ, hcont⟩ := hHcont
  obtain ⟨a, ha, hza⟩ := Metric.eventually_nhds_iff_ball.mp (hz.isLittleO.bound hη)
  obtain ⟨b, hb, hHb⟩ := Metric.eventually_nhds_iff_ball.mp (hH.isLittleO.bound hβ)
  have hs_bound : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < min a (min b ρ / M) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min ha (div_pos (lt_min hb hρ) hM)))
  filter_upwards [hApprox η hη, self_mem_nhdsWithin, hs_bound] with s hExists hs hslt
  have hs₀ : 0 < s := hs
  have hsa : s < a := hslt.trans_le (min_le_left _ _)
  have hsb : M * s < min b ρ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM).mp (hslt.trans_le (min_le_right _ _))
  obtain ⟨x, hxc, hxS, hxapprox⟩ := hExists
  let B := Metric.closedBall (0 : E) (δ * s)
  have hlarge : B ⊆ Metric.closedBall 0 (r * s) :=
    Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hδr hs₀.le)
  have hpath (y : E) (hy : y ∈ B) : ‖x y - z 0 - (s • d + R y)‖ ≤ 2 * η * s := by
    have hy' : ‖y‖ ≤ δ * s := mem_closedBall_zero_iff.mp hy
    have hyₛ : ‖y‖ ≤ s := hy'.trans (mul_le_of_le_one_left hs₀.le hδ₁)
    have hp : ‖(s, y)‖ ≤ s := by
      rw [Prod.norm_def, Real.norm_of_nonneg hs₀.le]
      exact max_le le_rfl hyₛ
    have hpball : (s, y) ∈ Metric.ball (0 : ℝ × E) a := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hp.trans_lt hsa
    have hzrem := hza (s, y) hpball
    rw [sub_zero, hDz] at hzrem
    rw [show x y - z 0 - (s • d + R y) =
      (x y - z (s, y)) + (z (s, y) - z 0 - (s • d + R y)) by abel]
    refine (norm_add_le _ _).trans ((add_le_add (hxapprox y (hlarge hy))
      (hzrem.trans (mul_le_mul_of_nonneg_left hp hη.le))).trans_eq ?_)
    ring
  have hR (y : E) (hy : y ∈ B) : ‖R y‖ ≤ ‖R‖ * (δ * s) :=
    (R.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (norm_nonneg _))
  have hnorm (y : E) (hy : y ∈ B) : ‖x y - z 0‖ ≤ M * s := by
    have hy' : ‖y‖ ≤ s := (mem_closedBall_zero_iff.mp hy).trans
      (mul_le_of_le_one_left hs₀.le hδ₁)
    have hDy : ‖s • d + R y‖ ≤ s * ‖d‖ + ‖R‖ * s := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_of_nonneg hs₀.le]
      exact add_le_add le_rfl
        ((R.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy' (norm_nonneg _)))
    have hrem : 2 * η * s ≤ 2 * s := by
      exact mul_le_mul_of_nonneg_right (by linarith) hs₀.le
    rw [show x y - z 0 = (x y - z 0 - (s • d + R y)) + (s • d + R y) by abel]
    refine (norm_add_le _ _).trans ((add_le_add ((hpath y hy).trans hrem) hDy).trans_eq ?_)
    dsimp [M]
    ring
  have hnear (y : E) (hy : y ∈ B) : x y ∈ Metric.ball (z 0) (min b ρ) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hnorm y hy).trans_lt hsb
  let G (y : E) := H (x y)
  have hGc : ContinuousOn G B := hcont.comp (hxc.mono hlarge)
    (fun y hy ↦ Metric.ball_subset_ball (min_le_right _ _) (hnear y hy))
  have hres (y : E) (hy : y ∈ B) : ‖y - (G y - H (z 0))‖ ≤ δ * s := by
    have hlin : DH (s • d + R y) = y := by
      rw [map_add, map_smul, hHd, smul_zero, zero_add]
      exact congrArg (fun L : E →L[ℝ] E ↦ L y) hHR
    have hh := hHb (x y) (Metric.ball_subset_ball (min_le_left _ _) (hnear y hy))
    have hh₁ : ‖H (x y) - H (z 0) - DH (x y - z 0)‖ ≤ (δ / (4 * M)) * (M * s) :=
      hh.trans (mul_le_mul_of_nonneg_left (hnorm y hy) hβ.le)
    have hh₂ : ‖DH (x y - z 0 - (s • d + R y))‖ ≤ ‖DH‖ * (2 * η * s) :=
      (DH.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hpath y hy) (norm_nonneg _))
    change ‖y - (H (x y) - H (z 0))‖ ≤ _
    rw [norm_sub_rev, show H (x y) - H (z 0) - y =
      (H (x y) - H (z 0) - DH (x y - z 0)) + DH (x y - z 0 - (s • d + R y)) by
      rw [map_sub DH (x y - z 0) (s • d + R y), hlin]
      abel]
    apply (norm_add_le _ _).trans ((add_le_add hh₁ hh₂).trans ?_)
    rw [show δ / (4 * M) * (M * s) = (δ / 4) * s by field_simp]
    have hcoeff := mul_le_mul_of_nonneg_right hηδ hs₀.le
    nlinarith only [hcoeff, mul_nonneg hδ.le hs₀.le]
  obtain ⟨y, hy, heq⟩ := exists_endpoint_eq_of_closedBall_residual (.refl ℝ E)
    (mul_nonneg hδ.le hs₀.le) hGc hres
  refine ⟨x y, hxS (hlarge hy), heq, ?_⟩
  rw [show x y - z 0 - s • d = (x y - z 0 - (s • d + R y)) + R y by abel]
  apply (norm_add_le _ _).trans ((add_le_add (hpath y hy) (hR y hy)).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right hηε hs₀.le
  have h₂ := mul_le_mul_of_nonneg_right hδR hs₀.le
  nlinarith only [h₁, h₂]

/-- Endpoint repair when each ordinary comparison family is defined on its
own correction ball as a subtype. -/
theorem exists_ordinary_comparison_firstOrder_of_ballApprox
    {z : ℝ × E → Z} {Dz : (ℝ × E) →L[ℝ] Z} {d : Z} {R : E →L[ℝ] Z}
    (hz : HasFDerivAt z Dz 0) (hDz : ∀ s y, Dz (s, y) = s • d + R y)
    {H : Z → E} {DH : Z →L[ℝ] E} (hH : HasFDerivAt H DH (z 0))
    (hHcont : ∃ ρ > 0, ContinuousOn H (Metric.ball (z 0) ρ))
    (hHd : DH d = 0) (hHR : DH.comp R = .id ℝ E)
    {S : Set Z} {r : ℝ} (hr : 0 < r)
    (hApprox : ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∃ x : Metric.closedBall (0 : E) (r * s) → Z, Continuous x ∧
        ∀ y, x y ∈ S ∧ ‖x y - z (s, y)‖ ≤ η * s) :
    ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∃ x ∈ S, H x = H (z 0) ∧ ‖x - z 0 - s • d‖ ≤ ε * s := by
  classical
  apply exists_ordinary_comparison_firstOrder_of_uniformApprox hz hDz hH hHcont hHd hHR hr
  intro η hη
  filter_upwards [hApprox η hη] with s h
  obtain ⟨x, hxc, hxs⟩ := h
  let B := Metric.closedBall (0 : E) (r * s)
  let g (y : E) := if hy : y ∈ B then x ⟨y, hy⟩ else z 0
  have hg (y : E) (hy : y ∈ B) : g y = x ⟨y, hy⟩ := dite_eq_left hy
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact hxc.congr fun y ↦ (hg y y.property).symm
  · rw [hg y hy]
    exact (hxs ⟨y, hy⟩).1
  · rw [hg y hy]
    exact (hxs ⟨y, hy⟩).2

end OptimalControl

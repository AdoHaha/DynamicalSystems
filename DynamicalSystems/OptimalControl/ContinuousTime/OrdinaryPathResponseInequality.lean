/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.NonlinearPathConstraintNormality

/-! First-order optimality from feasible ordinary path approximations. -/

open Set Filter
open scoped Topology

namespace OptimalControl

variable {X Y Ω : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace Ω] [CompactSpace Ω]

private theorem approximation_residual {F : X → Y} {D : X →L[ℝ] Y}
    {x z d : X} {s η ε : ℝ}
    (hF : ‖F z - F x - D (z - x)‖ ≤ η * ‖z - x‖)
    (hz : ‖z - x - s • d‖ ≤ ε * s) :
    ‖F z - F x - s • D d‖ ≤ η * ‖z - x‖ + ‖D‖ * (ε * s) := by
  have he : F z - F x - s • D d = (F z - F x - D (z - x)) + D (z - x - s • d) := by
    rw [map_sub D (z - x), map_smul]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hF
    ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))))

set_option maxHeartbeats 550000 in
-- Bound the cost and every indexed state readout by their uniform linearization errors.
/-- Ordinary, endpoint-feasible comparisons that approximate a strictly inward
first variation to arbitrary first-order accuracy suffice for the directional
cost inequality. The approximations may be chosen independently at each
small positive parameter. -/
theorem costDerivative_nonneg_of_uniformInward_ordinaryApproximations
    {J : X → ℝ} {DJ : X →L[ℝ] ℝ} {G : X → C(Ω, ℝ)} {DG : X →L[ℝ] C(Ω, ℝ)}
    {x d : X} {S : Set X}
    (hJ : HasFDerivAt J DJ x) (hG : HasFDerivAt G DG x)
    (hg : G x ≤ 0) (hopt : IsLocalMinOn J {z | z ∈ S ∧ G z ≤ 0} x)
    {δ : ℝ} (hδ : 0 < δ) (hslack : ∀ t, G x t + DG d t ≤ -δ)
    (happrox : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0,
      ∃ z ∈ S, ‖z - x - s • d‖ ≤ ε * s) :
    0 ≤ DJ d := by
  by_contra! hneg
  let c := min δ (-DJ d)
  let B := ‖d‖ + 1
  let L := ‖DJ‖ + ‖DG‖ + 1
  have hc : 0 < c := lt_min hδ (neg_pos.mpr hneg)
  have hB : 0 < B := by dsimp [B]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  let ε := min 1 (c / (4 * L))
  let η := c / (4 * B)
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hc (by positivity))
  have hη : 0 < η := div_pos hc (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεL : L * ε ≤ c / 4 := by
    calc
      L * ε ≤ L * (c / (4 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
      _ = c / 4 := by field_simp
  have hηB : η * B = c / 4 := by dsimp [η]; field_simp
  have hDJL : ‖DJ‖ ≤ L := by dsimp [L]; linarith [norm_nonneg DG]
  have hDGL : ‖DG‖ ≤ L := by dsimp [L]; linarith [norm_nonneg DJ]
  have hevent : ∀ᶠ z in 𝓝 x,
      (‖J z - J x - DJ (z - x)‖ ≤ η * ‖z - x‖) ∧
      (‖G z - G x - DG (z - x)‖ ≤ η * ‖z - x‖) ∧
      (z ∈ S → G z ≤ 0 → J x ≤ J z) := by
    refine (hJ.isLittleO.bound hη).and ((hG.isLittleO.bound hη).and ?_)
    exact (eventually_nhdsWithin_iff.mp hopt).mono fun z hz hs hgs ↦ hz ⟨hs, hgs⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hevent
  have hs₀ : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, (0 : ℝ) < s := self_mem_nhdsWithin
  have hs₁ : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, s < min 1 (r / B) :=
    (eventually_lt_nhds (lt_min zero_lt_one (div_pos hr hB))).filter_mono nhdsWithin_le_nhds
  have hh := hs₀.and (hs₁.and (happrox ε hε))
  have : (𝓝[Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨s, hs, hslt, z, hzS, hz⟩ := hh.exists
  have hdist : ‖z - x‖ ≤ s * B := by
    calc
      ‖z - x‖ = ‖(z - x - s • d) + s • d‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x - s • d‖ + ‖s • d‖ := norm_add_le _ _
      _ ≤ s * B := by
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        dsimp [B]
        linarith [mul_le_mul_of_nonneg_right hε₁ hs.le]
  have hnear : z ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hdist.trans_lt ((lt_div_iff₀ hB).mp (hslt.trans_le (min_le_right _ _)))
  obtain ⟨hJr, hGr, hmin⟩ := hball z hnear
  have herr {D : ℝ} (hDL : D ≤ L) :
      η * ‖z - x‖ + D * (ε * s) ≤ (c / 2) * s := by
    calc
      _ ≤ η * (s * B) + L * (ε * s) := add_le_add
        (mul_le_mul_of_nonneg_left hdist hη.le)
        (mul_le_mul_of_nonneg_right hDL (mul_nonneg hε.le hs.le))
      _ = (η * B + L * ε) * s := by ring
      _ ≤ (c / 2) * s := by
        rw [hηB]
        exact mul_le_mul_of_nonneg_right (by linarith only [hεL]) hs.le
  have hJerr := (approximation_residual hJr hz).trans (herr hDJL)
  have hGerr := (approximation_residual hGr hz).trans (herr hDGL)
  have hfeas : G z ≤ 0 := by
    intro t
    change G z t ≤ 0
    have ht := (ContinuousMap.norm_coe_le_norm (G z - G x - s • DG d) t).trans hGerr
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Real.norm_eq_abs] at ht
    have h₁ := mul_le_mul_of_nonneg_left (hslack t) hs.le
    have h₂ := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hslt.trans_le (min_le_left _ _)).le) (hg t)
    change (1 - s) * G x t ≤ 0 at h₂
    have h₃ : c * s ≤ δ * s := mul_le_mul_of_nonneg_right (min_le_left δ (-DJ d)) hs.le
    linarith only [(abs_le.mp ht).2, h₁, h₂, h₃, mul_pos hc hs]
  have hcost := hmin hzS hfeas
  have hJupper : J z - J x - s * DJ d ≤ (c / 2) * s := by
    rw [Real.norm_eq_abs, smul_eq_mul] at hJerr
    exact (abs_le.mp hJerr).2
  have hcJ : c * s ≤ -DJ d * s :=
    mul_le_mul_of_nonneg_right (min_le_right δ (-DJ d)) hs.le
  linarith only [hcost, hJupper, hcJ, mul_pos hc hs]

end OptimalControl

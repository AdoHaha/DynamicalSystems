/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryDwellComparisons

/-! One-sided state-constraint comparisons at ordinary local optima. -/

public noncomputable section

open Set Filter MeasureTheory
open scoped Interval Topology

namespace OptimalControl

variable {ι E Ω Y : Type*} [Fintype ι] [Nonempty ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace Ω] [CompactSpace Ω] {T : ℝ}

/-- A uniformly inward one-sided simplex comparison yields the ordinary
first-order cost inequality for constant finite velocities. Dwell controls
realize the terminal state exactly, so the comparisons preserve any equality
imposed on that state. -/
theorem terminalCostDerivative_nonneg_of_uniformInward_dwell_curve
    (F : ι → E) (hT : 0 ≤ T) (x₀ : E)
    (γ : C(Icc 0 T, E)) (G : C(Icc 0 T, E) → C(Ω, ℝ))
    (hG : Continuous G) (DG : C(Icc 0 T, E) →L[ℝ] C(Ω, ℝ))
    (hDG : HasFDerivAt G DG γ) (hfeas : G γ ≤ 0)
    (J : E → ℝ) (H : E → Y) (J' : E →L[ℝ] ℝ)
    (hJ : HasFDerivAt J J' (γ ⟨T, hT, le_rfl⟩))
    (hopt : ∀ᶠ z : C(Icc 0 T, E) in 𝓝 γ, G z ≤ 0 →
      H (z ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) →
      (∃ (u : ℝ → ι), Measurable u ∧
        ∀ t : Icc (0 : ℝ) T, z t = x₀ + ∫ s in 0..(t : ℝ), F (u s)) →
      J (γ ⟨T, hT, le_rfl⟩) ≤ J (z ⟨T, hT, le_rfl⟩))
    (curve : ℝ → C(Icc 0 T, E)) (v : C(Icc 0 T, E))
    (hcurve₀ : curve 0 = γ) (hcurve : HasDerivAt curve v 0)
    (hactual : ∀ᶠ s in 𝓝[Ioi 0] 0,
      H (curve s ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) ∧
      ∃ (w : ℝ → ι → ℝ), (∀ t, w t ∈ finiteActionSimplex ι) ∧
        (∀ i, StronglyMeasurable (fun t ↦ w t i)) ∧
        ∀ t : Icc (0 : ℝ) T, curve s t = x₀ + ∫ u in 0..(t : ℝ), ∑ i, w u i • F i)
    {δ : ℝ} (hδ : 0 < δ) (hslack : ∀ q, G γ q + DG v q ≤ -δ) :
    0 ≤ J' (v ⟨T, hT, le_rfl⟩) := by
  let finish : Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  let evaluation := ContinuousMap.evalCLM ℝ (M := E) finish
  have hGc : HasDerivAt (fun s : ℝ ↦ G (curve s)) (DG v) 0 :=
    (show HasFDerivAt G DG (curve 0) by rw [hcurve₀]; exact hDG).comp_hasDerivAt 0 hcurve
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), ‖G (curve s) - G γ - s • DG v‖ ≤ (δ / 2) * ‖s‖ := by
    simpa only [hcurve₀, sub_zero] using hGc.isLittleO.bound (show 0 < δ / 2 by positivity)
  have hpos : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, (0 : ℝ) < s := self_mem_nhdsWithin
  have hlt : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 := eventually_lt_nhds zero_lt_one
  have hstrict : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, ∀ q, G (curve s) q < 0 := by
    filter_upwards [hpos, hlt.filter_mono nhdsWithin_le_nhds,
      hsmall.filter_mono nhdsWithin_le_nhds] with s hs₀ hs₁ hb
    intro q
    have he := (ContinuousMap.norm_coe_le_norm (G (curve s) - G γ - s • DG v) q).trans hb
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_of_nonneg hs₀.le] at he
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs₁.le) (hfeas q)
    change (1 - s) * G γ q ≤ 0 at h₁
    have h₂ := mul_le_mul_of_nonneg_left (hslack q) hs₀.le
    have h₃ : 0 < δ * s := mul_pos hδ hs₀
    nlinarith [(le_abs_self _).trans he]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hopt
  have hnear : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, ‖curve s - γ‖ < r / 2 := by
    have hh : Tendsto curve (𝓝 (0 : ℝ)) (𝓝 γ) := by
      rw [← hcurve₀]
      exact hcurve.continuousAt.tendsto
    have he : Metric.ball γ (r / 2) ∈ 𝓝 γ := Metric.ball_mem_nhds γ (half_pos hr)
    filter_upwards [hh.eventually he |>.filter_mono nhdsWithin_le_nhds] with s hs
    simpa [Metric.mem_ball, dist_eq_norm] using hs
  have hmin : IsLocalMinOn (fun s : ℝ ↦ J (curve s finish)) (Ioi 0) 0 := by
    filter_upwards [hnear, hstrict, hactual] with s hs hgs ha
    obtain ⟨hH, w, hw, hwm, hvolterra⟩ := ha
    obtain ⟨u, z, hu, hz, hzT, hclose, hfeas'⟩ :=
      exists_feasible_ordinary_dwell_trajectory F hT x₀ w hw hwm (curve s) hvolterra
        G hG.continuousAt hgs (half_pos hr)
    have ht : ‖z - γ‖ < r := by
      rw [← sub_add_sub_cancel z (curve s) γ]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hzball : z ∈ Metric.ball γ r := by simpa [Metric.mem_ball, dist_eq_norm] using ht
    have hcst := hball hzball (fun q ↦ (hfeas' q).le) (by rwa [hzT]) ⟨u, hu, hz⟩
    simpa only [hcurve₀, hzT] using hcst
  have hEv : HasDerivAt (fun s : ℝ ↦ curve s finish) (v finish) 0 :=
    evaluation.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hJc : HasDerivAt (fun s : ℝ ↦ J (curve s finish)) (J' (v finish)) 0 :=
    (show HasFDerivAt J J' (curve 0 finish) by rw [hcurve₀]; exact hJ).comp_hasDerivAt 0 hEv
  have htangent : (1 : ℝ) ∈ posTangentConeAt (Ioi 0) 0 := by
    have : (𝓝[Set.Ioi 0] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hevent : ∀ᶠ s in 𝓝[Set.Ioi 0] (0 : ℝ), s ∈ Ioi 0 := self_mem_nhdsWithin
    exact one_mem_posTangentConeAt_iff_frequently.2 hevent.frequently
  simpa using hmin.hasFDerivWithinAt_nonneg hJc.hasFDerivAt.hasFDerivWithinAt htangent

/-- Decreasing every active constraint suffices for the one-sided derivative
inequality at an ordinary local minimum. Compactness supplies uniform slack
after positive reparametrization of the comparison. -/
theorem terminalCostDerivative_nonneg_of_activeInward_dwell_curve
    (F : ι → E) (hT : 0 ≤ T) (x₀ : E)
    (γ : C(Icc 0 T, E)) (G : C(Icc 0 T, E) → C(Ω, ℝ))
    (hG : Continuous G) (DG : C(Icc 0 T, E) →L[ℝ] C(Ω, ℝ))
    (hDG : HasFDerivAt G DG γ) (hfeas : G γ ≤ 0)
    (J : E → ℝ) (H : E → Y) (J' : E →L[ℝ] ℝ)
    (hJ : HasFDerivAt J J' (γ ⟨T, hT, le_rfl⟩))
    (hopt : ∀ᶠ z : C(Icc 0 T, E) in 𝓝 γ, G z ≤ 0 →
      H (z ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) →
      (∃ (u : ℝ → ι), Measurable u ∧
        ∀ t : Icc (0 : ℝ) T, z t = x₀ + ∫ s in 0..(t : ℝ), F (u s)) →
      J (γ ⟨T, hT, le_rfl⟩) ≤ J (z ⟨T, hT, le_rfl⟩))
    (curve : ℝ → C(Icc 0 T, E)) (v : C(Icc 0 T, E))
    (hcurve₀ : curve 0 = γ) (hcurve : HasDerivAt curve v 0)
    (hactual : ∀ᶠ s in 𝓝[Ioi 0] 0,
      H (curve s ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) ∧
      ∃ (w : ℝ → ι → ℝ), (∀ t, w t ∈ finiteActionSimplex ι) ∧
        (∀ i, StronglyMeasurable (fun t ↦ w t i)) ∧
        ∀ t : Icc (0 : ℝ) T, curve s t = x₀ + ∫ u in 0..(t : ℝ), ∑ i, w u i • F i)
    (hinward : ∀ q, G γ q = 0 → DG v q < 0) :
    0 ≤ J' (v ⟨T, hT, le_rfl⟩) := by
  obtain ⟨c, δ, hc, hδ, hcd⟩ := exists_uniformSlack_of_activeInward (G γ) (DG v) hfeas hinward
  let scale (s : ℝ) := c * s
  have hscale₀ : scale 0 = 0 := mul_zero _
  have hscale : HasDerivAt scale c 0 := by
    simpa [scale] using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hlim : Tendsto scale (𝓝[Ioi (0 : ℝ)] 0) (𝓝[Ioi (0 : ℝ)] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hlim₀ : Tendsto scale (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [hscale₀] using hscale.continuousAt.tendsto
      exact hlim₀.mono_left nhdsWithin_le_nhds
    · have hpos : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, (0 : ℝ) < s := self_mem_nhdsWithin
      exact hpos.mono fun s hs ↦ mul_pos hc hs
  have hcurve' : HasDerivAt (curve ∘ scale) (c • v) 0 := by
    have hh : HasDerivAt curve v (scale 0) := by rwa [hscale₀]
    exact hh.scomp 0 hscale
  have hh := terminalCostDerivative_nonneg_of_uniformInward_dwell_curve F hT x₀ γ G hG DG hDG
    hfeas J H J' hJ hopt (curve ∘ scale) (c • v) (by rwa [Function.comp_apply, hscale₀]) hcurve'
    (hlim.eventually hactual) hδ (fun q ↦ by
      simpa only [map_smul, ContinuousMap.smul_apply, smul_eq_mul] using hcd q)
  simp only [ContinuousMap.smul_apply, map_smul, smul_eq_mul] at hh
  exact nonneg_of_mul_nonneg_right hh hc

end OptimalControl

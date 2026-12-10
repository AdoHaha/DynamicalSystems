/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.MeasurablePathConstraintPMP
public import DynamicalSystems.OptimalControl.ContinuousTime.ConvexEqualityMultiplier

/-! Normal path multipliers from feasible radial comparisons of solution responses. -/

@[expose] public section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology

namespace OptimalControl

variable {X Y Ω : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Terminal-response surjectivity near zero suffices for normal path and
endpoint multipliers. Each terminal value in the neighborhood may use a
different admissible response. -/
theorem exists_normal_pathConstraint_multipliers_of_responseRange
    (K : Set X) (hK : Convex ℝ K) (h0 : (0 : X) ∈ K) (g₀ : C(Ω, ℝ)) (hg : g₀ ≤ 0)
    (DJ : X →L[ℝ] ℝ) (DH : X →L[ℝ] Y) (DG : X →L[ℝ] C(Ω, ℝ))
    (hRange : (0 : Y) ∈ interior (DH '' K))
    (hinward : ∃ v ∈ K, DH v = 0 ∧ ∀ t, g₀ t = 0 → DG v t < 0)
    (hcmp : ∀ d ∈ K, DH d = 0 → (∃ ε > 0, ∀ t, g₀ t + DG d t ≤ -ε) → 0 ≤ DJ d) :
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure Ω), 0 < α ∧ IsFiniteMeasure μ ∧
      (∫ t, g₀ t ∂μ) = 0 ∧ μ {t | g₀ t ≠ 0} = 0 ∧
      ∀ d ∈ K, 0 ≤ α * DJ d + l (DH d) + ∫ t, DG d t ∂μ := by
  obtain ⟨v, hv, hvEq, hvIn⟩ := hinward
  obtain ⟨c, ε, hc, hε, hcv⟩ := exists_uniformSlack_of_activeInward g₀ (DG v) hg hvIn
  let r := min c 1
  have hr : 0 < r := lt_min hc one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrc : r ≤ c := min_le_left _ _
  let q := r • v
  have hq : q ∈ K := by
    have hh := hK h0 hv (sub_nonneg.mpr hr1) hr.le (sub_add_cancel 1 r)
    simpa [q] using hh
  have hqEq : DH q = 0 := by simp [q, hvEq]
  have hqIn : ∀ t, g₀ t + DG q t ≤ -(r / c * ε) := by
    intro t
    have h := mul_le_mul_of_nonneg_left (hcv t) (div_nonneg hr.le hc.le)
    rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hc.ne'] at h
    have hneg := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ((div_le_one hc).2 hrc)) (hg t)
    change (1 - r / c) * g₀ t ≤ 0 at hneg
    simp only [q, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    linarith
  let G (d : X) := g₀ + DG d
  have hG0 : G 0 = g₀ := by simp [G]
  have hlin : IsMinOn DJ {d | d ∈ K ∧ DH d = 0 ∧ G d ≤ 0} 0 := by
    intro d hd
    obtain ⟨hdK, hdH, hdG⟩ := hd
    let b (s : ℝ) := (1 - s) • d + s • q
    have hcont : Continuous fun s ↦ DJ (b s) := DJ.continuous.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hb0 : b 0 = d := by simp [b]
    have hlim : Tendsto (fun s ↦ DJ (b s)) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 (DJ d)) := by
      simpa only [hb0] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have : (𝓝[Set.Ioi 0] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    rw [map_zero]
    apply ge_of_tendsto hlim
    have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 := eventually_lt_nhds zero_lt_one
    filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds] with s hs hs1
    have hs0 : 0 < s := hs
    have hbK : b s ∈ K := hK hdK hq (sub_nonneg.mpr hs1.le) hs0.le (sub_add_cancel 1 s)
    have hbH : DH (b s) = 0 := by simp [b, hdH, hqEq]
    apply hcmp _ hbK hbH
    refine ⟨s * (r / c * ε), mul_pos hs0 (mul_pos (div_pos hr hc) hε), fun t ↦ ?_⟩
    calc
      _ = (1 - s) * G d t + s * (g₀ t + DG q t) := by
        simp [G, b, smul_eq_mul]
        ring
      _ ≤ (1 - s) * 0 + s * -(r / c * ε) := add_le_add
        (mul_le_mul_of_nonneg_left (hdG t) (sub_nonneg.mpr hs1.le))
        (mul_le_mul_of_nonneg_left (hqIn t) hs0.le)
      _ = _ := by ring
  let W : Set X := {d | d ∈ K ∧ DH d = 0}
  have hW₀ : (0 : X) ∈ W := ⟨h0, map_zero DH⟩
  have hWcv : Convex ℝ W := by
    rintro d ⟨hdK, hdH⟩ e ⟨heK, heH⟩ a b ha hb hab
    exact ⟨hK hdK heK ha hb hab, by simp [hdH, heH]⟩
  obtain ⟨α, Λ, hα, hne, hΛ, hcomp, hmin⟩ :=
    ConvexProgramming.exists_continuousInequality_functional_of_mixing W DJ G 0 hW₀
      (hG0 ▸ hg) (by
        intro d hd e he a b ha hb hab
        refine ⟨a • d + b • e, hWcv hd he ha hb hab, ?_, ?_⟩
        · simp only [map_add, map_smul, smul_eq_mul, le_refl]
        · intro t
          simp only [G, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
            smul_eq_mul]
          nlinarith [congrArg (fun q : ℝ ↦ q * g₀ t) hab])
      (fun d hd hGd ↦ hlin ⟨hd.1, hd.2, hGd⟩)
  let μ := PositiveFunctional.measure Λ hΛ
  have : IsFiniteMeasure μ := inferInstance
  have hi (f : C(Ω, ℝ)) : (∫ t, f t ∂μ) = Λ f := PositiveFunctional.integral_eq Λ hΛ f
  have hpos : 0 < α := ConvexProgramming.costMultiplier_pos_of_uniform_slater W DJ G 0 α μ
    hα (hne.imp id (PositiveFunctional.ne_zero_of_ne_zero Λ hΛ))
    (fun z hz ↦ by rw [hi]; exact hmin z hz)
    ⟨q, ⟨hq, hqEq⟩, r / c * ε, mul_pos (div_pos hr hc) hε, hqIn⟩
  have hcomp' : Λ g₀ = 0 := hG0 ▸ hcomp
  have hcompμ : (∫ t, g₀ t ∂μ) = 0 := (hi _).trans hcomp'
  let L : X →L[ℝ] ℝ := α • DJ + Λ.comp DG
  have hL (d : X) (hd : d ∈ K) (he : DH d = DH 0) : L 0 ≤ L d := by
    have he' : DH d = 0 := by simpa only [map_zero] using he
    simpa only [L, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      map_zero, mul_zero, add_zero, G, map_add, hcomp', zero_add] using hmin d ⟨hd, he'⟩
  obtain ⟨k, b, hk, hkb, hsep⟩ := exists_convexEqualityMultiplier hK h0 DH L.hasFDerivAt hL
  have hkpos : 0 < k := by
    by_contra! hneg
    have hk0 : k = 0 := le_antisymm hneg hk
    have hb (y : Y) (hy : y ∈ DH '' K) : 0 ≤ b y := by
      obtain ⟨d, hd, rfl⟩ := hy
      simpa only [hk0, sub_zero, zero_mul, zero_add] using hsep d hd
    have hym (y : Y) : 0 ≤ b y := by
      have hscale : Continuous (fun t : ℝ ↦ t • y) := continuous_id.smul continuous_const
      have ht : Tendsto (fun t : ℝ ↦ t • y) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) := by
        simpa only [zero_smul] using
          (hscale.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hnt : (𝓝[Ioi 0] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      have hp : ∀ᶠ t in 𝓝[Ioi 0] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨s, hs, hsy⟩ := (hp.and (ht.eventually (mem_interior_iff_mem_nhds.1 hRange))).exists
      have hyb := hb (s • y) hsy
      rw [map_smul, smul_eq_mul] at hyb
      exact nonneg_of_mul_nonneg_right hyb hs
    apply hkb ⟨hk0, ?_⟩
    ext y
    apply le_antisymm _ (hym y)
    simpa only [map_neg, neg_nonneg] using hym (-y)
  let l := k⁻¹ • b
  refine ⟨α, l, μ, hpos, inferInstance, hcompμ,
    ConvexProgramming.measure_inactive_eq_zero μ _ hg hcompμ, fun d hd ↦ ?_⟩
  have hh := mul_nonneg (inv_nonneg.mpr hkpos.le) (hsep d hd)
  rw [sub_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hkpos.ne', one_mul] at hh
  rw [hi]
  simp only [L, l, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply] at hh ⊢
  linarith

/-- A common set of linearized responses gives normal path and endpoint
multipliers if every uniformly inward response tangent to the terminal
equality has nonnegative cost derivative. The right inverse varies within
the response set on a neighborhood of the origin. -/
theorem exists_normal_pathConstraint_multipliers_of_responses
    (K : Set X) (hK : Convex ℝ K) (h0 : (0 : X) ∈ K) (g₀ : C(Ω, ℝ)) (hg : g₀ ≤ 0)
    (DJ : X →L[ℝ] ℝ) (DH : X →L[ℝ] Y) (DG : X →L[ℝ] C(Ω, ℝ))
    (R : Y →L[ℝ] X) (hR : ∀ y, DH (R y) = y) (hRmem : ∀ᶠ y in 𝓝 (0 : Y), R y ∈ K)
    (hinward : ∃ v ∈ K, DH v = 0 ∧ ∀ t, g₀ t = 0 → DG v t < 0)
    (hcmp : ∀ d ∈ K, DH d = 0 → (∃ ε > 0, ∀ t, g₀ t + DG d t ≤ -ε) → 0 ≤ DJ d) :
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure Ω), 0 < α ∧ IsFiniteMeasure μ ∧
      (∫ t, g₀ t ∂μ) = 0 ∧ μ {t | g₀ t ≠ 0} = 0 ∧
      ∀ d ∈ K, 0 ≤ α * DJ d + l (DH d) + ∫ t, DG d t ∂μ := by
  have hRange : (0 : Y) ∈ interior (DH '' K) := mem_interior_iff_mem_nhds.2 <|
    hRmem.mono fun y hy ↦ ⟨R y, hy, hR y⟩
  exact exists_normal_pathConstraint_multipliers_of_responseRange K hK h0 g₀ hg DJ DH DG
    hRange hinward hcmp

end OptimalControl

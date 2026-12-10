/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.NonlinearPathConstraintNormality
public import DynamicalSystems.OptimalControl.ContinuousTime.IntegrablePathConstraintAdjoint
public import DynamicalSystems.OptimalControl.ContinuousTime.MeasurableHamiltonian
public import DynamicalSystems.OptimalControl.ContinuousTime.MeasurableControlFirstVariation
import DynamicalSystems.Mathlib.Analysis.ODE.BackwardLinearAdjoint

/-!
# Nonlinear path-constraint necessity with a convex control restriction

A two-sided endpoint correction slice preserves the convex control restriction
while correcting the nonlinear endpoint equality along radial comparisons.
The resulting first-order inequalities give a finite path multiplier and
allow measurable replacement controls in the Hamiltonian comparison.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Asymptotics DynamicalSystems
open scoped Topology Interval NNReal

namespace OptimalControl

section ConvexControl

variable {X Y τ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {S : Set X} {x : X} {H : X → Y} {DH : X →L[ℝ] Y} {R : Y →L[ℝ] X}

omit [FiniteDimensional ℝ Y] in
private theorem eventually_radial_mem
    (hS : Convex ℝ S) (hRmem : ∀ᶠ y in 𝓝 (0 : Y), x + R y ∈ S)
    {d : X} {ε : ℝ} (hε : 0 < ε) (hd : x + ε • d ∈ S)
    {s : ℝ → ℝ} {y : ℝ → Y}
    (hs : Tendsto s (𝓝[Set.Ioi 0] 0) (𝓝 0))
    (hy : Tendsto y (𝓝[Set.Ioi 0] 0) (𝓝 0))
    (hspos : ∀ᶠ t in 𝓝[Set.Ioi 0] 0, 0 ≤ s t) :
    ∀ᶠ t in 𝓝[Set.Ioi 0] 0, x + s t • d + R (y t) ∈ S := by
  let c (t : ℝ) := s t / ε
  have hc : Tendsto c (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa [c] using hs.div_const ε
  have hdiv : Tendsto (fun t ↦ (1 - c t)⁻¹ • y t) (𝓝[Set.Ioi 0] 0) (𝓝 (0 : Y)) := by
    have hc' : Tendsto (fun t ↦ (1 - c t)⁻¹) (𝓝[Set.Ioi 0] 0) (𝓝 (1 : ℝ)) := by
      have hh := (tendsto_const_nhds.sub hc).inv₀ (show (1 : ℝ) - 0 ≠ 0 by norm_num)
      simpa only [sub_zero, inv_one] using hh
    simpa using hc'.smul hy
  filter_upwards [hc.eventually_lt_const one_pos, hspos, hdiv.eventually hRmem] with t ht ht₀ htS
  have hc₀ : 0 ≤ c t := div_nonneg ht₀ hε.le
  have he : c t * ε = s t := div_mul_cancel₀ _ hε.ne'
  have hn : (1 - c t) * (1 - c t)⁻¹ = 1 :=
    mul_inv_cancel₀ (sub_pos.mpr ht).ne'
  have hm := hS htS hd (sub_nonneg.mpr ht.le) hc₀ (sub_add_cancel 1 (c t))
  have heq : (1 - c t) • (x + R ((1 - c t)⁻¹ • y t)) + c t • (x + ε • d) =
      x + s t • d + R (y t) := by
    rw [smul_add, smul_add, map_smul, smul_smul, smul_smul, hn, he, one_smul,
      add_add_add_comm, ← add_smul, sub_add_cancel, one_smul]
    abel
  rwa [heq] at hm

private theorem exists_convex_endpointLevel_curve
    (hS : Convex ℝ S) (hH : HasStrictFDerivAt H DH x) (hR : ∀ y, DH (R y) = y)
    (hRmem : ∀ᶠ y in 𝓝 (0 : Y), x + R y ∈ S)
    {d : X} (hd : DH d = 0) {ε : ℝ} (hε : 0 < ε) (hdS : x + ε • d ∈ S) :
    ∃ γ : ℝ → X, γ 0 = x ∧ HasDerivAt γ d 0 ∧
      ∀ᶠ s in 𝓝[Set.Ioi 0] 0, H (γ s) = H x ∧ γ s ∈ S := by
  let P : (ℝ × Y) →L[ℝ] X :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight d).comp (ContinuousLinearMap.fst ℝ ℝ Y) +
      R.comp (ContinuousLinearMap.snd ℝ ℝ Y)
  have hP (z : ℝ × Y) : P z = z.1 • d + R z.2 := by simp [P]
  have hPD : DH.comp P = ContinuousLinearMap.snd ℝ ℝ Y := by
    apply ContinuousLinearMap.ext
    intro z
    simp [hP, hd, hR]
  have hF : HasStrictFDerivAt (fun z : ℝ × Y ↦ H (x + P z))
      (ContinuousLinearMap.snd ℝ ℝ Y) (0 : ℝ × Y) := by
    have hp : HasStrictFDerivAt (fun z : ℝ × Y ↦ x + P z) P 0 :=
      (hasStrictFDerivAt_const _ _).add P.hasStrictFDerivAt |>.congr_fderiv (zero_add _)
    have hh : HasStrictFDerivAt H DH (x + P 0) := by simpa using hH
    simpa only [Function.comp_def, hPD] using hh.comp 0 hp
  obtain ⟨β, hβ₀, hβ, hβH⟩ := exists_endpointLevel_curve hF
    (fun y ↦ ⟨(0, y), rfl⟩) (d := ((1, 0) : ℝ × Y)) rfl
  let γ (s : ℝ) := x + P (β s)
  have hz : γ 0 = x := by simp [γ, hβ₀]
  have hγ : HasDerivAt γ d 0 := by
    have he := (P.hasFDerivAt.comp_hasDerivAt 0 hβ).const_add x
    simpa [γ, hP] using he
  let s (t : ℝ) := (β t).1
  let y (t : ℝ) := (β t).2
  have hs₀ : s 0 = 0 := by simp [s, hβ₀]
  have hy₀ : y 0 = 0 := by simp [y, hβ₀]
  have hs : HasDerivAt s 1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ Y).hasFDerivAt.comp_hasDerivAt 0 hβ
  have hsy : Tendsto s (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have hh := hs.continuousAt.tendsto
    rw [hs₀] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hyt : Tendsto y (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have he := (ContinuousLinearMap.snd ℝ ℝ Y).hasFDerivAt.comp_hasDerivAt 0 hβ
    have hh : Tendsto y (𝓝 0) (𝓝 (y 0)) := he.continuousAt.tendsto
    rw [hy₀] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hsclose : ∀ᶠ t in 𝓝 (0 : ℝ), ‖s t - t‖ ≤ (1 / 2 : ℝ) * ‖t‖ := by
    simpa only [hs₀, sub_zero, smul_eq_mul, mul_one] using
      hs.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hspos : ∀ᶠ t in 𝓝[Set.Ioi 0] 0, 0 ≤ s t := by
    filter_upwards [self_mem_nhdsWithin, hsclose.filter_mono nhdsWithin_le_nhds] with t ht hb
    have ht₀ : 0 < t := ht
    rw [Real.norm_eq_abs, Real.norm_of_nonneg ht₀.le] at hb
    linarith [(abs_le.mp hb).1]
  refine ⟨γ, hz, hγ, ?_⟩
  filter_upwards [hβH.filter_mono nhdsWithin_le_nhds,
    eventually_radial_mem hS hRmem hε hdS hsy hyt hspos] with t ht hm
  exact ⟨by simpa [γ] using ht, by simpa [γ, hP, add_assoc, s, y] using hm⟩

variable [TopologicalSpace τ] [CompactSpace τ]
  {J : X → ℝ} {DJ : X →L[ℝ] ℝ}
  {G : X → C(τ, ℝ)} {DG : X →L[ℝ] C(τ, ℝ)}

private theorem costDerivative_nonneg_of_convex_uniformInward
    (hS : Convex ℝ S) (hH : HasStrictFDerivAt H DH x) (hR : ∀ y, DH (R y) = y)
    (hRmem : ∀ᶠ y in 𝓝 (0 : Y), x + R y ∈ S)
    (hJ : HasFDerivAt J DJ x) (hG : HasFDerivAt G DG x)
    (hg : G x ≤ 0)
    (hopt : IsLocalMinOn J {y | y ∈ S ∧ H y = H x ∧ G y ≤ 0} x)
    {d : X} (hd : DH d = 0) {ε : ℝ} (hε : 0 < ε) (hdS : x + ε • d ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (hslack : ∀ t, G x t + DG d t ≤ -δ) :
    0 ≤ DJ d := by
  obtain ⟨γ, hγ₀, hγ, hγS⟩ :=
    exists_convex_endpointLevel_curve hS hH hR hRmem hd hε hdS
  have hopt' : IsLocalMinOn J {y | y ∈ {y | y ∈ S ∧ H y = H x} ∧ G y ≤ 0} x := by
    simpa only [mem_ofPred_eq, and_assoc] using hopt
  exact costDerivative_nonneg_of_uniformInward_curve hJ hG hg hopt' hγ₀ hγ
    (hγS.mono fun _ h ↦ ⟨h.2, h.1⟩) hδ hslack

variable [T2Space τ] [MeasurableSpace τ] [BorelSpace τ]

/-- A convex constraint on controls is retained in the first-order comparison.
The right-inverse slice gives both signs of the endpoint correction, while an
admissible radial direction strictly decreases every active path constraint. -/
theorem exists_normal_pathConstraint_multipliers_on_convex
    (hS : Convex ℝ S) (hx : x ∈ S)
    (hH : HasStrictFDerivAt H DH x) (hR : ∀ y, DH (R y) = y)
    (hRmem : ∀ᶠ y in 𝓝 (0 : Y), x + R y ∈ S)
    (hJ : HasFDerivAt J DJ x) (hG : HasFDerivAt G DG x)
    (hg : G x ≤ 0)
    (hopt : IsLocalMinOn J {y | y ∈ S ∧ H y = H x ∧ G y ≤ 0} x)
    (hinward : ∃ v ∈ S, DH (v - x) = 0 ∧ ∀ t, G x t = 0 → DG (v - x) t < 0) :
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure τ), 0 < α ∧ IsFiniteMeasure μ ∧
      (∫ t, G x t ∂μ) = 0 ∧ μ {t | G x t ≠ 0} = 0 ∧
      ∀ v ∈ S, 0 ≤ α * DJ (v - x) + l (DH (v - x)) + ∫ t, DG (v - x) t ∂μ := by
  let W : Set X := {d | x + d ∈ S ∧ DH d = 0}
  let g (d : X) := G x + DG d
  have hw₀ : (0 : X) ∈ W := by simp [W, hx]
  have hwConv : Convex ℝ W := by
    intro d hd e he a b ha hb hab
    obtain ⟨hdS, hdH⟩ := hd
    obtain ⟨heS, heH⟩ := he
    refine ⟨?_, by simp [hdH, heH]⟩
    have hm := hS hdS heS ha hb hab
    rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at hm
  obtain ⟨u, huS, huH, hu⟩ := hinward
  obtain ⟨c, δ, hc, hδ, hslack⟩ := exists_uniformSlack_of_activeInward (G x)
    (DG (u - x)) hg hu
  let a := min c 1
  let v := a • (u - x)
  have ha : 0 < a := lt_min hc one_pos
  have ha₁ : a ≤ 1 := min_le_right _ _
  have haC : a ≤ c := min_le_left _ _
  have hv : v ∈ W := by
    refine ⟨?_, by simp [v, huH]⟩
    have hm := hS hx huS (sub_nonneg.mpr ha₁) ha.le (sub_add_cancel 1 a)
    convert hm using 1
    simp only [v, smul_sub, sub_smul, one_smul]
    abel
  have haDiv₁ : a / c ≤ 1 := (div_le_one hc).2 haC
  have haDiv₀ : 0 < a / c := div_pos ha hc
  let Δ := (a / c) * δ
  have hΔ : 0 < Δ := mul_pos haDiv₀ hδ
  have hvG (t : τ) : g v t ≤ -Δ := by
    have hac : (a / c) * c = a := div_mul_cancel₀ _ hc.ne'
    change G x t + DG v t ≤ -Δ
    rw [show DG v t = a * DG (u - x) t by simp [v, smul_eq_mul] ]
    have hm := mul_le_mul_of_nonneg_left (hslack t) haDiv₀.le
    rw [mul_add, ← mul_assoc, hac] at hm
    have hg₀ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr haDiv₁) (hg t)
    change (1 - a / c) * G x t ≤ 0 at hg₀
    dsimp [Δ]
    linarith
  have hlin (d : X) (hd : d ∈ W) (hdG : g d ≤ 0) : DJ 0 ≤ DJ d := by
    let w (e : ℝ) := (1 - e) • d + e • v
    have hcont : Continuous fun e ↦ DJ (w e) :=
      DJ.continuous.comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hlim : Tendsto (fun e ↦ DJ (w e)) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 (DJ d)) := by
      simpa only [w, sub_zero, one_smul, zero_smul, add_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have : (𝓝[Set.Ioi 0] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    rw [map_zero]
    apply ge_of_tendsto hlim
    have hevent : ∀ᶠ e in 𝓝[Set.Ioi 0] (0 : ℝ), e ∈ Ioi 0 := self_mem_nhdsWithin
    have hlt : ∀ᶠ e in 𝓝 (0 : ℝ), e < 1 := eventually_lt_nhds zero_lt_one
    filter_upwards [hevent, hlt.filter_mono nhdsWithin_le_nhds] with e he he'
    obtain ⟨heS, heH⟩ := hwConv hd hv (sub_nonneg.mpr he'.le) he.le (sub_add_cancel 1 e)
    have hV (t : τ) : G x t + DG (w e) t ≤ -(e * Δ) := by
      calc
        _ = (1 - e) * g d t + e * g v t := by
          simp [w, g, smul_eq_mul]
          ring
        _ ≤ (1 - e) * 0 + e * -Δ := add_le_add
          (mul_le_mul_of_nonneg_left (hdG t) (sub_nonneg.mpr he'.le))
          (mul_le_mul_of_nonneg_left (hvG t) he.le)
        _ = _ := by ring
    exact costDerivative_nonneg_of_convex_uniformInward hS hH hR hRmem hJ hG hg hopt
      heH one_pos (by simpa only [one_smul] using heS) (mul_pos he hΔ) hV
  have hg₀ : g 0 = G x := by simp [g]
  obtain ⟨α, Λ, hα, hne, hΛ, hcomp, hmin⟩ :=
    ConvexProgramming.exists_continuousInequality_functional_of_mixing W DJ g 0 hw₀
      (hg₀ ▸ hg) (by
        intro d hd e he a b ha hb hab
        refine ⟨a • d + b • e, hwConv hd he ha hb hab, ?_, ?_⟩
        · simp only [map_add, map_smul, smul_eq_mul, le_refl]
        · intro t
          simp only [g, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
            smul_eq_mul]
          nlinarith [congrArg (fun q : ℝ ↦ q * G x t) hab]) hlin
  let μ := PositiveFunctional.measure Λ hΛ
  have : IsFiniteMeasure μ := inferInstance
  have hi (f : C(τ, ℝ)) : (∫ t, f t ∂μ) = Λ f := PositiveFunctional.integral_eq Λ hΛ f
  have hpos : 0 < α := ConvexProgramming.costMultiplier_pos_of_uniform_slater W DJ g 0 α μ
    hα (hne.imp id (PositiveFunctional.ne_zero_of_ne_zero Λ hΛ))
    (fun z hz ↦ by rw [hi]; exact hmin z hz) ⟨v, hv, Δ, hΔ, hvG⟩
  have hcomp' : Λ (G x) = 0 := hg₀ ▸ hcomp
  have hcompμ : (∫ t, G x t ∂μ) = 0 := (hi _).trans hcomp'
  let L : X →L[ℝ] ℝ := α • DJ + Λ.comp DG
  have hL (d : X) (hd : d ∈ W) : 0 ≤ L d := by
    simpa only [map_zero, mul_zero, g, map_add, hcomp', zero_add, L, add_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.comp_apply] using hmin d hd
  let l : Y →L[ℝ] ℝ := -(L.comp R)
  refine ⟨α, l, μ, hpos, inferInstance, hcompμ,
    ConvexProgramming.measure_inactive_eq_zero μ _ hg hcompμ, fun w hw ↦ ?_⟩
  let d := w - x
  let e := d - R (DH d)
  have heH : DH e = 0 := by simp [e, hR]
  have hstart : x + (1 : ℝ) • d ∈ S := by simpa [d, add_sub_cancel] using hw
  have hscale : Tendsto (fun t : ℝ ↦ -(t • DH d)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ -(t • DH d)) := (continuous_id.smul continuous_const).neg
    simpa only [zero_smul, neg_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hne : (𝓝[Set.Ioi 0] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hmem : ∀ᶠ t in 𝓝[Set.Ioi 0] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hex := eventually_radial_mem hS hRmem one_pos hstart
    (tendsto_id.mono_left nhdsWithin_le_nhds) hscale (hmem.mono fun _ ht ↦ le_of_lt ht)
  obtain ⟨s, hs, hse⟩ := (hmem.and hex).exists
  have hw' : s • e ∈ W := ⟨by simpa [e, smul_sub, sub_eq_add_neg, add_assoc] using hse,
    by simp [heH]⟩
  have hn := hL _ hw'
  rw [map_smul, smul_eq_mul] at hn
  have hn' := nonneg_of_mul_nonneg_right hn hs
  change 0 ≤ L (d - R (DH d)) at hn'
  rw [map_sub] at hn'
  change 0 ≤ α * DJ d + l (DH d) + ∫ t, DG d t ∂μ
  rw [hi]
  simp only [L, l, add_apply, smul_apply, smul_eq_mul, neg_apply,
    ContinuousLinearMap.comp_apply] at hn' ⊢
  linarith

end ConvexControl
private theorem convex_supporting_derivative_on {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} {H : V → ℝ} (hH : ConvexOn ℝ U H) {u w : V} (hu : u ∈ U) (hw : w ∈ U)
    {B : V →L[ℝ] ℝ} (hB : HasFDerivAt H B u) :
    H u + B (w - u) ≤ H w := by
  let f (s : ℝ) := H (u + s • (w - u))
  have hd : HasDerivAt f (B (w - u)) 0 := by
    have hu₀ : u + (0 : ℝ) • (w - u) = u := by simp
    rw [← hu₀] at hB
    apply hB.comp_hasDerivAt 0
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (w - u)).const_add u
  have hevent : ∀ᶠ s in 𝓝[Set.Ioi 0] (0 : ℝ), slope f 0 s ≤ H w - H u := by
    have hlt : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 := eventually_lt_nhds zero_lt_one
    filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds] with s hs hs'
    have hpos : 0 < s := hs
    have h := hH.2 hu hw (sub_nonneg.mpr hs'.le) hpos.le (sub_add_cancel 1 s)
    have hmix : u + s • (w - u) = (1 - s) • u + s • w := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    dsimp [f]
    rw [slope_def_field, sub_zero, hmix, zero_smul, add_zero]
    apply (div_le_iff₀ hpos).2
    simp only [smul_eq_mul] at h
    linarith
  have : (𝓝[Set.Ioi 0] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have h := le_of_tendsto hd.tendsto_slope_zero_right (b := H w - H u) (by
    simpa only [slope_def_field, sub_zero, zero_add, div_eq_mul_inv, mul_comm, smul_eq_mul]
      using hevent)
  linarith

namespace SmoothControlDynamics

variable {E V Ω Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [T2Space Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {T : ℝ} (D : SmoothControlDynamics T E V)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [CompleteSpace V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
/-- The state variation for a bounded measurable direction satisfies the
fixed-initial linearized integral equation. -/
def IsMeasurableVariation (hT : 0 ≤ T) (u : MeasurableControl T V) (γ : C(Icc (0 : ℝ) T, E))
    (d : MeasurableControl T V) (v : C(Icc (0 : ℝ) T, E)) : Prop :=
  ∀ t : Icc (0 : ℝ) T, v t = ∫ s in 0..(t : ℝ),
    D.measurableStateCoefficient hT u γ s (v (projIcc 0 T hT s)) +
      D.measurableControlCoefficient hT u γ s (d (projIcc 0 T hT s))

omit [CompleteSpace E] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] in
private theorem bounded_measurableCoefficient {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (hT : 0 ≤ T)
    (u : MeasurableControl T V) (γ : C(Icc (0 : ℝ) T, E)) (P : W →L[ℝ] V × E) :
    ∃ C ≥ 0, ∀ t : ℝ, ‖(D.derivative (projIcc 0 T hT t,
      u (projIcc 0 T hT t), γ (projIcc 0 T hT t))).comp P‖ ≤ C := by
  let K := (univ : Set (Icc (0 : ℝ) T)) ×ˢ Metric.closedBall (0 : V × E) (max ‖u‖ ‖γ‖)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  have hD := D.derivative_continuous.clm_comp (continuous_const (y := P))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
  let s := projIcc 0 T hT t
  have hs : (s, u s, γ s) ∈ K := by
    refine ⟨trivial, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le_max (u.norm_apply_le s) (ContinuousMap.norm_coe_le_norm γ s)
  exact (hC _ hs).trans (le_max_left _ _)

omit [SecondCountableTopology Ω] in
/-- Normal necessity for an actual nonlinear Mayer optimum with bounded
measurable controls in a compact convex set. A two-sided slice supplies the
endpoint correction and a feasible radial direction decreases the active
path constraints. The nominal state Jacobian may be merely measurable.
Convexity of the Hamiltonian on the control set gives its pointwise minimum. -/
theorem exists_normal_measurablePathConstraintPMP_measurableState
    (hT : 0 ≤ T) (x₀ : E) (u : MeasurableControl T V) (γ : C(Icc (0 : ℝ) T, E))
    (hγ : D.IsMeasurableTrajectory hT x₀ u γ)
    (U : Set V) (hUc : IsCompact U) (hUcv : Convex ℝ U) (hu : ∀ t, u t ∈ U)
    (κ : C(Ω, Icc (0 : ℝ) T)) (g : Ω × E → ℝ) (hg : Continuous g)
    (Dg : Ω × E → E →L[ℝ] ℝ) (hDg : Continuous Dg)
    (hgd : ∀ q x, HasFDerivAt (fun y ↦ g (q, y)) (Dg (q, x)) x)
    (J : E → ℝ) (H : E → Y) (J' : E →L[ℝ] ℝ) (H' : E →L[ℝ] Y)
    (hJ : HasFDerivAt J J' (γ ⟨T, hT, le_rfl⟩))
    (hH : HasStrictFDerivAt H H' (γ ⟨T, hT, le_rfl⟩))
    (hfeas : ∀ q, g (q, γ (κ q)) ≤ 0)
    (hopt : ∀ᶠ z : MeasurableControl T V × C(Icc (0 : ℝ) T, E) in 𝓝 (u, γ),
      (∀ t, z.1 t ∈ U) → D.IsMeasurableTrajectory hT x₀ z.1 z.2 →
      H (z.2 ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) →
      (∀ q, g (q, z.2 (κ q)) ≤ 0) → J (γ ⟨T, hT, le_rfl⟩) ≤ J (z.2 ⟨T, hT, le_rfl⟩))
    (R : Y →L[ℝ] MeasurableControl T V)
    (hRmem : ∀ᶠ y in 𝓝 (0 : Y), ∀ t, (u + R y) t ∈ U)
    (hR : ∀ y, ∃ v, D.IsMeasurableVariation hT u γ (R y) v ∧ H' (v ⟨T, hT, le_rfl⟩) = y)
    (hinward : ∃ w v, (∀ t, w t ∈ U) ∧ D.IsMeasurableVariation hT u γ (w - u) v ∧
      H' (v ⟨T, hT, le_rfl⟩) = 0 ∧
      ∀ q, g (q, γ (κ q)) = 0 → Dg (q, γ (κ q)) (v (κ q)) < 0) :
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure Ω) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ q, g (q, γ (κ q)) ∂μ) = 0 ∧
      μ {q | g (q, γ (κ q)) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint Ω T hT κ (fun q ↦ Dg (q, γ (κ q))) μ
        (D.measurableStateCoefficient hT u γ) (α • J' + l.comp H') p ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        let s := projIcc 0 T hT t
        let Hamiltonian := fun w : V ↦ p t (D.field (s, w, γ s))
        ConvexOn ℝ U Hamiltonian → ∀ w ∈ U, Hamiltonian (u s) ≤ Hamiltonian w := by
  obtain ⟨solve, variation, hsolve, hSolveD, hactual, hvar⟩ :=
    D.exists_measurableSolution_firstVariation hT x₀ u γ hγ
  let S : Set (MeasurableControl T V) := {w | ∀ t, w t ∈ U}
  have hS : Convex ℝ S := by
    intro w hw z hz a b ha hb hab t
    exact hUcv (hw t) (hz t) ha hb hab
  let zT : Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  let endpoint := fun w ↦ solve w zT
  let dEndpoint := (ContinuousMap.evalCLM ℝ (M := E) zT).comp variation
  let F := pathReadout κ g hg
  let dF := pathReadoutDerivative κ Dg hDg γ
  have hEnd : HasStrictFDerivAt endpoint dEndpoint u :=
    (ContinuousMap.evalCLM ℝ (M := E) zT).hasStrictFDerivAt.comp u hSolveD
  have hEnd₀ : endpoint u = γ zT := by simp [endpoint, hsolve]
  have hHF : HasStrictFDerivAt (H ∘ endpoint) (H'.comp dEndpoint) u :=
    (show HasStrictFDerivAt H H' (endpoint u) by rw [hEnd₀]; exact hH).comp u hEnd
  have hJF : HasFDerivAt (J ∘ endpoint) (J'.comp dEndpoint) u :=
    (show HasFDerivAt J J' (endpoint u) by rw [hEnd₀]; exact hJ).comp u hEnd.hasFDerivAt
  have hGF : HasFDerivAt (F ∘ solve) (dF.comp variation) u := by
    have hF : HasStrictFDerivAt F dF (solve u) := by
      rw [hsolve]
      exact hasStrictFDerivAt_pathReadout κ g Dg hg hDg hgd γ
    exact (hF.comp u hSolveD).hasFDerivAt
  have hSafe : (F ∘ solve) u ≤ 0 := by
    change F (solve u) ≤ 0
    rw [hsolve]
    exact hfeas
  let A := D.measurableStateCoefficient hT u γ
  let B := D.measurableControlCoefficient hT u γ
  let proj := projIcc 0 T hT
  let ν := volume.restrict (Icc (0 : ℝ) T)
  obtain ⟨M, hM, hBnorm⟩ :=
    D.bounded_measurableCoefficient hT u γ (ContinuousLinearMap.inl ℝ V E)
  have hBmeas : StronglyMeasurable B := D.stronglyMeasurable_measurableControlCoefficient hT u γ
  let b (d : MeasurableControl T V) (t : ℝ) := B t (d (proj t))
  have hb (d : MeasurableControl T V) : IntervalIntegrable (b d) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
    apply (integrable_const (M * ‖d‖) : Integrable _ ν).mono'
    · have hbd : StronglyMeasurable (b d) :=
        (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
          (hBmeas.prodMk (d.stronglyMeasurable.comp_measurable continuous_projIcc.measurable))
      exact hbd.aestronglyMeasurable
    · exact Eventually.of_forall fun t ↦ (B t).le_opNorm _ |>.trans
        (mul_le_mul (hBnorm t) (d.norm_apply_le (proj t)) (norm_nonneg _) hM)
  have hAint : IntervalIntegrable A volume 0 T := by
    obtain ⟨K, _, hK⟩ :=
      D.bounded_measurableCoefficient hT u γ (ContinuousLinearMap.inr ℝ V E)
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
    exact (integrable_const K : Integrable _ ν).mono'
      (D.stronglyMeasurable_measurableStateCoefficient hT u γ).aestronglyMeasurable
      (Eventually.of_forall hK)
  have huniq (d : MeasurableControl T V) (v : C(Icc (0 : ℝ) T, E))
      (hv : D.IsMeasurableVariation hT u γ d v) : variation d = v := by
    let field (t : ℝ) (x : E) := A t x + b d t
    have hi (w : C(Icc (0 : ℝ) T, E)) :
        IntervalIntegrable (fun t ↦ field t (w (proj t))) volume 0 T :=
      (intervalIntegrable_apply_of_continuousOn hT hAint
        (w.continuous.comp continuous_projIcc).continuousOn).add (hb d)
    have hLip (t : ℝ) (x y : E) : ‖field t x - field t y‖ ≤ ‖A t‖ * ‖x - y‖ := by
      simp only [field, add_sub_add_right_eq_sub, ← map_sub]
      exact (A t).le_opNorm _
    obtain ⟨w, _, hsol⟩ := exists_unique_caratheodory_solution_on_Icc field (fun s ↦ ‖A s‖)
      hT (0 : E) hi hAint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hLip)
    have hEq (z : C(Icc (0 : ℝ) T, E)) (hz : D.IsMeasurableVariation hT u γ d z) :
        IsCaratheodorySolutionOn (fun t ↦ z (proj t)) field 0 0 (Icc 0 T) := by
      intro t ht
      simpa only [proj, zero_add, projIcc_of_mem hT ht] using hz (proj t)
    exact (hsol _ (hEq (variation d) (hvar d))).trans (hsol _ (hEq v hv)).symm
  have hR' (y : Y) : (H'.comp dEndpoint) (R y) = y := by
    obtain ⟨v, hv, he⟩ := hR y
    change H' (variation (R y) zT) = y
    rwa [huniq (R y) v hv]
  have hIn : ∃ w ∈ S, (H'.comp dEndpoint) (w - u) = 0 ∧
      ∀ q, (F ∘ solve) u q = 0 → (dF.comp variation) (w - u) q < 0 := by
    obtain ⟨w, v, hw, hv, hzero, hstrict⟩ := hinward
    have he := huniq (w - u) v hv
    refine ⟨w, hw, ?_, ?_⟩
    · change H' (variation (w - u) zT) = 0
      rwa [he]
    · intro q hq
      change pathReadout κ g hg (solve u) q = 0 at hq
      rw [hsolve, pathReadout_apply] at hq
      change pathReadoutDerivative κ Dg hDg γ (variation (w - u)) q < 0
      rw [he, pathReadoutDerivative_apply]
      exact hstrict q hq
  have hLoc : IsLocalMinOn (J ∘ endpoint)
      {w | w ∈ S ∧ (H ∘ endpoint) w = (H ∘ endpoint) u ∧ (F ∘ solve) w ≤ 0} u := by
    have hnear : Tendsto (fun w ↦ (w, solve w)) (𝓝 u) (𝓝 (u, γ)) :=
      (continuousAt_id.prodMk hSolveD.continuousAt).tendsto.trans (by simp [hsolve])
    have he := hactual.and (hnear.eventually hopt)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hf
    obtain ⟨hwS, hwH, hwG⟩ := hf
    change (J ∘ endpoint) u ≤ (J ∘ endpoint) w
    rw [Function.comp_apply, Function.comp_apply, hEnd₀]
    exact hw.2 hwS hw.1 (by simpa only [Function.comp_apply, hEnd₀] using hwH) hwG
  obtain ⟨α, l, μ, hα, hμ, hcomp, hsupp, hstat⟩ :=
    exists_normal_pathConstraint_multipliers_on_convex hS hu hHF hR' hRmem hJF hGF hSafe hLoc hIn
  let n (q : Ω) := Dg (q, γ (κ q))
  let terminal := α • J' + l.comp H'
  have hn : Continuous n := hDg.comp (continuous_id.prodMk (γ.continuous.comp κ.continuous))
  obtain ⟨p, hp, hpair⟩ := exists_pathConstraintAdjoint_pairing_of_intervalIntegrable
    hT κ κ.continuous n hn μ A hAint terminal b variation hb hvar
  have hmin (w : MeasurableControl T V) (hw : w ∈ S) :
      0 ≤ ∫ t, p t (b (w - u) t) ∂ν := by
    rw [← hpair (w - u)]
    simpa only [terminal, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      dEndpoint, ContinuousMap.evalCLM_apply, dF, pathReadoutDerivative_apply, n] using hstat w hw
  let ur (t : ℝ) : U := ⟨u (proj t), hu (proj t)⟩
  have hur : Measurable ur :=
    (u.stronglyMeasurable.measurable.comp continuous_projIcc.measurable).subtype_mk
  let F₁ (t : ℝ) (w : U) := p t (B t ((w : V) - u (proj t)))
  have hF₁ (w : U) : Integrable (fun t ↦ F₁ t w) ν := by
    let d (t : ℝ) := (w : V) - u (proj t)
    have hd : StronglyMeasurable d := stronglyMeasurable_const.sub
      (u.stronglyMeasurable.comp_measurable continuous_projIcc.measurable)
    have hBd : StronglyMeasurable (fun t ↦ B t (d t)) :=
      (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hBmeas.prodMk hd)
    apply (hp.integrable.norm.mul_const (M * (‖(w : V)‖ + ‖u‖))).mono'
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hp.integrable.aestronglyMeasurable.prodMk hBd.aestronglyMeasurable)
    · apply Eventually.of_forall
      intro t
      have hd' := (norm_sub_le (w : V) (u (proj t))).trans
        (add_le_add (le_refl _) (u.norm_apply_le (proj t)))
      exact (p t).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left
        (((B t).le_opNorm _).trans (mul_le_mul (hBnorm t) hd' (norm_nonneg _) hM)) (norm_nonneg _))
  have hF₁₀ (t : ℝ) : F₁ t (ur t) = 0 := by simp [F₁, ur]
  have hlinear : ∀ᵐ t ∂ν, ∀ w : U, F₁ t (ur t) ≤ F₁ t w := by
    apply ae_hamiltonian_minimizing_of_integral_minimizing F₁ ur hur
      ((integrable_const (0 : ℝ)).congr (Eventually.of_forall fun t ↦ (hF₁₀ t).symm)) hF₁
      (Eventually.of_forall fun t ↦ (p t).continuous.comp
        ((B t).continuous.comp (continuous_subtype_val.sub continuous_const)))
    intro w hw
    simp only [hF₁₀, integral_zero]
    let wI (t : Icc (0 : ℝ) T) : V := w t
    have hwI : StronglyMeasurable wI :=
      (measurable_subtype_coe.comp (hw.comp measurable_subtype_coe)).stronglyMeasurable
    obtain ⟨C, hC⟩ := hUc.isBounded.exists_norm_le
    let v := MeasurableControl.ofFunction wI hwI ⟨C, fun t ↦ hC _ (w t).property⟩
    have hv : v ∈ S := fun t ↦ (w t).property
    apply (hmin v hv).trans_eq
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    simp [F₁, b, v, wI, proj, projIcc_of_mem hT ht]
  have hG₀ (q : Ω) : (F ∘ solve) u q = g (q, γ (κ q)) := by
    change pathReadout κ g hg (solve u) q = _
    rw [hsolve, pathReadout_apply]
  refine ⟨α, l, μ, p, hα, hμ, ?_, ?_, hp, ?_⟩
  · simpa only [hG₀] using hcomp
  · simpa only [hG₀] using hsupp
  filter_upwards [hlinear] with t ht
  dsimp only
  intro hc w hw
  let s := proj t
  have hB : HasFDerivAt (fun w ↦ D.field (s, w, γ s)) (B t) (u s) := by
    have he : HasFDerivAt (fun w ↦ (w, γ s)) (ContinuousLinearMap.inl ℝ V E) (u s) := by
      simpa only [ContinuousLinearMap.inl, id_eq] using
        (hasFDerivAt_id (u s)).prodMk (hasFDerivAt_const (γ s) (u s))
    exact (D.hasFDerivAt_field s (u s, γ s)).comp (u s) he
  have hD' : HasFDerivAt (fun w ↦ p t (D.field (s, w, γ s))) ((p t).comp (B t)) (u s) :=
    (p t).hasFDerivAt.comp (u s) hB
  have hh := convex_supporting_derivative_on hc (hu s) hw hD'
  have hle : 0 ≤ p t (B t (w - u s)) := by simpa only [hF₁₀, F₁] using ht ⟨w, hw⟩
  exact (le_add_of_nonneg_right hle).trans hh

/-- Normal necessity for an actual nonlinear Mayer optimum with bounded
measurable controls in a compact convex set. A two-sided slice supplies the
endpoint correction and a feasible radial direction decreases the active
path constraints. The nominal state Jacobian is continuous. Convexity
of the Hamiltonian on the control set gives its pointwise minimum. -/
theorem exists_normal_measurablePathConstraintPMP
    (hT : 0 ≤ T) (x₀ : E) (u : MeasurableControl T V) (γ : C(Icc (0 : ℝ) T, E))
    (hγ : D.IsMeasurableTrajectory hT x₀ u γ)
    (U : Set V) (hUc : IsCompact U) (hUcv : Convex ℝ U) (hu : ∀ t, u t ∈ U)
    (hA : Continuous (D.measurableStateCoefficient hT u γ))
    (κ : C(Ω, Icc (0 : ℝ) T)) (g : Ω × E → ℝ) (hg : Continuous g)
    (Dg : Ω × E → E →L[ℝ] ℝ) (hDg : Continuous Dg)
    (hgd : ∀ q x, HasFDerivAt (fun y ↦ g (q, y)) (Dg (q, x)) x)
    (J : E → ℝ) (H : E → Y) (J' : E →L[ℝ] ℝ) (H' : E →L[ℝ] Y)
    (hJ : HasFDerivAt J J' (γ ⟨T, hT, le_rfl⟩))
    (hH : HasStrictFDerivAt H H' (γ ⟨T, hT, le_rfl⟩))
    (hfeas : ∀ q, g (q, γ (κ q)) ≤ 0)
    (hopt : ∀ᶠ z : MeasurableControl T V × C(Icc (0 : ℝ) T, E) in 𝓝 (u, γ),
      (∀ t, z.1 t ∈ U) → D.IsMeasurableTrajectory hT x₀ z.1 z.2 →
      H (z.2 ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) →
      (∀ q, g (q, z.2 (κ q)) ≤ 0) → J (γ ⟨T, hT, le_rfl⟩) ≤ J (z.2 ⟨T, hT, le_rfl⟩))
    (R : Y →L[ℝ] MeasurableControl T V)
    (hRmem : ∀ᶠ y in 𝓝 (0 : Y), ∀ t, (u + R y) t ∈ U)
    (hR : ∀ y, ∃ v, D.IsMeasurableVariation hT u γ (R y) v ∧ H' (v ⟨T, hT, le_rfl⟩) = y)
    (hinward : ∃ w v, (∀ t, w t ∈ U) ∧ D.IsMeasurableVariation hT u γ (w - u) v ∧
      H' (v ⟨T, hT, le_rfl⟩) = 0 ∧
      ∀ q, g (q, γ (κ q)) = 0 → Dg (q, γ (κ q)) (v (κ q)) < 0) :
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure Ω) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ q, g (q, γ (κ q)) ∂μ) = 0 ∧
      μ {q | g (q, γ (κ q)) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint Ω T hT κ (fun q ↦ Dg (q, γ (κ q))) μ
        (D.measurableStateCoefficient hT u γ) (α • J' + l.comp H') p ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        let s := projIcc 0 T hT t
        let Hamiltonian := fun w : V ↦ p t (D.field (s, w, γ s))
        ConvexOn ℝ U Hamiltonian → ∀ w ∈ U, Hamiltonian (u s) ≤ Hamiltonian w := by
  have h := D.exists_normal_measurablePathConstraintPMP_measurableState hT x₀ u γ hγ U hUc hUcv hu
    κ g hg Dg hDg hgd J H J' H' hJ hH hfeas hopt R hRmem hR hinward
  exact (fun (_ : SecondCountableTopology Ω)
    (_ : Continuous (D.measurableStateCoefficient hT u γ)) ↦ h) inferInstance hA

end SmoothControlDynamics

end OptimalControl

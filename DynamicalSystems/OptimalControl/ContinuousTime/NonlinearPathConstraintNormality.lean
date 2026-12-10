/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.Convex.MeasureInequalityMultipliers
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Normal multipliers for nonlinear problems with compact path constraints

A surjective endpoint derivative permits exact local equality corrections.
A uniform inward direction for the linearized path constraint makes
strictly inward comparison curves feasible and supplies a positive cost
multiplier. The path multiplier is a finite measure supported on the
active constraints.
-/

@[expose] public section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace OptimalControl

variable {X Y τ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {x : X} {H : X → Y} {DH : X →L[ℝ] Y}

/-- Every tangent direction in the kernel of a surjective endpoint
derivative has a genuine equality-feasible comparison curve. -/
theorem exists_endpointLevel_curve
    (hH : HasStrictFDerivAt H DH x) (hSurj : Function.Surjective DH)
    {d : X} (hd : DH d = 0) :
    ∃ γ : ℝ → X, γ 0 = x ∧ HasDerivAt γ d 0 ∧
      ∀ᶠ h in 𝓝 (0 : ℝ), H (γ h) = H x := by
  let w : DH.ker := ⟨d, hd⟩
  have hr := DH.range_eq_top_of_surjective hSurj
  let F := hH.implicitFunction H DH hr (H x)
  let γ (t : ℝ) := F (t • w)
  have heq : F 0 = x := hH.implicitFunction_apply_image hr
  have hγ₀ : γ 0 = x := by simpa [γ] using heq
  have hline : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hF : HasFDerivAt F DH.ker.subtypeL ((0 : ℝ) • w) := by
    rw [zero_smul]
    exact (hH.to_implicitFunction hr).hasFDerivAt
  have hγ : HasDerivAt γ d 0 := by
    change HasDerivAt (F ∘ fun t : ℝ ↦ t • w) (DH.ker.subtypeL w) 0
    exact hF.comp_hasDerivAt (0 : ℝ) hline
  have hT : Tendsto (fun t : ℝ ↦ (H x, t • w)) (𝓝 0) (𝓝 (H x, 0)) := by
    simpa only [zero_smul] using
      (tendsto_const_nhds.prodMk_nhds (hline.continuousAt.tendsto)
        : Tendsto _ _ (𝓝 (H x, (0 : ℝ) • w)))
  exact ⟨γ, hγ₀, hγ, hT.eventually (hH.map_implicitFunction_eq hr)⟩

variable [TopologicalSpace τ] [CompactSpace τ]
  {J : X → ℝ} {DJ : X →L[ℝ] ℝ}
  {G : X → C(τ, ℝ)} {DG : X →L[ℝ] C(τ, ℝ)}

omit [CompleteSpace X] [FiniteDimensional ℝ Y] in
/-- Uniform strict slack along a differentiable one-sided comparison curve
induces first-order cost monotonicity on the constrained set. -/
theorem costDerivative_nonneg_of_uniformInward_curve
    {S : Set X} (hJ : HasFDerivAt J DJ x) (hG : HasFDerivAt G DG x)
    (hg : G x ≤ 0) (hopt : IsLocalMinOn J {y | y ∈ S ∧ G y ≤ 0} x)
    {d : X} {γ : ℝ → X} (hγ₀ : γ 0 = x) (hγ : HasDerivAt γ d 0)
    (hγS : ∀ᶠ h in 𝓝[Set.Ioi 0] 0, γ h ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (hslack : ∀ t, G x t + DG d t ≤ -δ) :
    0 ≤ DJ d := by
  have hG' : HasDerivAt (fun s : ℝ ↦ G (γ s)) (DG d) 0 :=
    (show HasFDerivAt G DG (γ 0) by rw [hγ₀]; exact hG).comp_hasDerivAt (0 : ℝ) hγ
  have hJ' : HasDerivAt (fun s : ℝ ↦ J (γ s)) (DJ d) 0 :=
    (show HasFDerivAt J DJ (γ 0) by rw [hγ₀]; exact hJ).comp_hasDerivAt (0 : ℝ) hγ
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), ‖G (γ s) - G x - s • DG d‖ ≤ (δ / 2) * ‖s‖ := by
    simpa only [hγ₀, sub_zero] using hG'.isLittleO.bound (show 0 < δ / 2 by positivity)
  have hγG : ∀ᶠ s in 𝓝[Set.Ioi 0] (0 : ℝ), G (γ s) ≤ 0 := by
    have hpositive : ∀ᶠ s in 𝓝[Set.Ioi 0] (0 : ℝ), (0 : ℝ) < s := self_mem_nhdsWithin
    have hlt : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 := eventually_lt_nhds zero_lt_one
    filter_upwards [hpositive, hlt.filter_mono nhdsWithin_le_nhds,
      hsmall.filter_mono nhdsWithin_le_nhds] with s hs0 hs1 hb
    intro t
    have he := (ContinuousMap.norm_coe_le_norm (G (γ s) - G x - s • DG d) t).trans hb
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_of_nonneg hs0.le] at he
    have he' := (le_abs_self _).trans he
    have h1 : (1 - s) * G x t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1.le) (hg t)
    have h2 := mul_le_mul_of_nonneg_left (hslack t) hs0.le
    change G (γ s) t ≤ 0
    nlinarith
  have hmin : IsLocalMinOn (fun s : ℝ ↦ J (γ s)) (Ioi 0) 0 := by
    have hT : Tendsto γ (𝓝[Set.Ioi 0] 0) (𝓝 x) := by
      simpa only [hγ₀] using hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hs : ∀ᶠ s in 𝓝[Set.Ioi 0] 0, γ s ∈ {y | y ∈ S ∧ G y ≤ 0} := by
      filter_upwards [hγS, hγG] with s hs hg'
      exact ⟨hs, hg'⟩
    have hwithin := tendsto_nhdsWithin_iff.2 ⟨hT, hs⟩
    change ∀ᶠ s in 𝓝[Set.Ioi 0] (0 : ℝ), J (γ 0) ≤ J (γ s)
    simpa only [hγ₀] using hwithin.eventually hopt
  have htangent : (1 : ℝ) ∈ posTangentConeAt (Ioi 0) 0 := by
    have : (𝓝[Set.Ioi 0] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hevent : ∀ᶠ s in 𝓝[Set.Ioi 0] (0 : ℝ), s ∈ Ioi 0 := self_mem_nhdsWithin
    exact one_mem_posTangentConeAt_iff_frequently.2 hevent.frequently
  simpa using hmin.hasFDerivWithinAt_nonneg hJ'.hasFDerivAt.hasFDerivWithinAt htangent

/-- Uniform strict slack in the linearization implies forward feasibility
of an actual equality-corrected curve. Consequently every such direction
has nonnegative first-order cost. -/
theorem costDerivative_nonneg_of_uniformInward
    (hH : HasStrictFDerivAt H DH x) (hSurj : Function.Surjective DH)
    (hJ : HasFDerivAt J DJ x) (hG : HasFDerivAt G DG x)
    (hg : G x ≤ 0)
    (hopt : IsLocalMinOn J {y | H y = H x ∧ G y ≤ 0} x)
    {d : X} (hd : DH d = 0) {δ : ℝ} (hδ : 0 < δ)
    (hslack : ∀ t, G x t + DG d t ≤ -δ) :
    0 ≤ DJ d := by
  obtain ⟨γ, hγ₀, hγ, hγH⟩ := exists_endpointLevel_curve hH hSurj hd
  exact costDerivative_nonneg_of_uniformInward_curve hJ hG hg hopt hγ₀ hγ
    (hγH.filter_mono nhdsWithin_le_nhds) hδ hslack

variable [T2Space τ] [MeasurableSpace τ] [BorelSpace τ]

/-- At a nonlinear local minimum with a surjective endpoint derivative and
a uniform inward path direction in its kernel, the cost multiplier is
positive. The endpoint multiplier is a continuous covector. The finite
state-constraint multiplier measure is supported on the active path set. -/
theorem exists_normal_pathConstraint_multipliers
    (hH : HasStrictFDerivAt H DH x) (hSurj : Function.Surjective DH)
    (hJ : HasFDerivAt J DJ x) (hG : HasFDerivAt G DG x)
    (hg : G x ≤ 0)
    (hopt : IsLocalMinOn J {y | H y = H x ∧ G y ≤ 0} x)
    (hStrict : ∃ d : X, DH d = 0 ∧ ∃ δ > 0, ∀ t, G x t + DG d t ≤ -δ) :
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure τ), 0 < α ∧ IsFiniteMeasure μ ∧
      (∫ t, G x t ∂μ) = 0 ∧ μ {t | G x t ≠ 0} = 0 ∧
      ∀ d : X, α * DJ d + l (DH d) + (∫ t, DG d t ∂μ) = 0 := by
  let S : Set X := {d | DH d = 0}
  let g (d : X) := G x + DG d
  obtain ⟨v, hv, δ, hδ, hvG⟩ := hStrict
  have hlin (d : X) (hd : d ∈ S) (hdG : g d ≤ 0) : DJ 0 ≤ DJ d := by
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
    have hker : DH (w e) = 0 := by
      change DH d = 0 at hd
      simp only [w, map_add, map_smul, hd, hv, smul_zero, add_zero]
    have hV (t : τ) : G x t + DG (w e) t ≤ -(e * δ) := by
      calc
        G x t + DG (w e) t = (1 - e) * (G x t + DG d t) + e * (G x t + DG v t) := by
          simp only [w, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
            smul_eq_mul]
          ring
        _ ≤ (1 - e) * 0 + e * -δ := add_le_add
          (mul_le_mul_of_nonneg_left (hdG t) (sub_nonneg.mpr he'.le))
          (mul_le_mul_of_nonneg_left (hvG t) he.le)
        _ = -(e * δ) := by ring
    exact costDerivative_nonneg_of_uniformInward hH hSurj hJ hG hg hopt
      hker (mul_pos he hδ) hV
  have hzero : (0 : X) ∈ S := map_zero DH
  have hGzero : g 0 = G x := by simp [g]
  obtain ⟨α, Λ, hα, hne, hΛ, hcomp, hmin⟩ :=
    ConvexProgramming.exists_continuousInequality_functional_of_mixing S DJ g 0 hzero
      (hGzero ▸ hg) (by
        intro u hu v hv a b ha hb hab
        change DH u = 0 at hu
        change DH v = 0 at hv
        refine ⟨a • u + b • v, ?_, ?_, ?_⟩
        · change DH (a • u + b • v) = 0
          simp only [map_add, map_smul, hu, hv, smul_zero, add_zero]
        · simp only [map_add, map_smul, smul_eq_mul, le_refl]
        · intro t
          simp only [g, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
            smul_eq_mul]
          nlinarith [congrArg (fun q : ℝ ↦ q * G x t) hab]) hlin
  let μ := PositiveFunctional.measure Λ hΛ
  have : IsFiniteMeasure μ := inferInstance
  have hi (f : C(τ, ℝ)) : (∫ t, f t ∂μ) = Λ f := PositiveFunctional.integral_eq Λ hΛ f
  have hpos : 0 < α := ConvexProgramming.costMultiplier_pos_of_uniform_slater S DJ g 0 α μ
    hα (hne.imp id (PositiveFunctional.ne_zero_of_ne_zero Λ hΛ))
    (fun z hz ↦ by rw [hi]; exact hmin z hz) ⟨v, hv, δ, hδ, hvG⟩
  have hcomp' : Λ (G x) = 0 := hGzero ▸ hcomp
  have hcompμ : (∫ t, G x t ∂μ) = 0 := (hi _).trans hcomp'
  let L : X →L[ℝ] ℝ := α • DJ + Λ.comp DG
  have hLnonneg {d : X} (hd : DH d = 0) : 0 ≤ L d := by
    have h := hmin d hd
    simpa only [map_zero, mul_zero, g, map_add, hcomp', zero_add, L,
      add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply] using h
  have hL {d : X} (hd : DH d = 0) : L d = 0 := by
    have hp := hLnonneg hd
    have hn := hLnonneg (d := -d) (by simp only [map_neg, hd, neg_zero])
    rw [map_neg] at hn
    linarith
  obtain ⟨R₀, hR₀⟩ := DH.toLinearMap.exists_rightInverse_of_surjective
    (DH.range_eq_top_of_surjective hSurj)
  let R : Y →L[ℝ] X := ⟨R₀, R₀.continuous_of_finiteDimensional⟩
  have hR (y : Y) : DH (R y) = y := LinearMap.congr_fun hR₀ y
  let l : Y →L[ℝ] ℝ := -(L.comp R)
  refine ⟨α, l, μ, hpos, inferInstance, hcompμ,
    ConvexProgramming.measure_inactive_eq_zero μ _ hg hcompμ, fun d ↦ ?_⟩
  have hker : DH (d - R (DH d)) = 0 := by
    rw [map_sub, hR (DH d), sub_self]
  have h := hL hker
  rw [map_sub] at h
  simp only [hi, l, neg_apply, ContinuousLinearMap.comp_apply]
  change α * DJ d + (-L (R (DH d))) + Λ (DG d) = 0
  change α * DJ d + Λ (DG d) - L (R (DH d)) = 0 at h
  linarith


omit [T2Space τ] [MeasurableSpace τ] [BorelSpace τ] in
/-- On a compact path index, a continuous direction that decreases each
active constraint can be scaled to yield uniform strict slack in the
linearized constraints. -/
theorem exists_uniformSlack_of_activeInward
    (g h : C(τ, ℝ)) (hg : g ≤ 0) (hactive : ∀ t, g t = 0 → h t < 0) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ t, g t + c * h t ≤ -δ := by
  let B : Set τ := {t | 0 ≤ h t}
  have hB : IsCompact B := (isClosed_le continuous_const h.continuous).isCompact
  obtain ⟨c, hc, hshift⟩ : ∃ c > (0 : ℝ), ∀ t, g t + c * h t < 0 := by
    by_cases hne : B.Nonempty
    · obtain ⟨b, hb, hmax⟩ := hB.exists_isMaxOn hne g.continuous.continuousOn
      have hb₀ : 0 ≤ h b := hb
      have hbg : g b < 0 := lt_of_le_of_ne (hg b) fun he ↦ not_lt_of_ge hb₀ (hactive b he)
      let c := (-g b) / (‖h‖ + 1)
      have hd : 0 < ‖h‖ + 1 := by positivity
      have hc : 0 < c := div_pos (neg_pos.mpr hbg) hd
      refine ⟨c, hc, fun t ↦ ?_⟩
      by_cases ht : t ∈ B
      · have hm := isMaxOn_iff.mp hmax t ht
        have hbound := (le_abs_self (h t)).trans (ContinuousMap.norm_coe_le_norm h t)
        have hmul := mul_le_mul_of_nonneg_left hbound hc.le
        have hce : c * (‖h‖ + 1) = -g b := div_mul_cancel₀ _ hd.ne'
        nlinarith
      · have hn : h t < 0 := lt_of_not_ge ht
        exact add_neg_of_nonpos_of_neg (hg t) (mul_neg_of_pos_of_neg hc hn)
    · refine ⟨1, one_pos, fun t ↦ ?_⟩
      have hn : h t < 0 := lt_of_not_ge fun ht ↦ hne ⟨t, ht⟩
      exact add_neg_of_nonpos_of_neg (hg t) (mul_neg_of_pos_of_neg one_pos hn)
  by_cases hn : Nonempty τ
  · have hc' : Continuous (fun t ↦ g t + c * h t) :=
      g.continuous.add (continuous_const.mul h.continuous)
    obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc'.continuousOn
    refine ⟨c, -(g t + c * h t), hc, neg_pos.mpr (hshift t), fun s ↦ ?_⟩
    rw [neg_neg]
    exact isMaxOn_iff.mp ht s (mem_univ _)
  · exact ⟨c, 1, hc, one_pos, fun t ↦ (hn ⟨t⟩).elim⟩

/-- A direction tangent to the nonlinear endpoint level that strictly
decreases the active path constraints is enough for normal measure
multipliers. Compactness supplies the uniform inward condition. -/
theorem exists_normal_pathConstraint_multipliers_of_activeInward
    (hH : HasStrictFDerivAt H DH x) (hSurj : Function.Surjective DH)
    (hJ : HasFDerivAt J DJ x) (hG : HasFDerivAt G DG x)
    (hg : G x ≤ 0)
    (hopt : IsLocalMinOn J {y | H y = H x ∧ G y ≤ 0} x)
    (hStrict : ∃ d : X, DH d = 0 ∧ ∀ t, G x t = 0 → DG d t < 0) :
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure τ), 0 < α ∧ IsFiniteMeasure μ ∧
      (∫ t, G x t ∂μ) = 0 ∧ μ {t | G x t ≠ 0} = 0 ∧
      ∀ d : X, α * DJ d + l (DH d) + (∫ t, DG d t ∂μ) = 0 := by
  obtain ⟨d, hd, hdec⟩ := hStrict
  obtain ⟨c, δ, _, hδ, hslack⟩ := exists_uniformSlack_of_activeInward (G x) (DG d) hg hdec
  refine exists_normal_pathConstraint_multipliers hH hSurj hJ hG hg hopt
    ⟨c • d, by rw [map_smul, hd, smul_zero], δ, hδ, fun t ↦ ?_⟩
  simpa only [map_smul, ContinuousMap.smul_apply, smul_eq_mul] using hslack t

end OptimalControl

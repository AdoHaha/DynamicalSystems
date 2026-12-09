/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory.Picard
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weighted Picard contraction for integrable Lipschitz coefficients

An exponential weight makes the Picard operator contractive on an entire
finite interval. The integrable spatial Lipschitz coefficient need not be
uniformly bounded and its integral can be arbitrarily large.
-/

public section

open Set Filter MeasureTheory Function
open scoped Interval NNReal Topology

namespace DynamicalSystems

private theorem integral_mul_exp_primitive
    {a b : ℝ} (hab : a ≤ b) {L : ℝ → ℝ} (hL : IntervalIntegrable L volume a b)
    (hL0 : 0 ≤ᵐ[volume.restrict (Ioc a b)] L) :
    (∫ s in a..b, L s * Real.exp (2 * ∫ r in a..s, L r)) =
      (Real.exp (2 * ∫ r in a..b, L r) - 1) / 2 := by
  let B (s : ℝ) := 2 * ∫ r in a..s, L r
  let E (s : ℝ) := Real.exp (B s)
  let J := Icc 0 (2 * ∫ r in a..b, L r)
  have hB : AbsolutelyContinuousOnInterval B a b :=
    (hL.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul 2
  have hmap : MapsTo B (uIcc a b) J := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hsub : Ioc a t ⊆ Ioc a b := Ioc_subset_Ioc le_rfl ht.2
    have hL0t := ae_mono (Measure.restrict_mono_set volume hsub) hL0
    have hnonneg : 0 ≤ ∫ s in a..t, L s := by
      rw [intervalIntegral.integral_of_le ht.1]
      exact integral_nonneg_of_ae hL0t
    exact ⟨mul_nonneg (by norm_num) hnonneg, mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hL0 hL) (by norm_num)⟩
  have hexp : ContDiffOn ℝ 1 Real.exp J := Real.contDiff_exp.contDiffOn
  obtain ⟨_, hK⟩ := hexp.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hE : AbsolutelyContinuousOnInterval E a b :=
    hK.comp_absolutelyContinuousOnInterval hmap hB
  have hder : deriv E =ᵐ[volume.restrict (Ioc a b)] (fun s ↦ 2 * (L s * E s)) := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    filter_upwards [hL.ae_hasDerivAt_integral] with s hs hsi
    have hB' : HasDerivAt B (2 * L s) s :=
      (hs (uIcc_of_le hab ▸ (Ioc_subset_Icc_self hsi)) a left_mem_uIcc).const_mul 2
    change deriv (Real.exp ∘ B) s = _
    rw [((Real.hasDerivAt_exp (B s)).comp s hB').deriv]
    simp only [E]
    ring
  have heq := hE.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab, integral_congr_ae hder,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul] at heq
  change (∫ s in a..b, L s * E s) = (E b - 1) / 2
  have hEa : E a = 1 := by simp [E, B]
  linarith


/-- The Carathéodory integral equation has a unique continuous solution on an
entire finite interval under an integrable global spatial Lipschitz bound.
This constructs the solution without any smallness condition on the
integral of that bound. -/
theorem exists_unique_caratheodory_solution_on_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (L : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (x₀ : E)
    (h_int : ∀ γ : C(Icc a b, E),
      IntervalIntegrable (fun s ↦ f s (γ (projIcc a b hab s))) volume a b)
    (hL : IntervalIntegrable L volume a b)
    (hL0 : 0 ≤ᵐ[volume.restrict (Ioc a b)] L)
    (hlip : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ x y, ‖f s x - f s y‖ ≤ L s * ‖x - y‖) :
    ∃! γ : C(Icc a b, E),
      IsCaratheodorySolutionOn (fun t ↦ γ (projIcc a b hab t)) f a x₀ (Icc a b) := by
  let I := Icc a b
  let proj := projIcc a b hab
  have ha : a ∈ I := left_mem_Icc.mpr hab
  have hna : Nonempty I := ⟨⟨a, ha⟩⟩
  let w (t : ℝ) := Real.exp (2 * ∫ s in a..t, L s)
  have hwpos (t : ℝ) : 0 < w t := Real.exp_pos _
  have hwcont : ContinuousOn w I := by
    have h := intervalIntegral.continuousOn_primitive_interval' hL (a := a) left_mem_uIcc
    rw [uIcc_of_le hab] at h
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h)
  let W (γ : C(I, E)) : C(I, E) :=
    ⟨fun t ↦ w t • γ t, (hwcont.comp_continuous continuous_subtype_val Subtype.prop).smul
      γ.continuous⟩
  let V (γ : C(I, E)) : C(I, E) :=
    ⟨fun t ↦ (w t)⁻¹ • γ t,
      ((hwcont.inv₀ (fun t _ ↦ (hwpos t).ne')).comp_continuous
        continuous_subtype_val Subtype.prop).smul γ.continuous⟩
  have hWV (γ : C(I, E)) : W (V γ) = γ := by
    ext t
    change w t • ((w t)⁻¹ • γ t) = γ t
    rw [smul_smul, mul_inv_cancel₀ (hwpos t).ne', one_smul]
  have hVW (γ : C(I, E)) : V (W γ) = γ := by
    ext t
    change (w t)⁻¹ • (w t • γ t) = γ t
    rw [smul_smul, inv_mul_cancel₀ (hwpos t).ne', one_smul]
  let P := caratheodoryPicardCM f a b hab a ha x₀ h_int
  let F (γ : C(I, E)) : C(I, E) := V (P (W γ))
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.2
    intro t
    have hsub : Ioc a (t : ℝ) ⊆ Ioc a b := Ioc_subset_Ioc le_rfl t.property.2
    have hlo := ae_mono (Measure.restrict_mono_set volume hsub) hL0
    have hl := ae_mono (Measure.restrict_mono_set volume hsub) hlip
    have hat : a ∈ uIcc a b := left_mem_uIcc
    have hbt : (t : ℝ) ∈ uIcc a b := uIcc_of_le hab ▸ t.property
    have hLt := hL.subinterval hat hbt
    have hf₁ := (h_int (W x)).subinterval hat hbt
    have hf₂ := (h_int (W y)).subinterval hat hbt
    have hwt : ContinuousOn w (uIcc a t) := by
      rw [uIcc_of_le t.property.1]
      exact hwcont.mono (Icc_subset_Icc le_rfl t.property.2)
    have hbound_integrable := (hLt.mul_continuousOn hwt).mul_const (dist x y)
    have hint :
        ‖∫ s in a..(t : ℝ), f s (W x (proj s)) - f s (W y (proj s))‖ ≤
          ∫ s in a..(t : ℝ), L s * w s * dist x y := by
      apply intervalIntegral.norm_integral_le_of_norm_le t.property.1 _ hbound_integrable
      apply (ae_restrict_iff' measurableSet_Ioc).1
      filter_upwards [hlo, hl, ae_restrict_mem measurableSet_Ioc] with s hL0s hLs hs
      have hs' : s ∈ I := ⟨hs.1.le, hs.2.trans t.property.2⟩
      have hW : ‖W x (proj s) - W y (proj s)‖ ≤ w s * dist x y := by
        change ‖w (proj s : ℝ) • x (proj s) - w (proj s : ℝ) • y (proj s)‖ ≤ _
        rw [show proj s = ⟨s, hs'⟩ from projIcc_of_mem hab hs', ← smul_sub, norm_smul,
          Real.norm_of_nonneg (hwpos s).le]
        exact mul_le_mul_of_nonneg_left (by
          rw [← dist_eq_norm]
          exact ContinuousMap.dist_apply_le_dist _) (hwpos s).le
      exact (hLs _ _).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hW hL0s)
    rw [dist_eq_norm]
    change ‖(w t)⁻¹ • P (W x) t - (w t)⁻¹ • P (W y) t‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hwpos t).le)]
    simp only [P, caratheodoryPicardCM_apply, add_sub_add_left_eq_sub]
    rw [← intervalIntegral.integral_sub hf₁ hf₂]
    refine (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (hwpos t).le)).trans ?_
    rw [intervalIntegral.integral_mul_const]
    change (w t)⁻¹ * ((∫ s in a..(t : ℝ), L s * w s) * dist x y) ≤ _
    rw [integral_mul_exp_primitive t.property.1 hLt hlo]
    change (w t)⁻¹ * ((w t - 1) / 2 * dist x y) ≤ 1 / 2 * dist x y
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    rw [inv_mul_eq_div, div_le_iff₀ (hwpos t)]
    linarith
  let p := hcontract.fixedPoint F
  have hp : IsFixedPt F p := hcontract.fixedPoint_isFixedPt
  have hsol (γ : C(I, E)) : IsFixedPt P γ ↔
      IsCaratheodorySolutionOn (fun t ↦ γ (proj t)) f a x₀ I := by
    constructor
    · intro hg t ht
      change γ (proj t) = x₀ + ∫ s in a..t, f s (γ (proj s))
      rw [show proj t = ⟨t, ht⟩ from projIcc_of_mem hab ht]
      exact (congrArg (fun z : C(I, E) ↦ z ⟨t, ht⟩) hg).symm
    · intro hg
      ext t
      have he := hg t t.property
      change γ (proj t) = x₀ + ∫ s in a..(t : ℝ), f s (γ (proj s)) at he
      rw [show proj t = t from projIcc_of_mem hab t.property] at he
      exact he.symm
  refine ⟨W p, (hsol _).mp ?_, fun y hy ↦ ?_⟩
  · have he := congrArg W hp
    change W (V (P (W p))) = W p at he
    rwa [hWV] at he
  · have he : IsFixedPt F (V y) := by
      change V (P (W (V y))) = V y
      rw [hWV, (hsol y).mpr hy]
    exact (hWV y).symm.trans (congrArg W (hcontract.fixedPoint_unique he))

end DynamicalSystems

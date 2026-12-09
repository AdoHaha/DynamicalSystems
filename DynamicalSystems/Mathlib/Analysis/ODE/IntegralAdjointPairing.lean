/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Integral adjoint pairing

The integration-by-parts identity for a linearized Volterra equation uses only
integrable forward and adjoint velocities and their actual primitives.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Interval RealInnerProductSpace Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairing preserves absolute continuity on a finite interval. -/
theorem AbsolutelyContinuousOnInterval.real_inner
    {a b : ℝ} {x p : ℝ → E}
    (hp : AbsolutelyContinuousOnInterval p a b) (hx : AbsolutelyContinuousOnInterval x a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪p t, x t⟫) a b := by
  have hn (f : ℝ → E) (hf : AbsolutelyContinuousOnInterval f a b) :
      AbsolutelyContinuousOnInterval (fun t ↦ ‖f t‖ * ‖f t‖) a b := by
    have := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hf
    exact this.fun_mul this
  have h := ((hn _ (hp.fun_add hx)).fun_sub (hn p hp)).fun_sub (hn x hx)
  convert h.const_mul (1 / 2) using 1
  funext t
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  ring

namespace DynamicalSystems

variable [CompleteSpace E]

/-- Exact integration by parts for the pairing of two Volterra primitives.
The primitives may be given on the interval only. -/
theorem integral_inner_of_volterra
    {a b : ℝ} (hab : a ≤ b) {p x pd xd : ℝ → E}
    (hpd : IntervalIntegrable pd volume a b) (hxd : IntervalIntegrable xd volume a b)
    (hp : ∀ t ∈ Icc a b, p t = p a + ∫ s in a..t, pd s)
    (hx : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, xd s) :
    (∫ t in a..b, ⟪pd t, x t⟫ + ⟪p t, xd t⟫) = ⟪p b, x b⟫ - ⟪p a, x a⟫ := by
  have hac (f g : ℝ → E) (hg : IntervalIntegrable g volume a b)
      (hf : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, g s) :
      AbsolutelyContinuousOnInterval f a b := by
    let N (t : ℝ) := ∫ s in a..t, ‖g s‖
    have hN : AbsolutelyContinuousOnInterval N a b :=
      hg.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hdist (s t : ℝ) (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
        dist (f s) (f t) ≤ dist (N s) (N t) := by
      have h₁ := hg.subinterval left_mem_uIcc hs
      have h₂ := hg.subinterval left_mem_uIcc ht
      rw [dist_eq_norm, hf s (uIcc_of_le hab ▸ hs), hf t (uIcc_of_le hab ▸ ht),
        add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left h₁ h₂,
        Real.dist_eq, show N s - N t = (∫ r in t..s, ‖g r‖) from
          intervalIntegral.integral_interval_sub_left h₁.norm h₂.norm]
      exact intervalIntegral.norm_integral_le_abs_integral_norm
    apply squeeze_zero' ?_ ?_ hN
    · exact Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    rw [eventually_inf_principal]
    filter_upwards with (n, I) hI
    exact Finset.sum_le_sum fun i hi ↦ hdist _ _ (hI.1 i hi).1 (hI.1 i hi).2
  have hder (f g : ℝ → E) (hg : IntervalIntegrable g volume a b)
      (hf : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, g s) :
      ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt f (g t) t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hsub := ae_restrict_of_ae hg.ae_hasDerivAt_integral (s := Ioo a b)
    filter_upwards [hsub, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have htI' : t ∈ Icc a b := Ioo_subset_Icc_self htI
    apply ((ht (uIcc_of_le hab ▸ htI') a left_mem_uIcc).const_add (f a)).congr_of_eventuallyEq
    exact eventuallyEq_of_mem (Icc_mem_nhds htI.1 htI.2) fun t ht ↦ hf t ht
  have hpair := (hac p pd hpd hp).real_inner (hac x xd hxd hx)
  have heq : deriv (fun t ↦ ⟪p t, x t⟫) =ᵐ[volume.restrict (Ioc a b)]
      (fun t ↦ ⟪pd t, x t⟫ + ⟪p t, xd t⟫) := by
    filter_upwards [hder p pd hpd hp, hder x xd hxd hx] with t hp' hx'
    simpa [add_comm] using (hp'.inner ℝ hx').deriv
  rw [← hpair.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact integral_congr_ae heq.symm

/-- Adjoint duality with an integrable forcing term and free initial variation. -/
theorem integral_adjoint_pairing
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E} {r d p x : ℝ → E}
    (hpd : IntervalIntegrable (fun t ↦ -(A t).adjoint (p t) - r t) volume a b)
    (hxd : IntervalIntegrable (fun t ↦ A t (x t) + d t) volume a b)
    (hp : ∀ t ∈ Icc a b, p t = p a + ∫ s in a..t, -(A s).adjoint (p s) - r s)
    (hx : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, A s (x s) + d s) :
    (∫ t in a..b, ⟪p t, d t⟫ - ⟪r t, x t⟫) = ⟪p b, x b⟫ - ⟪p a, x a⟫ := by
  rw [← integral_inner_of_volterra hab hpd hxd hp hx]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [inner_sub_left, inner_neg_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left]
  ring

end DynamicalSystems

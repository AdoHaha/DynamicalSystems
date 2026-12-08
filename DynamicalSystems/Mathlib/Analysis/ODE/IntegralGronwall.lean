/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

/-!
# Integral Grönwall inequality with an integrable time coefficient

The integrating-factor estimate yields uniform dependence estimates for
homogeneous linear integral equations with integrable coefficient maps.
Compactness at a normalized initial value then yields a convergent sequence
of actual solutions, whose limit still solves the same equation.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Interval

/-- Grönwall's inequality with an integrable nonnegative coefficient.
The comparison uses a scalar integral primitive and its exponential
integrating factor. -/
theorem le_mul_exp_of_le_add_intervalIntegral
    {a b C : ℝ} (hab : a ≤ b) {u L : ℝ → ℝ}
    (hL : IntervalIntegrable L volume a b) (hL0 : ∀ t ∈ Icc a b, 0 ≤ L t)
    (hLu : IntervalIntegrable (fun t ↦ L t * u t) volume a b)
    (hu : ∀ t ∈ Icc a b, u t ≤ C + ∫ s in a..t, L s * u s) :
    ∀ t ∈ Icc a b, u t ≤ C * Real.exp (∫ s in a..t, L s) := by
  intro t ht
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have ht' : t ∈ uIcc a b := uIcc_of_le hab ▸ ht
  have ha' : a ∈ uIcc a t := left_mem_uIcc
  let G (x : ℝ) := C + ∫ s in a..x, L s * u s
  let B (x : ℝ) := -(∫ s in a..x, L s)
  have hc : LipschitzWith 0 (fun _ : ℝ ↦ C) :=
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp
  have hG : AbsolutelyContinuousOnInterval G a t :=
    (LipschitzOnWith.absolutelyContinuousOnInterval hc.lipschitzOnWith).add
      ((hLu.subinterval ha ht').absolutelyContinuousOnInterval_intervalIntegral ha')
  have hB : AbsolutelyContinuousOnInterval B a t :=
    ((hL.subinterval ha ht').absolutelyContinuousOnInterval_intervalIntegral ha').neg
  let J := Icc (-(∫ s in a..b, L s)) 0
  have hmap : MapsTo B (uIcc a t) J := by
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    have hL0ae : 0 ≤ᵐ[volume.restrict (Ioc a b)] L :=
      (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall
        fun s hs ↦ hL0 s ⟨hs.1.le, hs.2⟩)
    refine ⟨neg_le_neg (intervalIntegral.integral_mono_interval le_rfl hx.1
      (hx.2.trans ht.2) hL0ae hL), neg_nonpos.mpr ?_⟩
    exact intervalIntegral.integral_nonneg hx.1 fun s hs ↦
      hL0 s ⟨hs.1, hs.2.trans (hx.2.trans ht.2)⟩
  have hexp : ContDiffOn ℝ 1 Real.exp J := Real.contDiff_exp.contDiffOn
  obtain ⟨K, hK⟩ := hexp.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hE := hK.comp_absolutelyContinuousOnInterval hmap hB
  have hGE : AbsolutelyContinuousOnInterval (fun x ↦ G x * Real.exp (B x)) a t :=
    hG.fun_mul hE
  have hder : deriv (fun x ↦ G x * Real.exp (B x)) ≤ᵐ[volume.restrict (Ioc a t)] 0 := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    filter_upwards [hLu.ae_hasDerivAt_integral, hL.ae_hasDerivAt_integral] with x h₁ h₂ hx
    have hxI : x ∈ Icc a b := ⟨hx.1.le, hx.2.trans ht.2⟩
    have hx' : x ∈ uIcc a b := uIcc_of_le hab ▸ hxI
    have hG' : HasDerivAt G (L x * u x) x := (h₁ hx' a ha).const_add C
    have hB' : HasDerivAt B (-L x) x := (h₂ hx' a ha).neg
    have hE' := (Real.hasDerivAt_exp (B x)).comp x hB'
    change deriv (G * (Real.exp ∘ B)) x ≤ 0
    rw [(hG'.mul hE').deriv]
    change L x * u x * Real.exp (B x) + G x * (Real.exp (B x) * -L x) ≤ 0
    rw [show L x * u x * Real.exp (B x) + G x * (Real.exp (B x) * -L x) =
      (L x * u x - L x * G x) * Real.exp (B x) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hu x hxI) (hL0 x hxI)))
      (Real.exp_pos _).le
  have hint : (∫ x in a..t, deriv (fun z ↦ G z * Real.exp (B z)) x) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_nonpos_of_ae hder
  rw [hGE.integral_deriv_eq_sub] at hint
  have hbase : G a * Real.exp (B a) = C := by simp [G, B]
  have hcomparison : G t * Real.exp (B t) ≤ C := by
    change G t * Real.exp (B t) - G a * Real.exp (B a) ≤ 0 at hint
    exact sub_nonpos.mp (hbase ▸ hint)
  apply (hu t ht).trans
  apply (le_div_iff₀ (Real.exp_pos (B t))).2 at hcomparison
  simpa [B, Real.exp_neg, div_inv_eq_mul] using hcomparison


open scoped Topology

namespace DynamicalSystems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial data control the uniform size of a solution of a homogeneous
linear Volterra equation with interval integrable coefficients. -/
theorem norm_le_of_linearIntegralEquation
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E}
    (hA : IntervalIntegrable A volume a b) {x : ℝ → E}
    (hxc : ContinuousOn x (Icc a b))
    (hx : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, A s (x s)) :
    ∀ t ∈ Icc a b, ‖x t‖ ≤ ‖x a‖ * Real.exp (∫ s in a..b, ‖A s‖) := by
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have hAx : IntervalIntegrable (fun s ↦ ‖A s‖ * ‖x s‖) volume a b :=
    hA.norm.mul_continuousOn (uIcc_of_le hab ▸ hxc.norm)
  have hineq (t : ℝ) (ht : t ∈ Icc a b) :
      ‖x t‖ ≤ ‖x a‖ + ∫ s in a..t, ‖A s‖ * ‖x s‖ := by
    conv_lhs => rw [hx t ht]
    exact (norm_add_le _ _).trans (add_le_add_right
      (intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s _ ↦ (A s).le_opNorm (x s))
        (hAx.subinterval ha (uIcc_of_le hab ▸ ht))) _)
  intro t ht
  apply (le_mul_exp_of_le_add_intervalIntegral hab hA.norm (fun s _ ↦ norm_nonneg (A s))
    hAx hineq t ht).trans
  gcongr
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun s ↦ norm_nonneg (A s)) hA.norm



/-- For an interval integrable linear coefficient, integrating its application
to a continuous arc depends Lipschitz-continuously on the arc in uniform norm. -/
theorem lipschitz_linearIntegralEvaluation
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E}
    (hA : IntervalIntegrable A volume a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ K : NNReal, LipschitzWith K
      (fun x : C(Icc a b, E) ↦ ∫ s in a..t, A s (x (projIcc a b hab s))) := by
  let proj := projIcc a b hab
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have ht' : t ∈ uIcc a b := uIcc_of_le hab ▸ ht
  have hAnorm := hA.norm.subinterval ha ht'
  have hnonneg : 0 ≤ ∫ s in a..t, ‖A s‖ :=
    intervalIntegral.integral_nonneg_of_forall ht.1 fun _ ↦ norm_nonneg _
  refine ⟨⟨_, hnonneg⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hEval (z : C(Icc a b, E)) :
      IntervalIntegrable (fun s ↦ A s (z (proj s))) volume a t := by
    have hc : Continuous (fun s ↦ z (proj s)) := z.continuous.comp continuous_projIcc
    have hi := hAnorm.mul_continuousOn hc.norm.continuousOn
    refine hi.mono_fun' ?_ (Eventually.of_forall fun s ↦ (A s).le_opNorm (z (proj s)))
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (F := E)).continuous.comp_aestronglyMeasurable₂
      (hA.subinterval ha ht').def'.aestronglyMeasurable hc.aestronglyMeasurable
  change dist (∫ s in a..t, A s (x (proj s))) (∫ s in a..t, A s (y (proj s))) ≤ _
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hEval x) (hEval y)]
  change ‖∫ s in a..t, A s (x (proj s)) - A s (y (proj s))‖ ≤
    (∫ s in a..t, ‖A s‖) * dist x y
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Eventually.of_forall fun s _ ↦ ?_) (hAnorm.mul_const _)
  rw [← map_sub]
  exact ((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := x) (g := y) (proj s))
    (norm_nonneg _))

/-- A sequence of solutions of the same homogeneous linear integral equation
with normalized initial value admits a uniformly convergent subsequence.
The limit still solves the equation, with normalized initial value. -/
theorem exists_normalized_linearIntegralSolution_limit
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E}
    (hA : IntervalIntegrable A volume a b) (x : ℕ → C(Icc a b, E))
    (hinit : ∀ n, ‖x n ⟨a, left_mem_Icc.mpr hab⟩‖ = 1)
    (hx : ∀ n (t : Icc a b), x n t =
      x n ⟨a, left_mem_Icc.mpr hab⟩ + ∫ s in a..(t : ℝ), A s (x n (projIcc a b hab s))) :
    ∃ (φ : ℕ → ℕ) (y : C(Icc a b, E)), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y) ∧
      ‖y ⟨a, left_mem_Icc.mpr hab⟩‖ = 1 ∧
      ∀ t : Icc a b, y t =
        y ⟨a, left_mem_Icc.mpr hab⟩ + ∫ s in a..(t : ℝ), A s (y (projIcc a b hab s)) := by
  let a₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  let proj := projIcc a b hab
  let x₀ (n : ℕ) := x n a₀
  let K := Real.exp (∫ s in a..b, ‖A s‖)
  have hK : 0 < K := Real.exp_pos _
  have hx₀ (n : ℕ) : x₀ n ∈ Metric.sphere (0 : E) 1 := by
    simpa [Metric.mem_sphere, x₀] using hinit n
  obtain ⟨y₀, hy₀, φ, hφ, hsub⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hx₀
  have hEval (z : C(Icc a b, E)) :
      IntervalIntegrable (fun s ↦ A s (z (proj s))) volume a b := by
    have hc : Continuous (fun s ↦ z (proj s)) := z.continuous.comp continuous_projIcc
    refine (hA.norm.mul_continuousOn hc.norm.continuousOn).mono_fun' ?_
      (Eventually.of_forall fun s ↦ (A s).le_opNorm (z (proj s)))
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (F := E)).continuous.comp_aestronglyMeasurable₂
      hA.def'.aestronglyMeasurable hc.aestronglyMeasurable
  have hdist (i j : ℕ) : dist (x i) (x j) ≤ K * dist (x₀ i) (x₀ j) := by
    apply (ContinuousMap.dist_le (by positivity)).2
    intro t
    let d (s : ℝ) := x i (proj s) - x j (proj s)
    have hd : Continuous d := ((x i).continuous.comp continuous_projIcc).sub
      ((x j).continuous.comp continuous_projIcc)
    have hda : d a = x₀ i - x₀ j := by simp [d, proj, x₀, a₀]
    have hdeq (s : ℝ) (hs : s ∈ Icc a b) : d s = d a + ∫ τ in a..s, A τ (d τ) := by
      have ha : a ∈ uIcc a b := left_mem_uIcc
      have hs' : s ∈ uIcc a b := uIcc_of_le hab ▸ hs
      simp only [d, proj, projIcc_of_mem hab hs, hda, map_sub,
        intervalIntegral.integral_sub ((hEval (x i)).subinterval ha hs')
          ((hEval (x j)).subinterval ha hs')]
      rw [hx i ⟨s, hs⟩, hx j ⟨s, hs⟩]
      abel
    have h := norm_le_of_linearIntegralEquation hab hA hd.continuousOn hdeq t t.property
    simpa [d, proj, projIcc_of_mem hab t.property, hda, K, dist_eq_norm, mul_comm] using h
  have hcauchy : CauchySeq (x ∘ φ) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.1 (hsub.cauchySeq) (ε / K) (div_pos hε hK)
    refine ⟨N, fun i hi j hj ↦ (hdist (φ i) (φ j)).trans_lt ?_⟩
    have h := mul_lt_mul_of_pos_left (hN i hi j hj) hK
    rwa [mul_div_cancel₀ _ hK.ne'] at h
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcont_eval (t : Icc a b) : Continuous (fun z : C(Icc a b, E) ↦ z t) :=
    continuous_eval_const t
  have hyinit : y a₀ = y₀ := tendsto_nhds_unique
    ((hcont_eval a₀).continuousAt.tendsto.comp hy) hsub
  refine ⟨φ, y, hφ, hy, ?_, fun t ↦ ?_⟩
  · simpa [a₀, hyinit, Metric.mem_sphere] using hy₀
  · obtain ⟨_, hI⟩ := lipschitz_linearIntegralEvaluation hab hA t.property
    exact tendsto_nhds_unique ((hcont_eval t).continuousAt.tendsto.comp hy)
      ((((hcont_eval a₀).add hI.continuous).continuousAt.tendsto.comp hy).congr
        fun n ↦ (hx (φ n) t).symm)


/-- A nonzero solution of a homogeneous linear integral equation with
integrable coefficients never vanishes. This applies the forward estimate
after changing the base point and reversing time. -/
theorem linearIntegralEquation_ne_zero_of_initial_ne_zero
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E}
    (hA : IntervalIntegrable A volume a b) {x : ℝ → E}
    (hxc : ContinuousOn x (Icc a b))
    (hx : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, A s (x s))
    (hinit : x a ≠ 0) : ∀ t ∈ Icc a b, x t ≠ 0 := by
  intro t ht hxt
  let Ar (s : ℝ) := -A (-s)
  let xr (s : ℝ) := x (-s)
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have ht' : t ∈ uIcc a b := uIcc_of_le hab ▸ ht
  have hAr : IntervalIntegrable Ar volume (-t) (-a) :=
    ((IntervalIntegrable.iff_comp_neg (by finiteness)).1 (hA.subinterval ht' ha)).neg
  have hxr : ContinuousOn xr (Icc (-t) (-a)) :=
    hxc.comp continuous_neg.continuousOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hAx : IntervalIntegrable (fun s ↦ A s (x s)) volume a b := by
    have hc : ContinuousOn x (uIcc a b) := uIcc_of_le hab ▸ hxc
    refine (hA.norm.mul_continuousOn hc.norm).mono_fun' ?_
      (Eventually.of_forall fun s ↦ (A s).le_opNorm (x s))
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (F := E)).continuous.comp_aestronglyMeasurable₂
      hA.def'.aestronglyMeasurable
      ((hc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
  have hsys : IsCaratheodorySolutionOn x (fun s ↦ A s) a (x a) (Icc a b) := hx
  have hbase := hsys.change_basePoint ⟨le_rfl, hab⟩ ht fun i hi j hj ↦
    hAx.subinterval (uIcc_of_le hab ▸ hi) (uIcc_of_le hab ▸ hj)
  have hreversed (s : ℝ) (hs : s ∈ Icc (-t) (-a)) :
      xr s = xr (-t) + ∫ z in (-t)..s, Ar z (xr z) := by
    have hs' : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have heq : (∫ z in (-t)..s, A (-z) (x (-z))) = ∫ z in (-s)..t, A z (x z) := by
      simpa only [neg_neg] using (intervalIntegral.integral_comp_neg
        (f := fun z ↦ A z (x z)) (a := -t) (b := s))
    simp only [Ar, xr, neg_neg, neg_apply, intervalIntegral.integral_neg]
    rw [heq, ← intervalIntegral.integral_symm]
    exact hbase (-s) hs'
  have hend : (-a) ∈ Icc (-t) (-a) := right_mem_Icc.mpr (neg_le_neg ht.1)
  have hbound := norm_le_of_linearIntegralEquation (neg_le_neg ht.1)
    hAr hxr hreversed (-a) hend
  exact hinit (norm_le_zero_iff.mp (by simpa [xr, hxt] using hbound))

end DynamicalSystems

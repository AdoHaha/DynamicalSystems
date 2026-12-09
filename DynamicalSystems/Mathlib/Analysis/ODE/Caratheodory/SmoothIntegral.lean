/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory.IntegralDifferentiation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuously differentiable Carathéodory integral maps

An integrable envelope on the pointwise derivative controls the operator
norm of a Volterra derivative. Pointwise continuity of the field derivative
then gives operator-norm continuity by dominated convergence.
-/

public section

open Set Filter MeasureTheory
open scoped Interval Topology ContDiff NNReal

namespace DynamicalSystems

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a b : ℝ}

omit [CompleteSpace E] in
private theorem norm_sub_linearizedVolterra_le (hab : a ≤ b)
    {A B : ℝ → (Z × E) →L[ℝ] E} (hA : IntervalIntegrable A volume a b)
    (hB : IntervalIntegrable B volume a b) :
    ‖linearizedVolterra hab A hA - linearizedVolterra hab B hB‖ ≤
      ∫ s in a..b, ‖A s - B s‖ := by
  let L : ℝ → ℝ := fun s ↦ ‖A s - B s‖
  have hL : IntervalIntegrable L volume a b := (hA.sub hB).norm
  have hL0 (s : ℝ) : 0 ≤ L s := norm_nonneg _
  have hnonempty : Nonempty (Icc a b) := (nonempty_Icc.mpr hab).to_subtype
  refine ContinuousLinearMap.opNorm_le_bound _
    (intervalIntegral.integral_nonneg_of_forall hab hL0) fun q ↦ ?_
  apply (ContinuousMap.norm_le_of_nonempty _).2
  intro t
  have ht : (t : ℝ) ∈ uIcc a b := by simpa only [uIcc_of_le hab] using t.property
  have hi {M : ℝ → (Z × E) →L[ℝ] E} (hM : IntervalIntegrable M volume a b) :
      IntervalIntegrable (fun s ↦ M s (evalParameterPath hab s q)) volume a b := by
    have hc : Continuous fun s ↦ evalParameterPath hab s q := by
      simp only [evalParameterPath_apply]
      exact continuous_const.prodMk (q.2.continuous.comp continuous_projIcc)
    refine (hM.norm.mul_const ‖q‖).mono_fun' ?_
      (Eventually.of_forall fun s ↦ ((M s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_evalParameterPath_le hab s q) (norm_nonneg _)))
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (F := E)).continuous.comp_aestronglyMeasurable₂
      hM.def'.aestronglyMeasurable hc.aestronglyMeasurable
  simp only [sub_apply, ContinuousMap.sub_apply, linearizedVolterra_apply]
  rw [← intervalIntegral.integral_sub ((hi hA).subinterval left_mem_uIcc ht)
    ((hi hB).subinterval left_mem_uIcc ht)]
  have hnorm :
      ‖∫ s in a..(t : ℝ), A s (evalParameterPath hab s q) - B s (evalParameterPath hab s q)‖ ≤
        ∫ s in a..(t : ℝ), L s * ‖q‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le t.property.1
      (Eventually.of_forall fun s _ ↦ ?_) ((hL.mul_const ‖q‖).subinterval left_mem_uIcc ht)
    rw [← sub_apply]
    exact ((A s - B s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_evalParameterPath_le hab s q) (hL0 s))
  refine hnorm.trans ?_
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_interval le_rfl
    t.property.1 t.property.2 (Eventually.of_forall hL0) hL) (norm_nonneg _)

omit [CompleteSpace E] in
/-- Pointwise C¹ fields with a common local integrable derivative envelope
have a C¹ Volterra primitive in the parameter and continuous path variables.
Integrability of the derivative is needed only along the evaluated arcs. -/
theorem contDiffAt_nonlinearVolterra (hab : a ≤ b) (f : ℝ → Z × E → E)
    (hi : ∀ q : Z × C(Icc a b, E),
      IntervalIntegrable (fun s ↦ f s (evalParameterPath hab s q)) volume a b)
    (q₀ : Z × C(Icc a b, E)) (d : ℝ → Z × E → (Z × E) →L[ℝ] E)
    (hd : ∀ q : Z × C(Icc a b, E),
      IntervalIntegrable (fun s ↦ d s (evalParameterPath hab s q)) volume a b)
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume a b)
    (hL0 : 0 ≤ᵐ[volume.restrict (Ioc a b)] L)
    {r : ℝ} (hr : 0 < r)
    (hfield : ∀ᵐ s ∂volume.restrict (Ioc a b),
      let U := Metric.ball (evalParameterPath hab s q₀) r
      ContinuousOn (d s) U ∧
        ∀ x ∈ U, HasStrictFDerivAt (f s) (d s x) x ∧ ‖d s x‖ ≤ L s) :
    ContDiffAt ℝ 1 (nonlinearVolterra hab f hi) q₀ := by
  let Q := Z × C(Icc a b, E)
  let μ := volume.restrict (Ioc a b)
  let ev (s : ℝ) : Q →L[ℝ] (Z × E) := evalParameterPath hab s
  let D (q : Q) (s : ℝ) := d s (ev s q)
  let B (q : Q) := linearizedVolterra hab (D q) (hd q)
  let S := Metric.ball q₀ (r / 2)
  have hr₂ : 0 < r / 2 := half_pos hr
  have hev (s : ℝ) (p q : Q) : dist (ev s p) (ev s q) ≤ dist p q := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_evalParameterPath_le hab s _
  have hmem {q : Q} (hq : q ∈ S) (s : ℝ) :
      ev s q ∈ Metric.ball (ev s q₀) r :=
    (hev s q q₀).trans_lt (hq.trans (half_lt_self hr))
  have hsub {q : Q} (hq : q ∈ S) (s : ℝ) :
      Metric.ball (ev s q) (r / 2) ⊆ Metric.ball (ev s q₀) r := by
    intro x hx
    have h₁ : dist x (ev s q) < r / 2 := hx
    have h₂ : dist (ev s q) (ev s q₀) < r / 2 := (hev s q q₀).trans_lt hq
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  refine contDiffAt_one_iff.2 ⟨B, S, Metric.ball_mem_nhds _ hr₂, ?_, ?_⟩
  · intro q hq
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hDom : Tendsto (fun p ↦ ∫ s, ‖D p s - D q s‖ ∂μ) (𝓝[S] q) (𝓝 0) := by
      have hzero : (∫ _ : ℝ, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
      rw [← hzero]
      refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ 2 * L s)
        (Eventually.of_forall fun p ↦ ((hd p).1.sub (hd q).1).norm.aestronglyMeasurable)
        ?_ (hL.1.const_mul 2) ?_
      · filter_upwards [self_mem_nhdsWithin] with p hp
        filter_upwards [hfield] with s hsd
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have h₁ := (hsd.2 _ (hmem hp s)).2
        have h₂ := (hsd.2 _ (hmem hq s)).2
        exact (norm_sub_le _ _).trans (by dsimp only [D]; linarith)
      · filter_upwards [hfield] with s hs
        have hc : ContinuousAt (d s) (ev s q) :=
          (hs.1 (ev s q) (hmem hq s)).continuousAt (Metric.isOpen_ball.mem_nhds (hmem hq s))
        have hD : Tendsto (fun p ↦ D p s) (𝓝[S] q) (𝓝 (D q s)) :=
          (hc.tendsto.comp ((ev s).continuous.tendsto q)).mono_left nhdsWithin_le_nhds
        have hcst : Tendsto (fun _ : Q ↦ D q s) (𝓝[S] q) (𝓝 (D q s)) := tendsto_const_nhds
        simpa using (hD.sub hcst).norm
    refine squeeze_zero (fun p ↦ norm_nonneg _) (fun p ↦ ?_) hDom
    rw [← intervalIntegral.integral_of_le hab]
    exact norm_sub_linearizedVolterra_le hab (hd p) (hd q)
  · intro q hq
    apply HasStrictFDerivAt.hasFDerivAt
    refine hasStrictFDerivAt_nonlinearVolterra hab f hi q (D q) (hd q) ?_ hL hL0 hr₂ ?_
    · exact hfield.mono fun s hs ↦ (hs.2 _ (hmem hq s)).1
    · filter_upwards [hL0, hfield] with s hL0s hs
      have hLip : LipschitzOnWith (Real.nnabs (L s)) (f s) (Metric.ball (ev s q₀) r) := by
        apply (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
          (fun x hx ↦ (hs.2 x hx).1.hasFDerivAt.hasFDerivWithinAt)
        intro x hx
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs, abs_of_nonneg hL0s]
        exact (hs.2 x hx).2
      intro p hp z hz
      simpa only [dist_eq_norm, Real.coe_nnabs, abs_of_nonneg hL0s] using
        hLip.dist_le_mul _ (hsub hq s hp) _ (hsub hq s hz)

end DynamicalSystems

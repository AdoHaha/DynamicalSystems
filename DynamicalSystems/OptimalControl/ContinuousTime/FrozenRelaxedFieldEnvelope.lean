/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedBolzaMayerLift
public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedControlTruncation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Local envelopes for frozen relaxed fields

The bound needed near the nominal state follows from the value at the
nominal state and the spatial Lipschitz bound on a neighborhood.
Finite convex mixtures preserve the same bound on fields and derivatives.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal

namespace OptimalControl

variable {E Y U : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem norm_finiteWeightedSum_le {I : Type*} [Fintype I] (w : I → ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
  (g : I → Y) (C : ℝ) (h : ∀ i, ‖g i‖ ≤ C) : ‖∑ i, w i • g i‖ ≤ C := by
  calc
    ‖∑ i, w i • g i‖ ≤ ∑ i, ‖w i • g i‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i * C := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = C := by rw [← Finset.sum_mul, hs, one_mul]

/-- At each time, local Lipschitz bounds for the atoms bound both their
averaged field and the derivative of that field. The derivative envelope
uses the Lipschitz constant, so a separate larger derivative cap is not
needed on the nominal neighborhood. -/
theorem finiteWeightedField_envelope_of_lipschitzOn
    {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (F : I → Y → Y) (D : I → Y → Y →L[ℝ] Y) (z : Y)
    {r : ℝ} (hr : 0 < r) (L : ℝ≥0) (B : ℝ)
    (hF : ∀ i, ‖F i z‖ ≤ B)
    (hLip : ∀ i, LipschitzOnWith L (F i) (Metric.ball z r))
    (hD : ∀ i, ContinuousOn (D i) (Metric.ball z r))
    (hderiv : ∀ i x, x ∈ Metric.ball z r → HasFDerivAt (F i) (D i x) x) :
    ContinuousOn (fun x ↦ ∑ i, w i • D i x) (Metric.ball z r) ∧
      ∀ x ∈ Metric.ball z r,
        HasFDerivAt (fun y ↦ ∑ i, w i • F i y) (∑ i, w i • D i x) x ∧
        ‖∑ i, w i • D i x‖ ≤ L ∧ ‖∑ i, w i • F i x‖ ≤ B + (L : ℝ) * r := by
  refine ⟨continuousOn_finsetSum _ (fun i _ ↦ (hD i).const_smul (w i)), fun x hx ↦ ?_⟩
  have hC (i : I) : ‖D i x‖ ≤ L :=
    (hderiv i x hx).le_of_lipschitzOn (Metric.isOpen_ball.mem_nhds hx) (hLip i)
  have hV (i : I) : ‖F i x‖ ≤ B + (L : ℝ) * r := by
    calc
      ‖F i x‖ ≤ ‖F i z‖ + ‖F i x - F i z‖ := by
        simpa only [norm_sub_rev] using norm_le_insert (F i z) (F i x)
      _ ≤ B + (L : ℝ) * ‖x - z‖ :=
        add_le_add (hF i) ((hLip i).norm_sub_le hx (Metric.mem_ball_self hr))
      _ ≤ B + (L : ℝ) * r := by
        have hdist : ‖x - z‖ < r := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hx
        exact add_le_add_right (mul_le_mul_of_nonneg_left hdist.le L.coe_nonneg) B
  exact ⟨HasFDerivAt.fun_sum fun i _ ↦ (hderiv i x hx).const_smul (w i),
    norm_finiteWeightedSum_le w hw hs _ _ hC, norm_finiteWeightedSum_le w hw hs _ _ hV⟩

open Classical in
/-- On a bounded cutoff, continuous atomic fields are integrable along any
continuous comparison path. On the frozen times, only integrability of the
nominal extension is needed. This also applies to the atomic derivative field. -/
theorem intervalIntegrable_frozenWeightedField
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup U] [ProperSpace U] [MeasurableSpace U] [BorelSpace U]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {N : ℕ}
    {a b r : ℝ} (hab : a ≤ b) {s : Set ℝ} (hs : MeasurableSet s)
    {F : ℝ × X × U → Y} (hF : Continuous F) {x : ℝ → X} (hx : Continuous x)
    {v : ℝ → FiniteRelaxedControl N U} (hv : Measurable v)
    (hcut : ∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧
      (∑ i, (v t).1 i) = 1 ∧ ∀ i, ‖(v t).2 i‖ ≤ r)
    {g : ℝ → Y} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (s.piecewise (fun t ↦ ∑ i, (v t).1 i • F (t, x t, (v t).2 i)) g)
      volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hg ⊢
  let w (t : ℝ) := ∑ i, (v t).1 i • F (t, x t, (v t).2 i)
  have hw : Measurable w := Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp hv.fst).smul
      (hF.measurable.comp (measurable_id.prodMk (hx.measurable.prodMk
        ((measurable_pi_apply i).comp hv.snd))))
  let K := Icc a b ×ˢ ((x '' Icc a b) ×ˢ Metric.closedBall (0 : U) r)
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_Icc.image hx).prod (isCompact_closedBall _ _))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have hwi : IntegrableOn w (Icc a b) := by
    refine (integrableOn_const (C := B) (μ := volume) isCompact_Icc.measure_ne_top).mono'
      hw.aestronglyMeasurable ?_
    filter_upwards [hcut, ae_restrict_mem measurableSet_Icc] with t ht htI
    refine norm_finiteWeightedSum_le _ ht.1 ht.2.1 _ B fun i ↦ ?_
    exact hB (t,x t,(v t).2 i) ⟨htI, ⟨mem_image_of_mem x htI,
      by simpa [Metric.mem_closedBall, dist_zero_right] using ht.2.2 i⟩⟩
  exact Integrable.piecewise hs hwi.integrableOn hg.integrableOn

namespace FiniteRelaxedBolzaData

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U]
  {N M : ℕ}

open Classical in
/-- The lifted field is frozen to the reference mixture off the cutoff
times. This identity holds for every spatial state and hence preserves its
whole local derivative field on those times. -/
theorem mayerVelocity_freezeOutside (P : FiniteRelaxedBolzaData E U)
    (s : Set ℝ) (ref : ℝ → FiniteRelaxedControl N U)
    (r t : ℝ) (z : BolzaMayerState E) (u : FiniteRelaxedControl M U)
    (hs : ∑ i, u.1 i = 1) :
    (P.freezeOutside s ref r).mayerVelocity t z u =
      if t ∈ s then P.mayerVelocity t z u else P.mayerVelocity t z (ref t) := by
  classical
  by_cases ht : t ∈ s
  · simp [ht, mayerVelocity, mayerField, freezeOutside]
  · have hfield (v : U) : (P.freezeOutside s ref r).mayerField t z v =
        P.mayerVelocity t z (ref t) := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).injective
      apply Prod.ext
      · change (P.freezeOutside s ref r).dynamics (t, z.fst, v) =
          (P.mayerVelocity t z (ref t)).fst
        simp [freezeOutside, ht]
      · change (P.freezeOutside s ref r).runningCost (t, z.fst, v) =
          (P.mayerVelocity t z (ref t)).snd
        simp [freezeOutside, ht]
    simp only [ht, ite_false, mayerVelocity, hfield, ← Finset.sum_smul, hs, one_smul]


/-- Truncating the nominal law preserves its lifted field as a function of
the entire augmented state, including the region where the cutoff is frozen. -/
theorem mayerVelocity_freezeOutside_truncatedReference (P : FiniteRelaxedBolzaData E U)
    (ref : ℝ → FiniteRelaxedControl N U) (fallback : ℝ → U) (r t : ℝ)
    (hs : ∑ i, (ref t).1 i = 1) :
    let s := finiteRelaxedBoundedTimes ref r
    let P' := P.freezeOutside s ref r
    let u := truncateFiniteRelaxedControl ref fallback r t
    (fun z ↦ P'.mayerVelocity t z u) = (fun z ↦ P.mayerVelocity t z (ref t)) := by
  intro s P' u
  funext z
  have heq := P.freezeOutside_truncatedReference_fields ref fallback r t hs
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).injective
  apply Prod.ext
  · change (P'.mayerVelocity t z u).fst = (P.mayerVelocity t z (ref t)).fst
    simpa only [mayerVelocity_fst] using congrFun heq.1 z.fst
  · change (P'.mayerVelocity t z u).snd = (P.mayerVelocity t z (ref t)).snd
    simpa only [mayerVelocity_snd] using congrFun heq.2 z.fst

/-- Two derivatives supplied for the nominal field and its frozen lift
necessarily coincide. This yields the common nominal coefficient needed
for compactness of the sequence of cutoff adjoints. -/
theorem mayerVelocity_freezeOutside_truncatedReference_derivative_eq
    (P : FiniteRelaxedBolzaData E U) (ref : ℝ → FiniteRelaxedControl N U)
    (fallback : ℝ → U) (r t : ℝ) (z : BolzaMayerState E)
    (hs : ∑ i, (ref t).1 i = 1)
    {A A' : BolzaMayerState E →L[ℝ] BolzaMayerState E}
    (hA : HasFDerivAt (fun x ↦ P.mayerVelocity t x (ref t)) A z)
    (hA' : HasFDerivAt (fun x ↦ (P.freezeOutside (finiteRelaxedBoundedTimes ref r) ref r)
      |>.mayerVelocity t x (truncateFiniteRelaxedControl ref fallback r t)) A' z) :
    A' = A := by
  rw [P.mayerVelocity_freezeOutside_truncatedReference ref fallback r t hs] at hA'
  exact hA'.unique hA

end FiniteRelaxedBolzaData

end OptimalControl

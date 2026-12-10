/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedControlTruncation
public import DynamicalSystems.Mathlib.Analysis.ODE.IntegralGronwall
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Passing the fixed-time maximum principle through frozen cutoffs

Cutoff adjoints satisfy one homogeneous integral equation because the nominal
velocity and running cost are preserved even at frozen times. A normalized
subsequence yields an adjoint for the unbounded graph. Domination is needed
only for the augmented field evaluated along the reference state.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology RealInnerProductSpace Interval

namespace OptimalControl

variable {N : ℕ} {a b : ℝ}
variable {E U : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]

/-- The averaged augmented field sampled under a finite relaxed law. -/
noncomputable def relaxedSample (f : ℝ × U → E)
    (u : ℝ → FiniteRelaxedControl N U) (t : ℝ) : E :=
  ∑ i, (u t).1 i • f (t, (u t).2 i)

omit [NormedAddCommGroup U] [BorelSpace U] in
private theorem measurable_relaxedSample [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : ℝ × U → E} {u : ℝ → FiniteRelaxedControl N U}
    (hf : Measurable f) (hu : Measurable u) : Measurable (relaxedSample f u) :=
  Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hu.fst).smul
    (hf.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hu.snd)))

omit [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U] in
private theorem norm_relaxedSample_le {f : ℝ × U → E}
    {u : ℝ → FiniteRelaxedControl N U} {t M : ℝ}
    (hweight : ∀ i, 0 ≤ (u t).1 i) (hsum : ∑ i, (u t).1 i = 1)
    (hf : ∀ i, ‖f (t, (u t).2 i)‖ ≤ M) :
    ‖relaxedSample f u t‖ ≤ M := by
  calc
    ‖relaxedSample f u t‖ ≤ ∑ i, ‖(u t).1 i • f (t, (u t).2 i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (u t).1 i * M := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hweight i)]
      exact mul_le_mul_of_nonneg_left (hf i) (hweight i)
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]


omit [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U] in
/-- Re-express a terminal adjoint as a normalized initial-value solution.
The positive normalization factor preserves the sign of Hamiltonian
comparisons and any homogeneous endpoint conditions. -/
theorem exists_normalizedForwardAdjoint [CompleteSpace E]
    (hab : a ≤ b) {A : ℝ → E →L[ℝ] E} (hA : IntervalIntegrable A volume a b)
    {p : ℝ → E} (hp : Continuous p)
    (hpi : IntervalIntegrable (fun t ↦ A t (p t)) volume a b)
    (hsol : ∀ t ∈ Icc a b, p t = p b - ∫ s in t..b, A s (p s))
    (hne : p a ≠ 0 ∨ p b ≠ 0) :
    ∃ (c : ℝ) (q : C(Icc a b, E)), 0 < c ∧
      (∀ t, q t = c • p t) ∧ ‖q ⟨a, left_mem_Icc.mpr hab⟩‖ = 1 ∧
      ∀ t : Icc a b, q t =
        q ⟨a, left_mem_Icc.mpr hab⟩ + ∫ s in a..(t : ℝ), A s (q (projIcc a b hab s)) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hforward (t : ℝ) (ht : t ∈ Icc a b) :
      p t = p a + ∫ s in a..t, A s (p s) := by
    have ht' : t ∈ uIcc a b := uIcc_of_le hab ▸ ht
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hpi.subinterval left_mem_uIcc ht') (hpi.subinterval ht' right_mem_uIcc)
    rw [hsol t ht, hsol a ha, ← hadd]
    abel
  have hpa : p a ≠ 0 := by
    rcases hne with hpa | hpb
    · exact hpa
    · intro hz
      have h := DynamicalSystems.norm_le_of_linearIntegralEquation hab hA hp.continuousOn
        hforward b hb
      rw [hz, norm_zero, zero_mul] at h
      exact hpb (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  let c := ‖p a‖⁻¹
  let q : C(Icc a b, E) := ⟨fun t ↦ c • p t, continuous_const.smul
    (hp.comp continuous_subtype_val)⟩
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hpa)
  refine ⟨c, q, hc, fun _ ↦ rfl, ?_, ?_⟩
  · change ‖c • p a‖ = 1
    rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpa)]
  · intro t
    have hproj : (∫ s in a..(t : ℝ), A s (q (projIcc a b hab s))) =
        ∫ s in a..(t : ℝ), A s (c • p s) := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le t.property.1]
      apply Eventually.of_forall
      intro s hs
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans t.property.2⟩
      simp only [projIcc_of_mem hab hs', q, ContinuousMap.coe_mk]
    rw [hproj]
    simp only [map_smul, intervalIntegral.integral_smul]
    change c • p t = c • p a + c • ∫ s in a..(t : ℝ), A s (p s)
    rw [← smul_add, ← hforward t t.property]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Domination along the reference state suffices to pass truncated
Hamiltonian integrals to a limit. The cutoffs may follow any diverging
sequence, including the subsequence chosen for adjoint compactness. -/
theorem tendsto_integral_frozenTruncation_pairing
    (hab : a ≤ b) {μ : Measure ℝ} {Ω : ℝ → Set U}
    {ref u : ℝ → FiniteRelaxedControl N U} (href : Measurable ref) (hu : Measurable u)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {fallback : ℕ → ℝ → U} (hfb : ∀ n, Measurable (fallback n))
    (hfbmem : ∀ n, ∀ᵐ t ∂μ, fallback n t ∈ Ω t)
    {f : ℝ × U → E} (hf : Measurable f) {M : ℝ → ℝ} (hM : Integrable M μ)
    (hM0 : 0 ≤ᵐ[μ] M) (hbound : ∀ᵐ t ∂μ, ∀ w ∈ Ω t, ‖f (t, w)‖ ≤ M t)
    (hsimplex : ∀ᵐ t ∂μ, (∀ i, 0 ≤ (u t).1 i) ∧ (∑ i, (u t).1 i) = 1)
    (hmem : ∀ᵐ t ∂μ, ∀ i, (u t).2 i ∈ Ω t)
    {z : ℕ → C(Icc a b, E)} {p : C(Icc a b, E)} (hz : Tendsto z atTop (𝓝 p)) :
    Tendsto (fun n ↦ ∫ t, (finiteRelaxedBoundedTimes ref (r n)).indicator
      (fun t ↦ ⟪z n (projIcc a b hab t),
        relaxedSample f (truncateFiniteRelaxedControl u (fallback n) (r n)) t⟫) t ∂μ)
      atTop (𝓝 (∫ t, ⟪p (projIcc a b hab t), relaxedSample f u t⟫ ∂μ)) := by
  let cut (n : ℕ) := truncateFiniteRelaxedControl u (fallback n) (r n)
  let F (n : ℕ) t := ⟪z n (projIcc a b hab t), relaxedSample f (cut n) t⟫
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto z hz).exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg (z 0)).trans (hB _ (mem_range_self 0))
  have hmeas (n : ℕ) : Measurable (F n) :=
    continuous_inner.measurable.comp
      (((z n).continuous.comp continuous_projIcc).measurable.prodMk
        (measurable_relaxedSample hf (measurable_truncateFiniteRelaxedControl hu (hfb n) _)))
  refine tendsto_integral_of_dominated_convergence (fun t ↦ B * M t)
    (fun n ↦ ((hmeas n).indicator
      (measurableSet_finiteRelaxedBoundedTimes href _)).aestronglyMeasurable)
    (hM.const_mul B) ?_ ?_
  · intro n
    filter_upwards [hfbmem n, hM0, hbound, hsimplex, hmem] with t hft hMt hbt hst hut
    by_cases ht : t ∈ finiteRelaxedBoundedTimes ref (r n)
    · rw [indicator_of_mem ht]
      have hcut (i : Fin N) : (cut n t).2 i ∈ Ω t := by
        by_cases hi : ‖(u t).2 i‖ ≤ r n
        · simpa [cut, truncateFiniteRelaxedControl, hi] using hut i
        · simpa [cut, truncateFiniteRelaxedControl, hi] using hft
      exact (norm_inner_le_norm _ _).trans (mul_le_mul
        ((ContinuousMap.norm_coe_le_norm _ _).trans (hB _ (mem_range_self n)))
        (norm_relaxedSample_le hst.1 hst.2 fun i ↦ hbt _ (hcut i)) (norm_nonneg _) hB0)
    · rw [indicator_of_notMem ht, norm_zero]
      exact mul_nonneg hB0 hMt
  · apply Eventually.of_forall
    intro t
    have hevent (v : ℝ → FiniteRelaxedControl N U) :
        ∀ᶠ n in atTop, t ∈ finiteRelaxedBoundedTimes v (r n) := by
      change ∀ᶠ n in atTop, ∀ i, ‖(v t).2 i‖ ≤ r n
      rw [Filter.eventually_all]
      intro i
      exact hr.eventually (eventually_ge_atTop ‖(v t).2 i‖)
    have heq : (fun n ↦ (finiteRelaxedBoundedTimes ref (r n)).indicator (F n) t) =ᶠ[atTop]
        (fun n ↦ ⟪z n (projIcc a b hab t), relaxedSample f u t⟫) := by
      filter_upwards [hevent ref, hevent u] with n hn hm
      rw [indicator_of_mem hn]
      simp only [F, cut, relaxedSample, truncateFiniteRelaxedControl_eq_of_mem hm]
    apply (tendsto_congr' heq).2
    exact (((continuous_eval_const _).continuousAt.tendsto.comp hz).inner
      tendsto_const_nhds)

/-- Frozen bounded maximum principles with a shared nominal adjoint
coefficient yield an integrated maximum principle on the full control
graph. The closed endpoint condition encodes transversality and the sign of
the cost multiplier. The limiting multiplier is nonzero throughout. -/
theorem exists_integratedPMP_of_frozenTruncations
    (hab : a ≤ b) {Ω : ℝ → Set U}
    {ref : ℝ → FiniteRelaxedControl N U} (href : Measurable ref)
    (hweights : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∀ i, 0 ≤ (ref t).1 i) ∧ (∑ i, (ref t).1 i) = 1)
    (hrefmem : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (ref t).2 i ∈ Ω t)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {fallback : ℕ → ℝ → U} (hfb : ∀ n, Measurable (fallback n))
    (hfbmem : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), fallback n t ∈ Ω t ∧ ‖fallback n t‖ ≤ r n)
    {f : ℝ × U → E} (hf : Measurable f) {M : ℝ → ℝ} (hM : IntegrableOn M (Icc a b))
    (hM0 : 0 ≤ᵐ[volume.restrict (Icc a b)] M)
    (hMbound : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ w ∈ Ω t, ‖f (t, w)‖ ≤ M t)
    {A : ℝ → E →L[ℝ] E} (hA : IntervalIntegrable A volume a b)
    {S : Set (E × E)} (hS : IsClosed S)
    (z : ℕ → C(Icc a b, E))
    (hinit : ∀ n, ‖z n ⟨a, left_mem_Icc.mpr hab⟩‖ = 1)
    (hz : ∀ n (t : Icc a b), z n t =
      z n ⟨a, left_mem_Icc.mpr hab⟩ + ∫ s in a..(t : ℝ), A s (z n (projIcc a b hab s)))
    (hends : ∀ n, (z n ⟨a, left_mem_Icc.mpr hab⟩, z n ⟨b, right_mem_Icc.mpr hab⟩) ∈ S)
    (hmin : ∀ n (v : ℝ → FiniteRelaxedControl N U), Measurable v →
      (∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1) →
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t ∧ ‖(v t).2 i‖ ≤ r n) →
      (∫ t in Icc a b, (finiteRelaxedBoundedTimes ref (r n)).indicator
        (fun t ↦ ⟪z n (projIcc a b hab t), relaxedSample f ref t⟫) t) ≤
      (∫ t in Icc a b, (finiteRelaxedBoundedTimes ref (r n)).indicator
        (fun t ↦ ⟪z n (projIcc a b hab t), relaxedSample f v t⟫) t)) :
    ∃ p : C(Icc a b, E), (p ⟨a, left_mem_Icc.mpr hab⟩, p ⟨b, right_mem_Icc.mpr hab⟩) ∈ S ∧
      (∀ t, p t ≠ 0) ∧
      (∀ t : Icc a b, p t = p ⟨a, left_mem_Icc.mpr hab⟩ +
        ∫ s in a..(t : ℝ), A s (p (projIcc a b hab s))) ∧
      ∀ (u : ℝ → FiniteRelaxedControl N U), Measurable u →
        (∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (u t).1 i) ∧ (∑ i, (u t).1 i) = 1) →
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (u t).2 i ∈ Ω t) →
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f ref t⟫) ≤
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f u t⟫) := by
  obtain ⟨φ, p, hφ, hsub, hpnorm, hp⟩ :=
    DynamicalSystems.exists_normalized_linearIntegralSolution_limit hab hA z hinit hz
  have hT (t : Icc a b) : Tendsto (fun n ↦ z (φ n) t) atTop (𝓝 (p t)) :=
    (continuous_eval_const t).continuousAt.tendsto.comp hsub
  have hend := hS.mem_of_tendsto ((hT _).prodMk_nhds (hT _))
    (Eventually.of_forall fun n ↦ hends (φ n))
  have hnonzero : p ⟨a, left_mem_Icc.mpr hab⟩ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hpnorm
    exact zero_ne_one hpnorm
  have hpcont : Continuous (fun t ↦ p (projIcc a b hab t)) :=
    p.continuous.comp continuous_projIcc
  have hext (t : ℝ) (ht : t ∈ Icc a b) :
      p (projIcc a b hab t) = p (projIcc a b hab a) +
        ∫ s in a..t, A s (p (projIcc a b hab s)) := by
    rw [projIcc_of_mem hab ht, projIcc_of_mem hab (left_mem_Icc.mpr hab)]
    exact hp ⟨t, ht⟩
  have hnever (t : Icc a b) : p t ≠ 0 := by
    have h := DynamicalSystems.linearIntegralEquation_ne_zero_of_initial_ne_zero
      hab hA hpcont.continuousOn hext (by simpa only [projIcc_of_mem hab (left_mem_Icc.mpr hab)]
        using hnonzero) t t.property
    simpa only [projIcc_of_mem hab t.property] using h
  refine ⟨p, hend, hnever, hp, fun u hu hs huG ↦ ?_⟩
  have hconverges (v : ℝ → FiniteRelaxedControl N U) (hv : Measurable v)
      (hvS : ∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1)
      (hvG : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t) :=
    tendsto_integral_frozenTruncation_pairing hab href hv (hr.comp hφ.tendsto_atTop)
      (fun n ↦ hfb (φ n)) (fun n ↦ (hfbmem (φ n)).mono fun _ ht ↦ ht.1)
      hf hM hM0 hMbound hvS hvG hsub
  refine le_of_tendsto_of_tendsto' (hconverges ref href hweights hrefmem)
    (hconverges u hu hs huG) fun n ↦ ?_
  let v := truncateFiniteRelaxedControl u (fallback (φ n)) (r (φ n))
  have hv : Measurable v := measurable_truncateFiniteRelaxedControl hu (hfb _) _
  have hvG : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t ∧ ‖(v t).2 i‖ ≤ r (φ n) := by
    filter_upwards [huG, hfbmem (φ n)] with t hut hft i
    by_cases hi : ‖(u t).2 i‖ ≤ r (φ n)
    · simpa [v, truncateFiniteRelaxedControl, hi] using And.intro (hut i) hi
    · simpa [v, truncateFiniteRelaxedControl, hi] using hft
  convert hmin (φ n) v hv hs hvG using 1
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ finiteRelaxedBoundedTimes ref (r (φ n))
    · simp only [Function.comp_apply, indicator_of_mem ht, relaxedSample,
        truncateFiniteRelaxedControl_eq_of_mem ht]
    · simp only [Function.comp_apply, indicator_of_notMem ht]
  · rfl


section FixedControlSet

variable [SecondCountableTopology U]

omit [BorelSpace U] in
/-- On a fixed control set, an integrated relaxed Hamiltonian inequality
forces every atom of positive weight to minimize at almost every time. The
test law keeps the original weights and replaces all its atoms by a constant
on an arbitrary measurable subset of times. -/
theorem ae_minimizing_atoms_of_integrated_relaxedSample
    (hab : a ≤ b) {μ : Measure ℝ} (C : Set U)
    {ref : ℝ → FiniteRelaxedControl N U} (href : Measurable ref)
    (hweights : ∀ᵐ t ∂μ, (∀ i, 0 ≤ (ref t).1 i) ∧ (∑ i, (ref t).1 i) = 1)
    (hrefmem : ∀ᵐ t ∂μ, ∀ i, (ref t).2 i ∈ C)
    {f : ℝ × U → E} (hf : Measurable f) {M : ℝ → ℝ} (hM : Integrable M μ)
    (hbound : ∀ᵐ t ∂μ, ∀ w ∈ C, ‖f (t, w)‖ ≤ M t)
    (hcont : ∀ᵐ t ∂μ, Continuous (fun w : C ↦ f (t, w)))
    (p : C(Icc a b, E))
    (hmin : ∀ (u : ℝ → FiniteRelaxedControl N U), Measurable u →
      (∀ᵐ t ∂μ, (∀ i, 0 ≤ (u t).1 i) ∧ (∑ i, (u t).1 i) = 1) →
      (∀ᵐ t ∂μ, ∀ i, (u t).2 i ∈ C) →
      (∫ t, ⟪p (projIcc a b hab t), relaxedSample f ref t⟫ ∂μ) ≤
      (∫ t, ⟪p (projIcc a b hab t), relaxedSample f u t⟫ ∂μ)) :
    ∀ᵐ t ∂μ, ∀ i, 0 < (ref t).1 i → ∀ w ∈ C,
      ⟪p (projIcc a b hab t), f (t, (ref t).2 i)⟫ ≤ ⟪p (projIcc a b hab t), f (t, w)⟫ := by
  classical
  let P (t : ℝ) := p (projIcc a b hab t)
  let H (t : ℝ) (w : U) := ⟪P t, f (t, w)⟫
  let h (t : ℝ) := ⟪P t, relaxedSample f ref t⟫
  have hP : Measurable P := (p.continuous.comp continuous_projIcc).measurable
  have hnormP (t : ℝ) : ‖P t‖ ≤ ‖p‖ := ContinuousMap.norm_coe_le_norm _ _
  have hhi : Integrable h μ := by
    refine (hM.const_mul ‖p‖).mono' (continuous_inner.measurable.comp
      (hP.prodMk (measurable_relaxedSample hf href))).aestronglyMeasurable ?_
    filter_upwards [hweights, hrefmem, hbound] with t hs ht hb
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hnormP t)
      (norm_relaxedSample_le hs.1 hs.2 fun i ↦ hb _ (ht i)) (norm_nonneg _) (norm_nonneg _))
  have hwi (w : C) : Integrable (fun t ↦ H t w) μ := by
    refine (hM.const_mul ‖p‖).mono' (continuous_inner.measurable.comp
      (hP.prodMk (hf.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable ?_
    filter_upwards [hbound] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hnormP t)
      (ht _ w.property) (norm_nonneg _) (norm_nonneg _))
  have hone (w : C) : ∀ᵐ t ∂μ, h t ≤ H t w := by
    apply ae_le_of_forall_setIntegral_le hhi (hwi w)
    intro s hs _
    let v : ℝ → FiniteRelaxedControl N U :=
      fun t ↦ ((ref t).1, s.piecewise (fun _ _ ↦ (w : U)) (fun t ↦ (ref t).2) t)
    have hv : Measurable v := href.fst.prodMk (measurable_const.piecewise hs href.snd)
    have hvm : ∀ᵐ t ∂μ, ∀ i, (v t).2 i ∈ C := by
      filter_upwards [hrefmem] with t ht i
      by_cases hts : t ∈ s
      · simpa only [v, piecewise_eq_of_mem s _ _ hts] using w.property
      · simpa only [v, piecewise_eq_of_notMem s _ _ hts] using ht i
    have heq : (fun t ↦ ⟪P t, relaxedSample f v t⟫) =ᵐ[μ]
        s.piecewise (fun t ↦ H t w) h := by
      filter_upwards [hweights] with t ht
      by_cases hts : t ∈ s
      · simp only [piecewise_eq_of_mem s _ _ hts, relaxedSample, v, H]
        rw [← Finset.sum_smul, ht.2, one_smul]
      · simp only [piecewise_eq_of_notMem s _ _ hts, relaxedSample, v, h]
    have hm := hmin v hv hweights hvm
    change (∫ t, h t ∂μ) ≤ ∫ t, ⟪P t, relaxedSample f v t⟫ ∂μ at hm
    rw [integral_congr_ae heq, integral_piecewise hs (hwi w).integrableOn hhi.integrableOn] at hm
    rwa [← integral_add_compl hs hhi, add_le_add_iff_right] at hm
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense C
  have hall : ∀ᵐ t ∂μ, ∀ w ∈ D, h t ≤ H t w :=
    (ae_ball_iff hDc).2 fun w _ ↦ hone w
  filter_upwards [hall, hcont, hweights, hrefmem] with t hD hc hs hm
  have hl (w : C) : h t ≤ H t w :=
    hDd.induction hD (isClosed_le continuous_const (continuous_const.inner hc)) w
  have hsum : ∑ i, (ref t).1 i * (H t ((ref t).2 i) - h t) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs.2, one_mul]
    have heq : h t = ∑ i, (ref t).1 i * H t ((ref t).2 i) := by
      simp only [h, relaxedSample, inner_sum, real_inner_smul_right, H]
    rw [heq]
    ring
  have hn (i : Fin N) : 0 ≤ (ref t).1 i * (H t ((ref t).2 i) - h t) :=
    mul_nonneg (hs.1 i) (sub_nonneg.mpr (hl ⟨_, hm i⟩))
  intro i hi w hw
  have heq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hn j).mp hsum i (Finset.mem_univ _)
  have heq' : H t ((ref t).2 i) = h t := sub_eq_zero.mp
    ((mul_eq_zero.mp heq).resolve_left hi.ne')
  exact heq'.trans_le (hl ⟨w, hw⟩)

end FixedControlSet

end OptimalControl

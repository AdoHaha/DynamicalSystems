/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FrozenBolzaPhysicalPMP
public import DynamicalSystems.OptimalControl.ContinuousTime.FrozenLocalBolzaAnalytic
public import DynamicalSystems.Mathlib.MeasureTheory.AnalyticGraphSelection

/-!
# Hamiltonian localization on varying control fibers

A selector from the analytic graph of strict improvements turns integral
comparisons into a common almost-everywhere atom comparison. The selector
always uses original admissible controls on the set where it is used.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace OptimalControl

section Localization

variable {T U : Type*}
  [MetricSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]
  [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
  {μ : Measure T} [IsFiniteMeasure μ] {N : ℕ}

private theorem analyticSet_inter {X : Type*} [TopologicalSpace X] [T2Space X]
    {A B : Set X} (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A ∩ B) := by
  let S : Bool → Set X := fun b ↦ cond b A B
  have he : A ∩ B = ⋂ b, S b := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr fun b ↦ Bool.rec hx.2 hx.1 b
    · intro hx
      exact ⟨mem_iInter.mp hx true, mem_iInter.mp hx false⟩
  rw [he]
  exact AnalyticSet.iInter (fun b ↦ Bool.rec hB hA b)

/-- An integral maximum against measurable finite relaxed laws gives a
common almost-everywhere maximum over all controls in the original analytic
graph. The graph of strict Hamiltonian improvements supplies a measurable
competitor on a Borel part whose complement in its projection is null. -/
theorem ae_maximizing_atoms_of_integrated_graph
    (Ω : T → Set U) (hΩ : AnalyticSet {x : T × U | x.2 ∈ Ω x.1})
    (fallback : U) (H : T × U → ℝ) (ref : T → FiniteRelaxedControl N U)
    (href : Measurable ref)
    (hweights : ∀ᵐ t ∂μ, (∀ i, 0 ≤ (ref t).1 i) ∧ ∑ i, (ref t).1 i = 1)
    (hmem : ∀ᵐ t ∂μ, ∀ i, (ref t).2 i ∈ Ω t)
    (hH : Measurable H) {bound : T → ℝ} (hbound : Integrable bound μ)
    (hHbound : ∀ᵐ t ∂μ, ∀ u ∈ Ω t, ‖H (t, u)‖ ≤ bound t)
    (hmax : ∀ v : T → FiniteRelaxedControl N U, Measurable v →
      (∀ᵐ t ∂μ, (∀ i, 0 ≤ (v t).1 i) ∧ ∑ i, (v t).1 i = 1) →
      (∀ᵐ t ∂μ, ∀ i, (v t).2 i ∈ Ω t) →
      (∫ t, ∑ i, (v t).1 i * H (t, (v t).2 i) ∂μ) ≤
        ∫ t, ∑ i, (ref t).1 i * H (t, (ref t).2 i) ∂μ) :
    ∀ᵐ t ∂μ, ∀ i, 0 < (ref t).1 i → ∀ u ∈ Ω t, H (t, u) ≤ H (t, (ref t).2 i) := by
  classical
  let h (t : T) := ∑ i, (ref t).1 i * H (t, (ref t).2 i)
  have hhM : Measurable h := Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp href.fst).mul
      (hH.comp (measurable_id.prodMk ((measurable_pi_apply i).comp href.snd)))
  have hh : Integrable h μ := by
    refine hbound.mono' hhM.aestronglyMeasurable ?_
    filter_upwards [hweights, hmem, hHbound] with t hs hm hb
    calc
      ‖h t‖ ≤ ∑ i, ‖(ref t).1 i * H (t, (ref t).2 i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (ref t).1 i * bound t := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, Real.norm_of_nonneg (hs.1 i)]
        exact mul_le_mul_of_nonneg_left (hb _ (hm i)) (hs.1 i)
      _ = bound t := by rw [← Finset.sum_mul, hs.2, one_mul]
  let R : Set (T × U) := {x | x.2 ∈ Ω x.1 ∧ h x.1 < H x}
  have hR : AnalyticSet R :=
    analyticSet_inter hΩ (measurableSet_lt (hhM.comp measurable_fst) hH).analyticSet
  obtain ⟨D, w, hD, hw, hsel, hcover⟩ :=
    DynamicalSystems.MeasurableLift.exists_measurable_selection_analyticGraph μ R hR fallback
  let v : T → FiniteRelaxedControl N U :=
    fun t ↦ ((ref t).1, D.piecewise (fun t _ ↦ w t) (fun t ↦ (ref t).2) t)
  have hconst : Measurable (fun t (_ : Fin N) ↦ w t) :=
    Measurable.of_eval fun _ ↦ hw
  have hv : Measurable v := href.fst.prodMk (hconst.piecewise hD href.snd)
  have hvm : ∀ᵐ t ∂μ, ∀ i, (v t).2 i ∈ Ω t := by
    filter_upwards [hmem] with t hm i
    by_cases ht : t ∈ D
    · simpa only [v, piecewise_eq_of_mem _ _ _ ht] using (hsel t ht).1
    · simpa only [v, piecewise_eq_of_notMem _ _ _ ht] using hm i
  have heq : (fun t ↦ ∑ i, (v t).1 i * H (t, (v t).2 i)) =ᵐ[μ]
      D.piecewise (fun t ↦ H (t, w t)) h := by
    filter_upwards [hweights] with t hs
    by_cases ht : t ∈ D
    · simp only [v, piecewise_eq_of_mem _ _ _ ht, ← Finset.sum_mul, hs.2, one_mul]
    · simp only [v, h, piecewise_eq_of_notMem _ _ _ ht]
  have hi : IntegrableOn (fun t ↦ H (t, w t)) D μ := by
    refine hbound.integrableOn.mono'
      ((hH.comp (measurable_id.prodMk hw)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae hHbound, ae_restrict_mem hD] with t hb ht
    exact hb _ (hsel t ht).1
  have hInt : (∫ t in D, H (t, w t) ∂μ) ≤ ∫ t in D, h t ∂μ := by
    have hm := hmax v hv hweights hvm
    change (∫ t, ∑ i, (v t).1 i * H (t, (v t).2 i) ∂μ) ≤ ∫ t, h t ∂μ at hm
    rw [integral_congr_ae heq, integral_piecewise hD hi hh.integrableOn] at hm
    rwa [← integral_add_compl hD hh, add_le_add_iff_right] at hm
  have hdiff : IntegrableOn (fun t ↦ H (t, w t) - h t) D μ := hi.sub hh.integrableOn
  have hpos : ∀ᵐ t ∂μ.restrict D, 0 < H (t, w t) - h t := by
    filter_upwards [ae_restrict_mem hD] with t ht
    exact sub_pos.mpr (hsel t ht).2
  have hnn : 0 ≤ᵐ[μ.restrict D] (fun t ↦ H (t, w t) - h t) := hpos.mono fun _ h ↦ h.le
  have h₀ : (∫ t in D, H (t, w t) - h t ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
    rw [integral_sub hi hh.integrableOn]
    exact sub_nonpos.mpr hInt
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hdiff).mp h₀
  have hfalse : ∀ᵐ _ ∂μ.restrict D, False := by
    filter_upwards [hpos, hzero] with t h₁ h₂
    exact (ne_of_gt h₁) h₂
  have hD₀ : μ D = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hfalse
  have hDae : ∀ᵐ t ∂μ, t ∉ D := ae_iff.2 (by simpa only [not_not, ofPred_mem_eq] using hD₀)
  filter_upwards [hcover, hDae, hweights, hmem] with t hc hd hs hm
  have hle (u : U) (hu : u ∈ Ω t) : H (t, u) ≤ h t :=
    le_of_not_gt fun hlt ↦ hd (hc ⟨u, hu, hlt⟩)
  have hsum : ∑ i, (ref t).1 i * (h t - H (t, (ref t).2 i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs.2, one_mul, h, sub_self]
  have hn (i : Fin N) : 0 ≤ (ref t).1 i * (h t - H (t, (ref t).2 i)) :=
    mul_nonneg (hs.1 i) (sub_nonneg.mpr (hle _ (hm i)))
  intro i hi u hu
  have heq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hn j).mp hsum i (Finset.mem_univ _)
  have heq' : h t = H (t, (ref t).2 i) := sub_eq_zero.mp
    ((mul_eq_zero.mp heq).resolve_left hi.ne')
  exact (hle u hu).trans_eq heq'

end Localization

section Physical

variable {E M U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U] {N : ℕ}

/-- The integrated physical maximum principle on an analytic control graph
gives one full-measure set on which every positive-weight atom maximizes
the physical Hamiltonian over its original time-varying fiber. -/
theorem IsFiniteRelaxedBolzaMaximumPrinciple.ae_atoms_maximize_of_analyticGraph
    {P : FiniteRelaxedBolzaData E U} {ref : FiniteRelaxedAdmissiblePair N P}
    {Ω : ℝ → Set U} {A : ℝ → E →L[ℝ] E} {Lx : ℝ → E →L[ℝ] ℝ}
    {g : (E × E) →L[ℝ] ℝ} {G : (E × E) →L[ℝ] M}
    {c : ℝ} {costate : ℝ → E →L[ℝ] ℝ}
    (hPMP : IsFiniteRelaxedBolzaMaximumPrinciple ref Ω A Lx g G c costate)
    (hΩ : AnalyticSet {x : ℝ × U | x.2 ∈ Ω x.1}) (fallback : U)
    (hmem : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      ∀ i, (ref.control t).2 i ∈ Ω t) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let H (z : ℝ × U) := P.maxHamiltonian c (costate z.1) z.1 (ref.path z.1) z.2
    Measurable H →
    (∃ bound : ℝ → ℝ, IntegrableOn bound (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u ∈ Ω t, ‖H (t, u)‖ ≤ bound t) →
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, 0 < (ref.control t).1 i → ∀ u ∈ Ω t,
      H (t, u) ≤ H (t,(ref.control t).2 i) := by
  intro a b H hH ⟨bound, hbound, hHbound⟩
  let μ := volume.restrict (Icc a b)
  have hμ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc a b
  have hweights : ∀ᵐ t ∂μ, (∀ i, 0 ≤ (ref.control t).1 i) ∧ ∑ i, (ref.control t).1 i = 1 :=
    ref.graph_mem.mono fun _ h ↦ ⟨h.1, h.2.1⟩
  exact ae_maximizing_atoms_of_integrated_graph Ω hΩ fallback H ref.control
    ref.measurable_control hweights hmem hH hbound hHbound hPMP.integrated_maximum

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 450000 in
-- Compose the clamped trajectory and covector with the measurable atomic fields.
/-- The atomic velocity-cost envelope of the cutoff problem gives the
Hamiltonian integrability needed for analytic-graph localization. Values
outside the physical interval are handled by clamping the trajectory and
covector to the interval. -/
theorem IsFiniteRelaxedBolzaMaximumPrinciple.ae_atoms_maximize_of_stateField_bound
    {P : FiniteRelaxedBolzaData E U} {ref : FiniteRelaxedAdmissiblePair N P}
    {Ω : ℝ → Set U} {A : ℝ → E →L[ℝ] E} {Lx : ℝ → E →L[ℝ] ℝ}
    {g : (E × E) →L[ℝ] ℝ} {G : (E × E) →L[ℝ] M}
    {c : ℝ} {costate : ℝ → E →L[ℝ] ℝ}
    (hPMP : IsFiniteRelaxedBolzaMaximumPrinciple ref Ω A Lx g G c costate)
    (hΩ : AnalyticSet {x : ℝ × U | x.2 ∈ Ω x.1}) (fallback : U)
    (hgraph : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    (hf : Measurable P.dynamics) (hc : Measurable P.runningCost)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc (ref.startTime : ℝ) ref.endTime))
    (hbound : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      ∀ u ∈ Ω t, ‖P.bolzaStateField (t, ref.path t, u)‖ ≤ B t) :
    ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      ∀ i, 0 < (ref.control t).1 i → ∀ u ∈ Ω t,
      P.maxHamiltonian c (costate t) t (ref.path t) u ≤
        P.maxHamiltonian c (costate t) t (ref.path t) ((ref.control t).2 i) := by
  let a : ℝ := ref.startTime
  let b : ℝ := ref.endTime
  let μ := volume.restrict (Icc a b)
  have hμ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc a b
  let π := projIcc a b ref.time_lt.le
  let p : C(Icc a b, E →L[ℝ] ℝ) :=
    ⟨fun t ↦ costate t, continuousOn_iff_continuous_domRestrict.mp
      (uIcc_of_le ref.time_lt.le ▸ hPMP.adjoint_ac.continuousOn)⟩
  let H (z : ℝ × U) := P.maxHamiltonian c (p (π z.1)) z.1 (ref.path (π z.1)) z.2
  let _ : MeasurableSpace (E →L[ℝ] ℝ) := borel _
  let _ : BorelSpace (E →L[ℝ] ℝ) := ⟨rfl⟩
  have hx : Continuous (fun t ↦ ref.path (π t)) :=
    (continuousOn_iff_continuous_domRestrict.1 ref.continuous_path).comp continuous_projIcc
  have hp : Continuous (fun t ↦ p (π t)) := p.continuous.comp continuous_projIcc
  have hz : Measurable (fun z : ℝ × U ↦ (z.1, ref.path (π z.1), z.2)) :=
    measurable_fst.prodMk ((hx.measurable.comp measurable_fst).prodMk measurable_snd)
  have hH : Measurable H :=
    (measurable_const.mul (hc.comp hz)).add
      ((continuous_fst.clm_apply continuous_snd).measurable.comp
        ((hp.measurable.comp measurable_fst).prodMk (hf.comp hz)))
  have he (t : ℝ) (ht : t ∈ Icc a b) (u : U) :
      H (t, u) = P.maxHamiltonian c (costate t) t (ref.path t) u := by
    change P.maxHamiltonian c (costate (π t)) t (ref.path (π t)) u = _
    rw [show π t = ⟨t, ht⟩ from projIcc_of_mem ref.time_lt.le ht]
  have hHB : ∀ᵐ t ∂μ, ∀ u ∈ Ω t, ‖H (t, u)‖ ≤ (‖c‖ + ‖p‖) * B t := by
    filter_upwards [hbound, ae_restrict_mem measurableSet_Icc] with t hb ht u hu
    have hl := (WithLp.norm_snd_le E (P.bolzaStateField (t, ref.path t, u))).trans (hb u hu)
    have hv := (WithLp.norm_fst_le E (P.bolzaStateField (t, ref.path t, u))).trans (hb u hu)
    have hpB : ‖costate t‖ ≤ ‖p‖ := ContinuousMap.norm_coe_le_norm p ⟨t, ht⟩
    rw [he t ht u, add_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
    · exact ((costate t).le_opNorm _).trans
        (mul_le_mul hpB hv (norm_nonneg _) (norm_nonneg p))
  have hs : ∀ᵐ t ∂μ, (∀ i, 0 ≤ (ref.control t).1 i) ∧ ∑ i, (ref.control t).1 i = 1 :=
    ref.graph_mem.mono fun _ h ↦ ⟨h.1, h.2.1⟩
  have hm : ∀ᵐ t ∂μ, ∀ i, (ref.control t).2 i ∈ Ω t :=
    ref.graph_mem.mono fun t h i ↦ (hgraph t _ _).mp (h.2.2 i)
  have hint (v : ℝ → FiniteRelaxedControl N U) :
      (∫ t, ∑ i, (v t).1 i * H (t, (v t).2 i) ∂μ) =
      ∫ t, ∑ i, (v t).1 i *
        P.maxHamiltonian c (costate t) t (ref.path t) ((v t).2 i) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [he t ht]
  have hpoint := ae_maximizing_atoms_of_integrated_graph Ω hΩ fallback H ref.control
    ref.measurable_control hs hm hH (hB.const_mul (‖c‖ + ‖p‖)) hHB (by
      intro v hv hvs hvm
      rw [hint v, hint ref.control]
      exact hPMP.integrated_maximum v hv hvs hvm)
  filter_upwards [hpoint, ae_restrict_mem measurableSet_Icc] with t h ht i hi u hu
  simpa only [he t ht] using h i hi u hu

end Physical

end OptimalControl

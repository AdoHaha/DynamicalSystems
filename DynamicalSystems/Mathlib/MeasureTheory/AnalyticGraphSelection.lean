/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Measurable selection on analytic graphs under a finite measure

Measurable envelopes of finite-prefix projections form a covering tree
outside one null set. Selecting its least available child at each step
gives a Borel code for an actual member of the graph.
-/

@[expose] public section

open Set Filter MeasureTheory Topology

namespace DynamicalSystems.MeasurableLift

private abbrev Prefix (n : ℕ) := Fin n → ℕ

private def cylinder {n : ℕ} (p : Prefix n) : Set (ℕ → ℕ) :=
  {u | ∀ i : Fin n, u i = p i}

private theorem cylinder_eq_iUnion_children {n : ℕ} (p : Prefix n) :
    cylinder p = ⋃ k : ℕ, cylinder (Fin.snoc p k) := by
  ext u
  constructor
  · intro hu
    refine mem_iUnion.mpr ⟨u n, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hu j
  · intro hu
    obtain ⟨k, hk⟩ := mem_iUnion.mp hu
    intro i
    simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hk i.castSucc

private theorem exists_measurable_child {T : Type*} [MeasurableSpace T]
    (H : ℕ → Set T) (hH : ∀ i, MeasurableSet (H i)) :
    ∃ c : T → ℕ, Measurable c ∧ ∀ t, (∃ i, t ∈ H i) → t ∈ H (c t) := by
  classical
  let D : Set T := ⋃ i, H i
  have hD : MeasurableSet D := MeasurableSet.iUnion hH
  let P (t : T) (i : ℕ) := t ∈ H i ∨ i = 0 ∧ t ∉ D
  have hp (t : T) : ∃ i, P t i := by
    by_cases ht : t ∈ D
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr ⟨rfl, ht⟩⟩
  have hm (i : ℕ) : MeasurableSet {t | P t i} := by
    by_cases hi : i = 0
    · rw [show {t | P t i} = H 0 ∪ Dᶜ by ext t; simp [P, hi]]
      exact (hH 0).union hD.compl
    · rw [show {t | P t i} = H i by ext t; simp [P, hi]]
      exact hH i
  refine ⟨fun t ↦ Nat.find (hp t), measurable_find hp hm, fun t ht ↦ ?_⟩
  exact (Nat.find_spec (hp t)).resolve_right fun h ↦ h.2 (mem_iUnion.mpr ht)

private def prefixCode {T : Type*} (child : ∀ n, Prefix n → T → ℕ) :
    (n : ℕ) → T → Prefix n
  | 0 => fun _ i ↦ Fin.elim0 i
  | n + 1 => fun t ↦ Fin.snoc (prefixCode child n t) (child n (prefixCode child n t) t)

private theorem measurable_prefixCode {T : Type*} [MeasurableSpace T]
    (child : ∀ n, Prefix n → T → ℕ) (hm : ∀ n p, Measurable (child n p)) :
    ∀ n, Measurable (prefixCode child n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hn : Measurable (fun t ↦ child n (prefixCode child n t) t) :=
      (measurable_from_prod_countable_right (f := fun z : Prefix n × T ↦ child n z.1 z.2)
        (hm n)).comp (ih.prodMk measurable_id)
    apply Measurable.of_eval
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · simpa only [prefixCode, Fin.snoc_last] using hn
    · simpa only [prefixCode, Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply i).comp ih

private def fullCode {T : Type*} (child : ∀ n, Prefix n → T → ℕ) (t : T) (i : ℕ) : ℕ :=
  child i (prefixCode child i t) t

private theorem prefixCode_eq_fullCode {T : Type*} (child : ∀ n, Prefix n → T → ℕ)
    (t : T) (n : ℕ) (i : Fin n) : prefixCode child n t i = fullCode child t i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [prefixCode, Fin.snoc_last, fullCode, Fin.val_last]
    · simpa only [prefixCode, Fin.snoc_castSucc, Fin.val_castSucc] using ih j

private theorem continuous_image_eq_of_mem_prefix_closures {T : Type*} [MetricSpace T]
    {f : (ℕ → ℕ) → T} (hf : Continuous f) {t : T} {a : ℕ → ℕ}
    (ht : ∀ n, t ∈ closure (f '' cylinder (fun i : Fin n ↦ a i))) : f a = t := by
  have hclose (n : ℕ) : ∃ u ∈ cylinder (fun i : Fin n ↦ a i),
      dist (f u) t < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨u, hu, rfl⟩, htu⟩ :=
      Metric.mem_closure_iff.mp (ht n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u, hu, by rwa [dist_comm]⟩
  choose u hprefix hdist using hclose
  have hu : Tendsto u atTop (𝓝 a) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    exact (hprefix n ⟨i, hn⟩).symm
  have hft : Tendsto (f ∘ u) atTop (𝓝 t) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop n] with m hm
    have hc : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    exact (hdist m).trans_le ((one_div_le_one_div_of_le (by positivity) hc).trans hn.le)
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hu) hft

variable {T U : Type*}
  [MetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
  [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]

/-- An analytic graph has a Borel selection on a Borel part of its projection
whose complement in the projection has measure zero. The finite measure is
fixed before constructing the selector. -/
theorem exists_measurable_selection_analyticGraph (μ : Measure T) [IsFiniteMeasure μ]
    (G : Set (T × U)) (hG : AnalyticSet G) (u₀ : U) :
    ∃ (D : Set T) (v : T → U), MeasurableSet D ∧ Measurable v ∧
      (∀ t ∈ D, (t, v t) ∈ G) ∧ ∀ᵐ t ∂μ, (∃ w, (t, w) ∈ G) → t ∈ D := by
  classical
  rw [AnalyticSet] at hG
  rcases hG with rfl | ⟨g, hg, hrange⟩
  · exact ⟨∅, fun _ ↦ u₀, MeasurableSet.empty, measurable_const, by simp, by simp⟩
  let f (z : ℕ → ℕ) := (g z).1
  have hf : Continuous f := hg.fst
  let A (n : ℕ) (p : Prefix n) := f '' cylinder p
  let H (n : ℕ) (p : Prefix n) := toMeasurable μ (A n p) ∩ closure (A n p)
  have hH (n : ℕ) (p : Prefix n) : MeasurableSet (H n p) :=
    (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet
  have hAH (n : ℕ) (p : Prefix n) : A n p ⊆ H n p :=
    subset_inter (subset_toMeasurable _ _) subset_closure
  let E (n : ℕ) (p : Prefix n) := H n p \ ⋃ k, H (n+1) (Fin.snoc p k)
  have hE (n : ℕ) (p : Prefix n) : MeasurableSet (E n p) :=
    (hH n p).diff (MeasurableSet.iUnion fun k ↦ hH _ _)
  have hEnull (n : ℕ) (p : Prefix n) : μ (E n p) = 0 := by
    have hsub : E n p ⊆ toMeasurable μ (A n p) := fun _ h ↦ h.1.1
    have hcov : A n p ⊆ ⋃ k, H (n+1) (Fin.snoc p k) := by
      change f '' cylinder p ⊆ _
      rw [cylinder_eq_iUnion_children p, image_iUnion]
      exact iUnion_mono fun k ↦ hAH _ _
    have hdis : A n p ∩ E n p = ∅ :=
      eq_empty_iff_forall_notMem.2 fun _ h ↦ h.2.2 (hcov h.1)
    calc
      μ (E n p) = μ (toMeasurable μ (A n p) ∩ E n p) := by rw [inter_eq_right.mpr hsub]
      _ = μ (A n p ∩ E n p) := Measure.measure_toMeasurable_inter (hE n p) (measure_ne_top μ _)
      _ = 0 := by rw [hdis, measure_empty]
  let bad : Set T := ⋃ z : (Σ n : ℕ, Prefix n), E z.1 z.2
  have hbad : MeasurableSet bad := MeasurableSet.iUnion fun z ↦ hE z.1 z.2
  have hbad₀ : μ bad = 0 := measure_iUnion_null fun z ↦ hEnull z.1 z.2
  have hae : ∀ᵐ t ∂μ, t ∉ bad := ae_iff.2 (by simpa only [not_not, ofPred_mem_eq] using hbad₀)
  let p₀ : Prefix 0 := Fin.elim0
  let D := H 0 p₀ \ bad
  have hD : MeasurableSet D := (hH _ _).diff hbad
  have hchild (n : ℕ) (p : Prefix n) := exists_measurable_child
    (fun k ↦ H (n+1) (Fin.snoc p k)) (fun k ↦ hH _ _)
  choose c hc hcs using hchild
  let v (t : T) : U := (g (fullCode c t)).2
  have hv : Measurable v := by
    apply hg.snd.measurable.comp
    exact Measurable.of_eval fun n ↦
      (measurable_from_prod_countable_right (f := fun z : Prefix n × T ↦ c n z.1 z.2)
        (hc n)).comp
        ((measurable_prefixCode c hc n).prodMk measurable_id)
  refine ⟨D, v, hD, hv, ?_, ?_⟩
  · intro t ht
    have hcode (n : ℕ) : t ∈ H n (prefixCode c n t) := by
      induction n with
      | zero => exact ht.1
      | succ n ih =>
        have hs : ∃ k, t ∈ H (n+1) (Fin.snoc (prefixCode c n t) k) := by
          by_contra hn
          exact ht.2 (mem_iUnion.mpr ⟨⟨n, prefixCode c n t⟩,
            ih, fun h ↦ hn (mem_iUnion.mp h)⟩)
        exact hcs n (prefixCode c n t) t hs
    have heq : f (fullCode c t) = t := by
      apply continuous_image_eq_of_mem_prefix_closures hf
      intro n
      simpa only [← prefixCode_eq_fullCode c t n] using (hcode n).2
    have hm : g (fullCode c t) ∈ G := hrange ▸ mem_range_self _
    rwa [show g (fullCode c t) = (t, v t) from Prod.ext heq rfl] at hm
  · filter_upwards [hae] with t ht htG
    obtain ⟨u, hu⟩ := htG
    obtain ⟨z, hz⟩ : (t, u) ∈ range g := hrange.symm ▸ hu
    exact ⟨hAH _ _ ⟨z, fun i ↦ Fin.elim0 i, congrArg Prod.fst hz⟩, ht⟩

end DynamicalSystems.MeasurableLift

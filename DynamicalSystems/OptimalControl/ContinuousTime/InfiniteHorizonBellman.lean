/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.InfiniteHorizon

/-!
# Bellman's principle on a half-line

Changing the continuation at time `t` preserves admissibility when the states agree
there. Integral dynamics allow different one-sided velocities. The prefix comparison
holds without attainment of any infimum. A finite suboptimality bound therefore
passes to every tail, including the zero-tolerance case of an optimal pair.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OptimalControl.InfiniteHorizon

variable {X U : Type*} {P : InfiniteHorizon X U} {s t : ℝ} {x₀ : X}
  {x z : ℝ → X} {u v : ℝ → U}

/-- Keep the original trace through the join and the continuation strictly afterwards. -/
def splice {E : Type*} (t : ℝ) (f g : ℝ → E) (r : ℝ) : E :=
  if r ≤ t then f r else g r

/-- Running cost accumulated from `s` through `t`. A single endpoint has zero mass. -/
def prefixCost (P : InfiniteHorizon X U) (s t : ℝ) (x : ℝ → X) (u : ℝ → U) : ℝ≥0∞ :=
  ∫⁻ r in Icc s t, (P.stage r (x r) (u r) : ℝ≥0∞)

/-- Additive decomposition, including the case of divergent cost. -/
theorem cost_split (hst : s ≤ t) (x : ℝ → X) (u : ℝ → U) :
    P.cost s x u = P.prefixCost s t x u + P.cost t x u := by
  unfold cost prefixCost
  rw [← Icc_union_Ioi_eq_Ici hst, lintegral_union measurableSet_Ioi,
    restrict_Ioi_eq_restrict_Ici]
  exact disjoint_left.mpr fun _ hr hr' ↦ (not_lt.mpr hr.2) hr'

/-- The two costs contributing to a spliced trajectory are evaluated on the original arcs. -/
theorem cost_splice (hst : s ≤ t) :
    P.cost s (splice t x z) (splice t u v) = P.prefixCost s t x u + P.cost t z v := by
  rw [cost_split hst]
  congr 1
  · apply setLIntegral_congr_fun measurableSet_Icc
    intro r hr
    simp [splice, hr.2]
  · unfold cost
    rw [← restrict_Ioi_eq_restrict_Ici]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp [splice, not_le.mpr (mem_Ioi.mp hr)]

private theorem measurable_join {E : Type*} [MeasurableSpace E] {f g w : ℝ → E}
    (hst : s ≤ t) (hf : AEMeasurable f (volume.restrict (Ici s)))
    (hg : AEMeasurable g (volume.restrict (Ici t)))
    (hl : EqOn f w (Icc s t)) (hr : EqOn g w (Ioi t)) :
    AEMeasurable w (volume.restrict (Ici s)) := by
  rw [← Icc_union_Ioi_eq_Ici hst, aemeasurable_union_iff]
  constructor
  · exact (hf.mono_measure (Measure.restrict_mono_set _ Icc_subset_Ici_self)).congr
      ((ae_restrict_mem measurableSet_Icc).mono fun _ h ↦ hl h)
  · rw [← restrict_Ioi_eq_restrict_Ici] at hg
    exact hg.congr ((ae_restrict_mem measurableSet_Ioi).mono fun _ h ↦ hr h)

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace U]

/-- Every later starting time gives an admissible tail from the state reached then. -/
theorem Admissible.tail (h : P.Admissible s x₀ x u) (hst : s ≤ t) :
    P.Admissible t (x t) x u where
  start_nonneg := h.start_nonneg.trans hst
  initial := rfl
  control_measurable := h.control_measurable.mono_measure
    (Measure.restrict_mono_set _ (Ici_subset_Ici.mpr hst))
  allowed := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hst) h.allowed
  stage_measurable := h.stage_measurable.mono_measure
    (Measure.restrict_mono_set _ (Ici_subset_Ici.mpr hst))
  integrable a b ha := h.integrable a b (hst.trans ha)
  evolution a b ha := h.evolution a b (hst.trans ha)

private theorem dynamics_join (h : P.Admissible s x₀ x u)
    (k : P.Admissible t (x t) z v) (a b : ℝ) (ha : s ≤ a) (hab : a ≤ b) :
    let w := splice t x z
    let f := fun r ↦ P.dynamics r (w r) (splice t u v r)
    IntervalIntegrable f volume a b ∧ w b = w a + ∫ r in a..b, f r := by
  intro w f
  have left (i j : ℝ) (hi : s ≤ i) (hij : i ≤ j) (hj : j ≤ t) :
      IntervalIntegrable f volume i j ∧ w j = w i + ∫ r in i..j, f r := by
    have eq : EqOn (fun r ↦ P.dynamics r (x r) (u r)) f (uIoc i j) := by
      rw [uIoc_of_le hij]
      intro r hr
      simp [f, w, splice, hr.2.trans hj]
    refine ⟨IntervalIntegrable.congr eq (h.integrable i j hi hij), ?_⟩
    rw [← intervalIntegral.integral_congr_ae_restrict
      ((ae_restrict_mem measurableSet_uIoc).mono fun _ hr ↦ eq hr)]
    simpa only [w, splice, ite_eq_left hj, ite_eq_left (hij.trans hj)] using h.evolution i j hi hij
  have hw (r : ℝ) (hr : t ≤ r) : w r = z r := by
    rcases hr.eq_or_lt with rfl | hr
    · simp [w, splice, k.initial]
    · simp [w, splice, hr.not_ge]
  have right (i j : ℝ) (hi : t ≤ i) (hij : i ≤ j) :
      IntervalIntegrable f volume i j ∧ w j = w i + ∫ r in i..j, f r := by
    have eq : EqOn (fun r ↦ P.dynamics r (z r) (v r)) f (uIoc i j) := by
      rw [uIoc_of_le hij]
      intro r hr
      simp [f, w, splice, (hi.trans_lt hr.1).not_ge]
    refine ⟨IntervalIntegrable.congr eq (k.integrable i j hi hij), ?_⟩
    rw [hw j (hi.trans hij), hw i hi, ← intervalIntegral.integral_congr_ae_restrict
      ((ae_restrict_mem measurableSet_uIoc).mono fun _ hr ↦ eq hr)]
    exact k.evolution i j hi hij
  rcases le_total b t with hb | hb
  · exact left a b ha hab hb
  rcases le_total t a with ht | ht
  · exact right a b ht hab
  obtain ⟨il, el⟩ := left a t ha ht le_rfl
  obtain ⟨ir, er⟩ := right t b le_rfl hb
  exact ⟨il.trans ir, by rw [er, el, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals il ir]⟩

/-- An admissible continuation at the attained state can replace any tail. -/
theorem Admissible.concat (h : P.Admissible s x₀ x u) (hst : s ≤ t)
    (k : P.Admissible t (x t) z v) :
    P.Admissible s x₀ (splice t x z) (splice t u v) where
  start_nonneg := h.start_nonneg
  initial := by simp [splice, hst, h.initial]
  control_measurable := measurable_join hst h.control_measurable k.control_measurable
    (fun _ hr ↦ (ite_eq_left hr.2).symm) (fun _ hr ↦ (ite_eq_right (mem_Ioi.mp hr).not_ge).symm)
  allowed := by
    rw [← Icc_union_Ioi_eq_Ici hst, ae_restrict_union_iff]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self h.allowed] with r hr hu
      simpa only [splice, ite_eq_left hr.2] using hu
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self k.allowed] with r hr hv
      simpa only [splice, ite_eq_right (mem_Ioi.mp hr).not_ge] using hv
  stage_measurable := measurable_join hst h.stage_measurable k.stage_measurable
    (fun _ hr ↦ by simp [splice, hr.2])
    (fun _ hr ↦ by simp [splice, (mem_Ioi.mp hr).not_ge])
  integrable a b ha hb := (dynamics_join h k a b ha hb).1
  evolution a b ha hb := (dynamics_join h k a b ha hb).2

/-- Keeping a feasible prefix and optimizing the future bounds the initial value.
This direction does not require the tail infimum to be attained. -/
theorem Admissible.bellman_le (h : P.Admissible s x₀ x u) (hst : s ≤ t) :
    P.value s x₀ ≤ P.prefixCost s t x u + P.value t (x t) := by
  unfold value
  simp only [ENNReal.add_iInf]
  refine le_iInf fun z ↦ le_iInf fun v ↦ le_iInf fun k ↦ ?_
  exact (h.concat hst k).value_le.trans_eq (cost_splice hst)

/-- Absolute suboptimality of a finite-cost trajectory cannot increase on restriction. -/
theorem Admissible.tail_tolerance (h : P.Admissible s x₀ x u) (hst : s ≤ t)
    (hf : P.cost s x u < ∞) {δ : ℝ≥0∞} (hδ : P.cost s x u ≤ P.value s x₀ + δ) :
    P.cost t x u ≤ P.value t (x t) + δ := by
  rw [cost_split hst] at hf hδ
  apply (ENNReal.add_le_add_iff_left (ENNReal.add_lt_top.mp hf).1.ne).mp
  rw [← add_assoc]
  exact hδ.trans (add_le_add_left (h.bellman_le hst) _)

/-- Bellman's principle of optimality for every attained intermediate state. -/
theorem Optimal.tail (h : P.Optimal s x₀ x u) (hst : s ≤ t) :
    P.Optimal t (x t) x u := by
  have hf := h.2.1
  rw [cost_split hst] at hf
  refine ⟨h.1.tail hst, (ENNReal.add_lt_top.mp hf).2, le_antisymm ?_ (h.1.tail hst).value_le⟩
  simpa using h.1.tail_tolerance hst h.2.1 (δ := 0) (by simp [h.2.2])

/-- Exact value decrease over any finite interval on an optimal trajectory. -/
theorem Optimal.bellman (h : P.Optimal s x₀ x u) {a b : ℝ} (ha : s ≤ a) (hb : a ≤ b) :
    P.value a (x a) = P.prefixCost a b x u + P.value b (x b) := by
  rw [← (h.tail ha).2.2, ← (h.tail (ha.trans hb)).2.2, cost_split hb]

end OptimalControl.InfiniteHorizon

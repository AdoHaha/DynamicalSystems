/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryFiniteActionChattering

/-! Stability of ordinary dwell schedules under changes of switching times. -/

public noncomputable section

open Set Filter MeasureTheory DynamicalSystems
open scoped Interval Topology NNReal ENNReal

namespace OptimalControl

private theorem lt_iff_of_notMem_uIoc {a b t : ℝ} (ht : t ∉ uIoc a b) : a < t ↔ b < t := by
  constructor
  · intro ha
    by_contra! hb
    apply ht
    rw [uIoc_of_le (ha.le.trans hb)]
    exact ⟨ha, hb⟩
  · intro hb
    by_contra! ha
    apply ht
    rw [uIoc_comm, uIoc_of_le (hb.le.trans ha)]
    exact ⟨hb, ha⟩

variable {ι : Type*}

/-- Controls using the same ordered actions on two meshes can differ only
between corresponding switching times. The Lebesgue measure of disagreement
is bounded by the sum of the switching-time differences. -/
theorem volume_dwellDisagreement_le (p q : ℕ → ℝ) (n : ℕ) (u v : ℝ → ι)
    (action : ℕ → ι)
    (hu : ∀ j < n, ∀ t ∈ Ioc (p j) (p (j + 1)), u t = action j)
    (hv : ∀ j < n, ∀ t ∈ Ioc (q j) (q (j + 1)), v t = action j) :
    volume {t ∈ Ioc (p 0) (p n) | u t ≠ v t} ≤
      ENNReal.ofReal (∑ j ∈ Finset.range (n + 1), |p j - q j|) := by
  let S (j : ℕ) := uIoc (p j) (q j)
  have he : {t ∈ Ioc (p 0) (p n) | u t ≠ v t} ⊆ ⋃ j ∈ Finset.range (n + 1), S j := by
    intro t ht
    obtain ⟨j, hj, hjt⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n p ht.1)
    have hjn := Finset.mem_range.mp hj
    by_contra! hn
    have hlim (k : ℕ) (hk : k ≤ n) : p k < t ↔ q k < t := by
      apply lt_iff_of_notMem_uIoc
      exact fun h ↦ hn (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), h⟩)
    have hqt : t ∈ Ioc (q j) (q (j + 1)) :=
      ⟨(hlim j hjn.le).mp hjt.1, le_of_not_gt fun h ↦
        not_lt_of_ge hjt.2 ((hlim (j + 1) hjn).mpr h)⟩
    exact ht.2 ((hu j hjn t hjt).trans (hv j hjn t hqt).symm)
  apply (measure_mono he).trans ((measure_biUnion_finset_le _ S).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  apply Finset.sum_le_sum
  intro j _
  change volume (uIoc (p j) (q j)) ≤ _
  rw [uIoc, Real.volume_Ioc, max_sub_min_eq_abs, abs_sub_comm]

/-- For canonical finite dwell controls, perturbing the nodes changes the
control only on intervals of total length at most the sum of the shifts. -/
theorem volume_piecewiseCellControl_disagreement_le
    (p q : ℕ → ℝ) (hp : Monotone p) (hq : Monotone q)
    (n : ℕ) (action : ℕ → ι) (fallback : ι) :
    let u := piecewiseCellControl p (fun j _ ↦ action j) fallback n
    let v := piecewiseCellControl q (fun j _ ↦ action j) fallback n
    volume {t ∈ Ioc (p 0) (p n) | u t ≠ v t} ≤
      ENNReal.ofReal (∑ j ∈ Finset.range (n + 1), |p j - q j|) := by
  intro u v
  exact volume_dwellDisagreement_le p q n u v action
    (fun j hj _ ht ↦ piecewiseCellControl_apply p hp _ fallback hj ht)
    (fun j hj _ ht ↦ piecewiseCellControl_apply q hq _ fallback hj ht)

variable {E : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ}

/-- A measurable pure switching law has a unique Carathéodory trajectory
for a bounded continuous plant with a common spatial Lipschitz bound. -/
theorem existsUnique_boundedSwitchedTrajectory (hT : 0 ≤ T)
    (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (K : ℝ≥0) (hK : ∀ i t, LipschitzWith K (fun x ↦ F i (t, x)))
    {M : ℝ} (hM : ∀ i t, t ∈ Icc 0 T → ∀ x, ‖F i (t, x)‖ ≤ M)
    (u : ℝ → ι) (hu : Measurable u) (x₀ : E) :
    ∃! z : C(Icc 0 T, E), IsCaratheodorySolutionOn (fun s ↦ z (projIcc 0 T hT s))
      (fun s x ↦ F (u s) (s, x)) 0 x₀ (Icc 0 T) := by
  classical
  let := Fintype.ofFinite ι
  refine exists_unique_caratheodory_solution_on_Icc _ (fun _ ↦ (K : ℝ)) hT x₀
    ?_ intervalIntegrable_const (Eventually.of_forall fun _ ↦ K.coe_nonneg) ?_
  · intro z
    let f (i : ι) (s : ℝ) := F i (s, z (projIcc 0 T hT s))
    have hf (i : ι) : Continuous (f i) := (hF i).comp
      (continuous_id.prodMk (z.continuous.comp continuous_projIcc))
    have he : (fun s ↦ f (u s) s) = ∑ i, (u ⁻¹' {i}).indicator (f i) := by
      funext s
      simp [Finset.sum_apply, indicator_apply, Finset.sum_ite_eq]
    have hmeas : StronglyMeasurable (fun s ↦ f (u s) s) := by
      rw [he]
      exact Finset.stronglyMeasurable_sum _ fun i _ ↦ (hf i).stronglyMeasurable.indicator
        (hu (measurableSet_singleton i))
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
    exact Integrable.of_bound hmeas.aestronglyMeasurable M
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall
        fun s hs ↦ hM (u s) s hs (z (projIcc 0 T hT s))))
  · exact Eventually.of_forall fun s x y ↦ by
      simpa only [dist_eq_norm] using (hK (u s) s).dist_le_mul x y

set_option maxHeartbeats 650000 in
-- A difference of pure controls is a bounded forcing supported on their disagreement set.
/-- The state trajectories of two ordinary controls with a common initial
state differ by at most the control disagreement time times the velocity and
Gronwall bounds. -/
theorem norm_sub_switchedTrajectories_le_disagreement
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (K : ℝ≥0) (hK : ∀ i t, LipschitzWith K (fun x ↦ F i (t, x)))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ i t, t ∈ Icc 0 T → ∀ x, ‖F i (t, x)‖ ≤ M)
    (u v : ℝ → ι) (hu : Measurable u) (hv : Measurable v) (x₀ : E)
    (z y : C(Icc 0 T, E))
    (hz : IsCaratheodorySolutionOn (fun s ↦ z (projIcc 0 T hT s))
      (fun s x ↦ F (u s) (s, x)) 0 x₀ (Icc 0 T))
    (hy : IsCaratheodorySolutionOn (fun s ↦ y (projIcc 0 T hT s))
      (fun s x ↦ F (v s) (s, x)) 0 x₀ (Icc 0 T)) :
    ‖z - y‖ ≤ (2 * M * volume.real {s ∈ Ioc 0 T | u s ≠ v s}) * Real.exp ((K : ℝ) * T) := by
  classical
  let := Fintype.ofFinite ι
  let cl := projIcc 0 T hT
  let D := {s : ℝ | u s ≠ v s}
  have hD : MeasurableSet D := (measurableSet_eq_fun hu hv).compl
  let w (s : ℝ) : ι → ℝ := Pi.single (v s) 1
  have hw (s : ℝ) : w s ∈ finiteActionSimplex ι := finiteActionSimplex_single _
  have hwm (i : ι) : StronglyMeasurable (fun s ↦ w s i) := by
    have he : (fun s ↦ w s i) = (v ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) := by
      funext s
      simp [indicator_apply, Pi.single_apply, w, eq_comm]
    rw [he]
    exact stronglyMeasurable_const.indicator (hv (measurableSet_singleton i))
  have hwf (s : ℝ) (x : E) : (∑ i, w s i • F i (s, x)) = F (v s) (s, x) := by
    simp [w, Pi.single_apply, Finset.sum_ite_eq']
  have hy' (t : Icc (0 : ℝ) T) : y t = x₀ + ∫ s in 0..(t : ℝ),
      ∑ i, w s i • F i (s, y (cl s)) := by
    rw [show y t = y (cl t) from congrArg y (projIcc_of_mem hT t.2).symm]
    simpa only [hwf] using hy t t.2
  have hDef (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖∫ s in 0..t, F (u s) (s, y (cl s)) - ∑ i, w s i • F i (s, y (cl s))‖ ≤
        2 * M * volume.real {s ∈ Ioc 0 T | u s ≠ v s} := by
    let env := D.indicator (fun _ ↦ 2 * M)
    have hI : IntervalIntegrable env volume 0 t := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      exact (integrable_const (2 * M)).indicator hD
    have hB (s : ℝ) (hs : s ∈ Ioc 0 t) :
        ‖F (u s) (s, y (cl s)) - F (v s) (s, y (cl s))‖ ≤ env s := by
      by_cases h : s ∈ D
      · have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [show env s = 2 * M from indicator_of_mem h _]
        exact (norm_sub_le _ _).trans (by
          rw [two_mul]
          exact add_le_add (hM _ _ hs' _) (hM _ _ hs' _))
      · have he : u s = v s := by simpa [D] using h
        simp [env, indicator_of_notMem h, he]
    simp only [hwf]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall hB) hI).trans ?_
    rw [intervalIntegral.integral_of_le ht.1]
    change (∫ s, D.indicator (fun _ ↦ 2 * M) s ∂volume.restrict (Ioc 0 t)) ≤ _
    rw [integral_indicator_const _ hD, measureReal_restrict_apply hD, smul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs : D ∩ Ioc 0 t ⊆ {s ∈ Ioc 0 T | u s ≠ v s} := by
      intro s hs
      exact ⟨⟨hs.2.1, hs.2.2.trans ht.2⟩, hs.1⟩
    have hb : {s ∈ Ioc 0 T | u s ≠ v s} ⊆ Ioc (0 : ℝ) T := fun _ h ↦ h.1
    have htop : volume {s ∈ Ioc 0 T | u s ≠ v s} ≠ ∞ := by
      apply ne_of_lt ((measure_mono hb).trans_lt _)
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    exact measureReal_mono hs htop
  obtain ⟨z', hz', hbound⟩ := exists_switchedTrajectory_of_primitive_defect hT F hF K hK u hu
    x₀ w hw hwm y hy' (by positivity) hDef
  obtain ⟨_, _, huniq⟩ := existsUnique_boundedSwitchedTrajectory hT F hF K hK hM u hu x₀
  simpa only [(huniq z' hz').trans (huniq z hz).symm] using hbound

variable {P : Type*} [TopologicalSpace P]

/-- A measurable family of pure controls gives a continuous family of actual
trajectories when the disagreement times have continuous upper bounds vanishing
on the diagonal. -/
theorem exists_continuous_switchedTrajectories_of_disagreementBound
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (K : ℝ≥0) (hK : ∀ i t, LipschitzWith K (fun x ↦ F i (t, x)))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ i t, t ∈ Icc 0 T → ∀ x, ‖F i (t, x)‖ ≤ M)
    (x₀ : E) (u : P → ℝ → ι) (hu : ∀ p, Measurable (u p))
    (d : P → P → ℝ) (hd₀ : ∀ q p, 0 ≤ d q p) (hdiag : ∀ p, d p p = 0)
    (hd : ∀ p, ContinuousAt (fun q ↦ d q p) p)
    (hbound : ∀ q p, volume {s ∈ Ioc 0 T | u q s ≠ u p s} ≤ ENNReal.ofReal (d q p)) :
    ∃ z : P → C(Icc 0 T, E), Continuous z ∧ ∀ p,
      IsCaratheodorySolutionOn (fun s ↦ z p (projIcc 0 T hT s))
        (fun s x ↦ F (u p s) (s, x)) 0 x₀ (Icc 0 T) := by
  have hsol (p : P) : ∃! z : C(Icc 0 T, E),
      IsCaratheodorySolutionOn (fun s ↦ z (projIcc 0 T hT s))
        (fun s x ↦ F (u p s) (s, x)) 0 x₀ (Icc 0 T) :=
    existsUnique_boundedSwitchedTrajectory hT F hF K hK hM (u p) (hu p) x₀
  choose z hz _ using hsol
  refine ⟨z, continuous_iff_continuousAt.2 fun p ↦ ?_, hz⟩
  let C := 2 * M * Real.exp ((K : ℝ) * T)
  have hC : 0 ≤ C := by positivity
  have hcont : Tendsto (fun q ↦ C * d q p) (𝓝 p) (𝓝 0) := by
    have hc : ContinuousAt (fun q ↦ C * d q p) p := continuousAt_const.mul (hd p)
    simpa only [hdiag, mul_zero] using hc.tendsto
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hcont.eventually (gt_mem_nhds hε)] with q hq
  apply lt_of_le_of_lt _ hq
  rw [dist_eq_norm]
  have hreal : volume.real {s ∈ Ioc (0 : ℝ) T | u q s ≠ u p s} ≤ d q p := by
    rw [Measure.real]
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound q p)
    rwa [ENNReal.toReal_ofReal (hd₀ q p)] at ht
  refine (norm_sub_switchedTrajectories_le_disagreement hT F hF K hK hM₀ hM
    (u q) (u p) (hu q) (hu p) x₀ (z q) (z p) (hz q) (hz p)).trans ?_
  simp only [C]
  rw [mul_right_comm (2 * M)]
  exact mul_le_mul_of_nonneg_left hreal hC

/-- Continuous switching times give a continuous family of actual ordinary
trajectories for a bounded plant with a common spatial Lipschitz constant. -/
theorem exists_continuous_dwellTrajectories
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (K : ℝ≥0) (hK : ∀ i t, LipschitzWith K (fun x ↦ F i (t, x)))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ i t, t ∈ Icc 0 T → ∀ x, ‖F i (t, x)‖ ≤ M)
    (x₀ : E) (nodes : P → ℕ → ℝ) (n : ℕ) (hmono : ∀ p, Monotone (nodes p))
    (hstart : ∀ p, nodes p 0 = 0) (hfinish : ∀ p, nodes p n = T)
    (hnode : ∀ j ≤ n, Continuous (fun p ↦ nodes p j)) (action : ℕ → ι) (fallback : ι) :
    let u (p : P) := piecewiseCellControl (nodes p) (fun j _ ↦ action j) fallback n
    ∃ z : P → C(Icc 0 T, E), Continuous z ∧ ∀ p,
      IsCaratheodorySolutionOn (fun s ↦ z p (projIcc 0 T hT s))
        (fun s x ↦ F (u p s) (s, x)) 0 x₀ (Icc 0 T) := by
  intro u
  have hu (p : P) : Measurable (u p) :=
    measurable_piecewiseCellControl (nodes p) _ (fun _ ↦ measurable_const) fallback n
  let d (q p : P) := ∑ j ∈ Finset.range (n + 1), |nodes q j - nodes p j|
  refine exists_continuous_switchedTrajectories_of_disagreementBound hT F hF K hK hM₀ hM
    x₀ u hu d (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (fun p ↦ by simp [d])
    (fun p ↦ ?_) (fun q p ↦ ?_)
  · have hc : Continuous (fun q ↦ d q p) := continuous_finsetSum _ fun j hj ↦
      ((hnode j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).sub continuous_const).abs
    exact hc.continuousAt
  · have hmass := volume_piecewiseCellControl_disagreement_le (nodes q) (nodes p)
      (hmono q) (hmono p) n action fallback
    change volume {s ∈ Ioc (nodes q 0) (nodes q n) | u q s ≠ u p s} ≤
      ENNReal.ofReal (d q p) at hmass
    rwa [hstart q, hfinish q] at hmass

end OptimalControl

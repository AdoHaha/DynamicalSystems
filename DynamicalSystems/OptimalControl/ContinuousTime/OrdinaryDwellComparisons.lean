/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.NonconvexPathConstraintPMP

/-! Measurable ordinary dwell comparisons for state-independent finite actions. -/

public noncomputable section

open Set Filter MeasureTheory
open scoped Interval Topology

namespace OptimalControl

variable {ι E : Type*} [MeasurableSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- Assign the prescribed control on each of finitely many right-closed
mesh cells, with a default control outside those cells. -/
noncomputable def piecewiseCellControl (nodes : ℕ → ℝ) (cells : ℕ → ℝ → ι)
    (fallback : ι) : ℕ → ℝ → ι
  | 0 => fun _ ↦ fallback
  | n + 1 => (Ioc (nodes n) (nodes (n + 1))).piecewise (cells n)
    (piecewiseCellControl nodes cells fallback n)

omit [MeasurableSpace ι] in
/-- For nondecreasing nodes, later cells do not overwrite the control on
earlier cells. -/
theorem piecewiseCellControl_apply (nodes : ℕ → ℝ) (hmono : Monotone nodes)
    (cells : ℕ → ℝ → ι) (fallback : ι) {n j : ℕ} (hj : j < n) {t : ℝ}
    (ht : t ∈ Ioc (nodes j) (nodes (j + 1))) :
    piecewiseCellControl nodes cells fallback n t = cells j t := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold piecewiseCellControl
    by_cases he : j = n
    · subst j
      exact piecewise_eq_of_mem _ _ _ ht
    · have hlt : j < n := by omega
      have hn : t ∉ Ioc (nodes n) (nodes (n + 1)) :=
        fun h ↦ not_lt_of_ge (ht.2.trans (hmono (by omega))) h.1
      rw [piecewise_eq_of_notMem _ _ _ hn]
      exact ih hlt

/-- A finite concatenation of measurable cell controls is measurable. -/
theorem measurable_piecewiseCellControl (nodes : ℕ → ℝ) (cells : ℕ → ℝ → ι)
    (hcells : ∀ j, Measurable (cells j)) (fallback : ι) (n : ℕ) :
    Measurable (piecewiseCellControl nodes cells fallback n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (hcells n).piecewise measurableSet_Ioc ih

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem intervalIntegrable_bounded_measurable {f : ℝ → E} {M : ℝ}
    (hf : StronglyMeasurable f) (hM : ∀ t, ‖f t‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  apply intervalIntegrable_iff.2
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
  exact Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hM)

variable [Fintype ι] [MeasurableSingletonClass ι]

omit [NormedSpace ℝ E] [CompleteSpace E] [Fintype ι] in
private theorem intervalIntegrable_finiteControl [Finite ι] (F : ι → E)
    {u : ℝ → ι} (hu : Measurable u) (a b : ℝ) : IntervalIntegrable (F ∘ u) volume a b := by
  classical
  let := Fintype.ofFinite ι
  let B : ℝ := ∑ i, ‖F i‖
  have hF : StronglyMeasurable F := (SimpleFunc.ofFinite F).stronglyMeasurable
  apply intervalIntegrable_bounded_measurable (hF.comp_measurable hu)
    (M := B) _ a b
  intro t
  exact Finset.single_le_sum (f := fun i ↦ ‖F i‖) (fun i _ ↦ norm_nonneg _) (Finset.mem_univ _)

/-- One finite dwell schedule realizes exactly the integral of a prescribed
simplex average on a cell. It uses only ordinary actions and allows zero
weights or a zero-length cell. -/
theorem exists_measurable_dwell_control [Nonempty ι]
    (F : ι → E) {a b : ℝ} (hab : a ≤ b) (w : ι → ℝ) (hw : w ∈ finiteActionSimplex ι) :
    ∃ u : ℝ → ι, Measurable u ∧
      (∫ s in a..b, F (u s)) = (b - a) • ∑ i, w i • F i := by
  classical
  let d := Classical.choice (inferInstance : Nonempty ι)
  let N := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let a₀ (j : ℕ) := if hj : j < N then e.symm ⟨j, hj⟩ else d
  let duration j := if j < N then (b - a) * w (a₀ j) else 0
  let nodes j := a + ∑ k ∈ Finset.range j, duration k
  have h₀ : nodes 0 = a := by simp [nodes]
  have he (j : Fin N) : a₀ j = e.symm j := dite_eq_left j.2
  have hd (j : Fin N) : duration j = (b - a) * w (e.symm j) := by
    simp only [duration, j.2, ite_true, he]
  have hN : nodes N = b := by
    have hs : ∑ j ∈ Finset.range N, duration j = (b - a) * 1 := by
      rw [← Fin.sum_univ_eq_sum_range duration]
      simp_rw [hd, ← Finset.mul_sum]
      rw [Equiv.sum_comp e.symm w, hw.2]
    rw [show nodes N = a + ∑ j ∈ Finset.range N, duration j from rfl, hs]
    ring
  have hstep (j : ℕ) : nodes (j + 1) - nodes j = duration j := by
    simp only [nodes, Finset.sum_range_succ]
    abel
  have hmono : Monotone nodes := by
    apply monotone_nat_of_le_succ
    intro j
    have hh : 0 ≤ duration j := by
      dsimp only [duration]
      split
      · exact mul_nonneg (sub_nonneg.mpr hab) (hw.1 _)
      · exact le_rfl
    linarith [hstep j]
  let u := piecewiseCellControl nodes (fun j _ ↦ a₀ j) d N
  have hu : Measurable u := measurable_piecewiseCellControl nodes _ (fun _ ↦ measurable_const) d N
  have hi (j : ℕ) (hj : j < N) :
      (∫ s in nodes j..nodes (j + 1), F (u s)) = duration j • F (a₀ j) := by
    rw [← hstep j, ← intervalIntegral.integral_const]
    rw [intervalIntegral.integral_of_le (hmono (Nat.le_succ j)),
      intervalIntegral.integral_of_le (hmono (Nat.le_succ j))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [show u t = a₀ j from piecewiseCellControl_apply nodes hmono _ d hj ht]
  have hc := intervalIntegral.sum_integral_adjacent_intervals
    (a := nodes) (f := fun s ↦ F (u s)) (n := N)
    (fun j _ ↦ intervalIntegrable_finiteControl F hu _ _)
  refine ⟨u, hu, ?_⟩
  rw [h₀, hN] at hc
  rw [← hc]
  calc
    _ = ∑ j ∈ Finset.range N, duration j • F (a₀ j) := by
      apply Finset.sum_congr rfl
      exact fun j hj ↦ hi j (Finset.mem_range.mp hj)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ duration j • F (a₀ j))]
      simp_rw [hd, he, mul_smul, ← Finset.smul_sum]
      rw [Equiv.sum_comp e.symm (fun i ↦ w i • F i)]

set_option maxHeartbeats 550000 in
-- Exact cell matching and the uniform remainder estimate both use adjacent interval sums.
/-- Ordinary finite-action dwell schedules on a fixed mesh match every mesh
endpoint of a measurable simplex trajectory. Between mesh points, the two
state primitives differ by at most twice the velocity bound times the mesh size. -/
theorem exists_measurable_ordinary_dwell_approximation_on_cells [Nonempty ι]
    (F : ι → E) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ i, ‖F i‖ ≤ M)
    (w : ℝ → ι → ℝ) (hw : ∀ t, w t ∈ finiteActionSimplex ι)
    (hm : ∀ i, StronglyMeasurable (fun t ↦ w t i))
    (c : ℕ → ℝ) (hc : Monotone c) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmesh : ∀ j < n, c (j + 1) - c j ≤ δ) :
    let vel (s : ℝ) := ∑ i, w s i • F i
    ∃ u : ℝ → ι, Measurable u ∧
      (∀ j ≤ n, (∫ s in c 0..c j, F (u s)) = ∫ s in c 0..c j, vel s) ∧
      ∀ t ∈ Icc (c 0) (c n),
        ‖(∫ s in c 0..t, F (u s)) - ∫ s in c 0..t, vel s‖ ≤ 2 * M * δ := by
  classical
  intro vel
  have hw_le (t : ℝ) (i : ι) : w t i ≤ 1 :=
    (Finset.single_le_sum (f := w t) (fun j _ ↦ (hw t).1 j) (Finset.mem_univ i)).trans_eq (hw t).2
  have hi (i : ι) (a b : ℝ) : IntervalIntegrable (fun t ↦ w t i) volume a b :=
    intervalIntegrable_bounded_measurable (M := 1) (hm i)
      (fun t ↦ by rw [Real.norm_eq_abs, abs_of_nonneg ((hw t).1 i)]; exact hw_le t i) a b
  have hi_smul (i : ι) (a b : ℝ) : IntervalIntegrable (fun t ↦ w t i • F i) volume a b :=
    ⟨(hi i a b).1.smul_const (F i), (hi i a b).2.smul_const (F i)⟩
  have hiv (a b : ℝ) : IntervalIntegrable vel volume a b := by
    have he : vel = ∑ i, (fun t ↦ w t i • F i : ℝ → E) := by
      funext t
      simp only [vel, Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum Finset.univ (fun i _ ↦ hi_smul i a b)
  have huv (t : ℝ) : ‖vel t‖ ≤ M := by
    change ‖∑ i, w t i • F i‖ ≤ M
    calc
      _ ≤ ∑ i, ‖w t i • F i‖ := norm_sum_le _ _
      _ ≤ ∑ i, w t i * M := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((hw t).1 i)]
        exact mul_le_mul_of_nonneg_left (hM i) ((hw t).1 i)
      _ = M := by rw [← Finset.sum_mul, (hw t).2, one_mul]
  let d : ι := Classical.choice inferInstance
  have hcell (j : ℕ) : ∃ u : ℝ → ι, Measurable u ∧
      (∫ s in c j..c (j + 1), F (u s)) = ∫ s in c j..c (j + 1), vel s := by
    have hle : c j ≤ c (j + 1) := hc (Nat.le_succ _)
    rcases hle.eq_or_lt with he | hp
    · exact ⟨fun _ ↦ d, measurable_const, by rw [he, intervalIntegral.integral_same,
        intervalIntegral.integral_same]⟩
    let Δ := c (j + 1) - c j
    have hΔ : 0 < Δ := sub_pos.mpr hp
    let wbar (i : ι) := (∫ s in c j..c (j + 1), w s i) / Δ
    have hbar : wbar ∈ finiteActionSimplex ι := by
      refine ⟨fun i ↦ div_nonneg (intervalIntegral.integral_nonneg hle
        (fun s _ ↦ (hw s).1 i)) hΔ.le, ?_⟩
      change ∑ i, (∫ s in c j..c (j + 1), w s i) / Δ = 1
      rw [← Finset.sum_div, ← intervalIntegral.integral_finsetSum (fun i _ ↦ hi i _ _)]
      simp_rw [(fun s ↦ (hw s).2)]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, div_self hΔ.ne']
    obtain ⟨u, hmu, hu⟩ := exists_measurable_dwell_control F hle wbar hbar
    refine ⟨u, hmu, hu.trans ?_⟩
    change Δ • ∑ i, wbar i • F i = ∫ s in c j..c (j + 1), ∑ i, w s i • F i
    rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hi_smul i _ _),
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_smul_const, smul_smul]
    congr 1
    exact mul_div_cancel₀ _ hΔ.ne'
  choose v hvm hvi using hcell
  let u := piecewiseCellControl c v d n
  have hu : Measurable u := measurable_piecewiseCellControl c v hvm d n
  have hui (a b : ℝ) : IntervalIntegrable (fun s ↦ F (u s)) volume a b :=
    intervalIntegrable_finiteControl F hu a b
  have hloc (j : ℕ) (hj : j < n) :
      (∫ s in c j..c (j + 1), F (u s)) = ∫ s in c j..c (j + 1), vel s := by
    rw [← hvi j, intervalIntegral.integral_of_le (hc (Nat.le_succ j)),
      intervalIntegral.integral_of_le (hc (Nat.le_succ j))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact congrArg F (piecewiseCellControl_apply c hc v d hj ht)
  have hnodes (j : ℕ) (hj : j ≤ n) :
      (∫ s in c 0..c j, F (u s)) = ∫ s in c 0..c j, vel s := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ hui (c k) (c (k + 1))),
      ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ hiv (c k) (c (k + 1)))]
    apply Finset.sum_congr rfl
    exact fun k hk ↦ hloc k ((Finset.mem_range.mp hk).trans_le hj)
  refine ⟨u, hu, hnodes, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with ht0 | ht0
  · rw [← ht0, intervalIntegral.integral_same, intervalIntegral.integral_same, sub_zero, norm_zero]
    positivity
  · obtain ⟨j, hj, hjt⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n c ⟨ht0, ht.2⟩)
    have hjn : j < n := Finset.mem_range.mp hj
    have hp : (∫ s in c 0..t, F (u s)) - (∫ s in c 0..t, vel s) =
        (∫ s in c j..t, F (u s)) - ∫ s in c j..t, vel s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hui (c 0) (c j)) (hui (c j) t),
        ← intervalIntegral.integral_add_adjacent_intervals (hiv (c 0) (c j)) (hiv (c j) t),
        hnodes j hjn.le, add_sub_add_left_eq_sub]
    have hL : 0 ≤ t - c j := sub_nonneg.mpr hjt.1.le
    have hR : t - c j ≤ δ := (sub_le_sub_right hjt.2 _).trans (hmesh j hjn)
    have hi₁ : ‖∫ s in c j..t, F (u s)‖ ≤ M * (t - c j) := by
      rw [← abs_of_nonneg hL]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ ↦ hM (u s))
    have hi₂ : ‖∫ s in c j..t, vel s‖ ≤ M * (t - c j) := by
      rw [← abs_of_nonneg hL]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ ↦ huv s)
    rw [hp]
    exact (norm_sub_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hR hM₀])

/-- Ordinary state trajectories of a state-independent finite plant
approximate a measurable simplex trajectory uniformly while matching its
terminal state exactly. -/
theorem exists_ordinary_dwell_trajectory [Nonempty ι]
    (F : ι → E) {T : ℝ} (hT : 0 ≤ T) (x₀ : E)
    (w : ℝ → ι → ℝ) (hw : ∀ t, w t ∈ finiteActionSimplex ι)
    (hm : ∀ i, StronglyMeasurable (fun t ↦ w t i))
    (γ : C(Icc 0 T, E))
    (hγ : ∀ t : Icc (0 : ℝ) T, γ t = x₀ + ∫ s in 0..(t : ℝ), ∑ i, w s i • F i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → ι) (z : C(Icc 0 T, E)), Measurable u ∧
      (∀ t : Icc (0 : ℝ) T, z t = x₀ + ∫ s in 0..(t : ℝ), F (u s)) ∧
      z ⟨T, hT, le_rfl⟩ = γ ⟨T, hT, le_rfl⟩ ∧ ‖z - γ‖ < ε := by
  classical
  let M := ∑ i, ‖F i‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hB (i : ι) : ‖F i‖ ≤ M :=
    Finset.single_le_sum (f := fun i ↦ ‖F i‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * M + 1) * T / ε)
  have hn' : 0 < (n : ℝ) := (div_nonneg (by positivity) hε.le).trans_lt hn
  let δ := T / (n : ℝ)
  have hδ : 0 ≤ δ := div_nonneg hT hn'.le
  have hclose : 2 * M * δ < ε := by
    have hb : (2 * M + 1) * T < (n : ℝ) * ε := (div_lt_iff₀ hε).1 hn
    have h := (div_lt_iff₀ hn').2 (show 2 * M * T < ε * (n : ℝ) by nlinarith)
    simpa only [δ, mul_div_assoc] using h
  let c (j : ℕ) := (j : ℝ) * δ
  have hc : Monotone c := fun j k hj ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ
  have hc₀ : c 0 = 0 := by simp [c]
  have hcn : c n = T := by dsimp [c, δ]; field_simp
  have hmesh (j : ℕ) (_ : j < n) : c (j + 1) - c j ≤ δ := by
    simp only [c, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨u, hu, hnode, herr⟩ :=
    exists_measurable_ordinary_dwell_approximation_on_cells F hM hB w hw hm c hc n hδ hmesh
  have hint := intervalIntegrable_finiteControl F hu 0 T
  have hp : ContinuousOn (fun t ↦ ∫ s in 0..t, F (u s)) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  let z : C(Icc 0 T, E) := ⟨fun t ↦ x₀ + ∫ s in 0..(t : ℝ), F (u s),
    continuous_const.add (hp.comp_continuous continuous_subtype_val Subtype.prop)⟩
  refine ⟨u, z, hu, fun _ ↦ rfl, ?_, ?_⟩
  · rw [hγ]
    have he := hnode n le_rfl
    rw [hc₀, hcn] at he
    exact congrArg (x₀ + ·) he
  · apply lt_of_le_of_lt _ hclose
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    have he := herr (t : ℝ) (by simpa only [hc₀, hcn] using t.2)
    rw [hc₀] at he
    rw [ContinuousMap.sub_apply, hγ]
    change ‖x₀ + (∫ s in 0..(t : ℝ), F (u s)) -
      (x₀ + ∫ s in 0..(t : ℝ), ∑ i, w s i • F i)‖ ≤ 2 * M * δ
    rw [add_sub_add_left_eq_sub]
    exact he

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]

/-- Strictly feasible simplex trajectories of a state-independent finite plant
have arbitrarily close ordinary feasible trajectories with the same terminal
state. The continuous readout can include infinitely many state constraints. -/
theorem exists_feasible_ordinary_dwell_trajectory [Nonempty ι]
    (F : ι → E) {T : ℝ} (hT : 0 ≤ T) (x₀ : E)
    (w : ℝ → ι → ℝ) (hw : ∀ t, w t ∈ finiteActionSimplex ι)
    (hm : ∀ i, StronglyMeasurable (fun t ↦ w t i))
    (γ : C(Icc 0 T, E))
    (hγ : ∀ t : Icc (0 : ℝ) T, γ t = x₀ + ∫ s in 0..(t : ℝ), ∑ i, w s i • F i)
    (G : C(Icc 0 T, E) → C(Ω, ℝ)) (hG : ContinuousAt G γ) (hslack : ∀ q, G γ q < 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → ι) (z : C(Icc 0 T, E)), Measurable u ∧
      (∀ t : Icc (0 : ℝ) T, z t = x₀ + ∫ s in 0..(t : ℝ), F (u s)) ∧
      z ⟨T, hT, le_rfl⟩ = γ ⟨T, hT, le_rfl⟩ ∧ ‖z - γ‖ < ε ∧ ∀ q, G z q < 0 := by
  obtain ⟨c, d, _, hd, hcd⟩ := exists_uniformSlack_of_activeInward (G γ) 0
    (fun q ↦ (hslack q).le) (fun q hq ↦ False.elim ((hslack q).ne hq))
  have hs (q : Ω) : G γ q ≤ -d := by
    simpa only [ContinuousMap.zero_apply, mul_zero, add_zero] using hcd q
  have hnear : ∀ᶠ z in 𝓝 γ, ‖G z - G γ‖ < d := by
    have hh : ContinuousAt (fun z ↦ ‖G z - G γ‖) γ := (hG.sub continuousAt_const).norm
    exact hh.tendsto.eventually (gt_mem_nhds (by simpa using hd : ‖G γ - G γ‖ < d))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨u, z, hu, hz, hzT, hclose⟩ :=
    exists_ordinary_dwell_trajectory F hT x₀ w hw hm γ hγ (lt_min hr hε)
  have hr' : ‖z - γ‖ < r := hclose.trans_le (min_le_left _ _)
  have he : ‖G z - G γ‖ < d := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hr')
  refine ⟨u, z, hu, hz, hzT, hclose.trans_le (min_le_right _ _), fun q ↦ ?_⟩
  have hq := (ContinuousMap.norm_coe_le_norm (G z - G γ) q).trans_lt he
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at hq
  linarith [(lt_of_abs_lt hq), hs q]

end OptimalControl

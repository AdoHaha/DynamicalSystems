/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryFiniteDwellBreakpoints

/-! Parameter-continuous canonical ordinary dwell trajectories on fixed cells. -/

public noncomputable section

open Set Filter MeasureTheory DynamicalSystems
open scoped Interval Topology NNReal ENNReal

namespace OptimalControl

variable {ι : Type*} [Fintype ι]

private noncomputable def scheduleAction (fallback : ι) (j : ℕ) : ι :=
  if h : j < Fintype.card ι then (Fintype.equivFin ι).symm ⟨j, h⟩ else fallback

private noncomputable def scheduleNodes (a : ℝ) (duration : ι → ℝ) (fallback : ι) (j : ℕ) : ℝ :=
  a + ∑ k ∈ Finset.range j, duration (scheduleAction fallback k)

private theorem scheduleNodes_zero (a : ℝ) (d : ι → ℝ) (fallback : ι) :
    scheduleNodes a d fallback 0 = a := by simp [scheduleNodes]

private theorem scheduleNodes_card (a : ℝ) (d : ι → ℝ) (fallback : ι) :
    scheduleNodes a d fallback (Fintype.card ι) = a + ∑ i, d i := by
  unfold scheduleNodes
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ d (scheduleAction fallback j))]
  have he (j : Fin (Fintype.card ι)) : scheduleAction fallback j = (Fintype.equivFin ι).symm j :=
    dite_eq_left j.2
  simp_rw [he]
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm d]

private theorem scheduleNodes_step (a : ℝ) (d : ι → ℝ) (fallback : ι) (j : ℕ) :
    scheduleNodes a d fallback (j + 1) - scheduleNodes a d fallback j =
      d (scheduleAction fallback j) := by
  simp only [scheduleNodes, Finset.sum_range_succ]
  abel

private theorem monotone_scheduleNodes (a : ℝ) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (fallback : ι) :
    Monotone (scheduleNodes a d fallback) := by
  apply monotone_nat_of_le_succ
  intro j
  exact sub_nonneg.mp ((scheduleNodes_step a d fallback j).symm ▸ hd _)

private noncomputable def cellSchedule (a : ℝ) (d : ι → ℝ) (fallback : ι) : ℝ → ι :=
  piecewiseCellControl (scheduleNodes a d fallback) (fun j _ ↦ scheduleAction fallback j)
    fallback (Fintype.card ι)

/-- The canonical pure control on a fixed mesh. Within every cell each action
is applied for its prescribed duration in a single fixed order. -/
noncomputable def ordinaryDwellFromDurations (c : ℕ → ℝ) (n : ℕ) (d : ℕ → ι → ℝ)
    (fallback : ι) : ℝ → ι :=
  piecewiseCellControl c (fun j ↦ cellSchedule (c j) (d j) fallback) fallback n

variable [MeasurableSpace ι]

/-- Canonical ordinary dwell controls are measurable. -/
theorem measurable_ordinaryDwellFromDurations (c : ℕ → ℝ) (n : ℕ) (d : ℕ → ι → ℝ)
    (fallback : ι) : Measurable (ordinaryDwellFromDurations c n d fallback) := by
  apply measurable_piecewiseCellControl
  intro j
  exact measurable_piecewiseCellControl _ _ (fun _ ↦ measurable_const) _ _

variable [MeasurableSingletonClass ι] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem integral_cellSchedule (q : ι → E) {a b : ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hds : ∑ i, d i = b - a) (fallback : ι) :
    (∫ s in a..b, q (cellSchedule a d fallback s)) = ∑ i, d i • q i := by
  classical
  let p := scheduleNodes a d fallback
  let u := cellSchedule a d fallback
  let N := Fintype.card ι
  have hp : Monotone p := monotone_scheduleNodes a hd fallback
  have hp₀ : p 0 = a := scheduleNodes_zero a d fallback
  have hpN : p N = b := by
    change scheduleNodes a d fallback (Fintype.card ι) = b
    rw [scheduleNodes_card, hds]
    ring
  have hu : Measurable u := measurable_piecewiseCellControl p _ (fun _ ↦ measurable_const) _ _
  have hqm : StronglyMeasurable q := (SimpleFunc.ofFinite q).stronglyMeasurable
  have hi {l r : ℝ} : IntervalIntegrable (fun s ↦ q (u s)) volume l r := by
    apply intervalIntegrable_iff.2
    have : IsFiniteMeasure (volume.restrict (uIoc l r)) := Real.isFiniteMeasure_restrict_Ioc _ _
    exact Integrable.of_bound (hqm.comp_measurable hu).aestronglyMeasurable
      (∑ i, ‖q i‖) (Eventually.of_forall fun s ↦ Finset.single_le_sum (f := fun i ↦ ‖q i‖)
        (fun i _ ↦ norm_nonneg _) (Finset.mem_univ _))
  have hs (j : ℕ) (hj : j < N) : (∫ t in p j..p (j + 1), q (u t)) =
      d (scheduleAction fallback j) • q (scheduleAction fallback j) := by
    rw [← scheduleNodes_step a d fallback j, ← intervalIntegral.integral_const,
      intervalIntegral.integral_of_le (hp (Nat.le_succ j)),
      intervalIntegral.integral_of_le (hp (Nat.le_succ j))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact congrArg q (piecewiseCellControl_apply p hp _ fallback hj ht)
  change (∫ s in a..b, q (u s)) = ∑ i, d i • q i
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := N)
    (f := fun s ↦ q (u s)) (fun _ _ ↦ hi)
  rw [hp₀, hpN] at hsum
  rw [← hsum]
  calc
    _ = ∑ j ∈ Finset.range N, d (scheduleAction fallback j) • q (scheduleAction fallback j) :=
      Finset.sum_congr rfl fun j hj ↦ hs j (Finset.mem_range.mp hj)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ d (scheduleAction fallback j) •
        q (scheduleAction fallback j))]
      have he (j : Fin N) : scheduleAction fallback j = (Fintype.equivFin ι).symm j :=
        dite_eq_left j.2
      simp_rw [he]
      exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun i ↦ d i • q i)

/-- A canonical dwell schedule integrates every frozen profile against the
prescribed action durations on each cell. -/
theorem integral_ordinaryDwellFromDurations (q : ι → E) (c : ℕ → ℝ) (hc : Monotone c)
    (n : ℕ) (d : ℕ → ι → ℝ) (fallback : ι) {j : ℕ} (hj : j < n)
    (hd : ∀ i, 0 ≤ d j i) (hds : ∑ i, d j i = c (j + 1) - c j) :
    (∫ s in c j..c (j + 1), q (ordinaryDwellFromDurations c n d fallback s)) =
      ∑ i, d j i • q i := by
  rw [← integral_cellSchedule q hd hds fallback,
    intervalIntegral.integral_of_le (hc (Nat.le_succ j)),
    intervalIntegral.integral_of_le (hc (Nat.le_succ j))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact congrArg q (piecewiseCellControl_apply c hc _ fallback hj ht)

variable {P : Type*} [TopologicalSpace P] {T : ℝ}

set_option maxHeartbeats 650000 in
-- The fixed-cell control is compared by summing the movement of each inner breakpoint.
/-- A fixed mesh and continuous action durations give a continuous family of
actual canonical ordinary trajectories for a bounded spatially Lipschitz system. -/
theorem exists_continuous_dwellTrajectories_on_cells
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (K : ℝ≥0) (hK : ∀ i t, LipschitzWith K (fun x ↦ F i (t, x)))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ i t, t ∈ Icc 0 T → ∀ x, ‖F i (t, x)‖ ≤ M)
    (x₀ : E) (c : ℕ → ℝ) (hc : Monotone c) (n : ℕ) (hc₀ : c 0 = 0) (hcn : c n = T)
    (d : P → ℕ → ι → ℝ) (hd₀ : ∀ p j, j < n → ∀ i, 0 ≤ d p j i)
    (hds : ∀ p j, j < n → ∑ i, d p j i = c (j + 1) - c j)
    (hd : ∀ j < n, ∀ i, Continuous (fun p ↦ d p j i)) (fallback : ι) :
    let u (p : P) := ordinaryDwellFromDurations c n (d p) fallback
    ∃ z : P → C(Icc 0 T, E), Continuous z ∧ ∀ p,
      IsCaratheodorySolutionOn (fun s ↦ z p (projIcc 0 T hT s))
        (fun s x ↦ F (u p s) (s, x)) 0 x₀ (Icc 0 T) := by
  intro u
  let nodes (p : P) (j : ℕ) := scheduleNodes (c j) (d p j) fallback
  let err (q p : P) := ∑ j ∈ Finset.range n,
    ∑ k ∈ Finset.range (Fintype.card ι + 1), |nodes q j k - nodes p j k|
  refine exists_continuous_switchedTrajectories_of_disagreementBound hT F hF K hK hM₀ hM
    x₀ u (fun p ↦ measurable_ordinaryDwellFromDurations c n (d p) fallback) err
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun p ↦ by simp [err]) (fun p ↦ ?_) (fun q p ↦ ?_)
  · have hn (j : ℕ) (hj : j < n) (k : ℕ) : Continuous (fun p ↦ nodes p j k) :=
      continuous_const.add (continuous_finsetSum _ fun i _ ↦ hd j hj _)
    have he : Continuous (fun q ↦ err q p) := continuous_finsetSum _ fun j hj ↦
      continuous_finsetSum _ fun k _ ↦ ((hn j (Finset.mem_range.mp hj) k).sub continuous_const).abs
    exact he.continuousAt
  · let S (j : ℕ) := {s ∈ Ioc (c j) (c (j + 1)) | u q s ≠ u p s}
    have hs : {s ∈ Ioc (0 : ℝ) T | u q s ≠ u p s} ⊆ ⋃ j ∈ Finset.range n, S j := by
      intro s hs
      have hm : s ∈ Ioc (c 0) (c n) := by rw [hc₀, hcn]; exact hs.1
      obtain ⟨j, hj, hjt⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n c hm)
      exact mem_iUnion₂.mpr ⟨j, hj, hjt, hs.2⟩
    apply (measure_mono hs).trans ((measure_biUnion_finset_le _ S).trans ?_)
    change ∑ j ∈ Finset.range n, volume (S j) ≤ ENNReal.ofReal (err q p)
    rw [show err q p = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (Fintype.card ι + 1),
      |nodes q j k - nodes p j k| from rfl, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    apply Finset.sum_le_sum
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have hmass := volume_piecewiseCellControl_disagreement_le (nodes q j) (nodes p j)
      (monotone_scheduleNodes (c j) (hd₀ q j hjn) fallback)
      (monotone_scheduleNodes (c j) (hd₀ p j hjn) fallback)
      (Fintype.card ι) (scheduleAction fallback) fallback
    have hzero : nodes q j 0 = c j := scheduleNodes_zero _ _ _
    have hlast : nodes q j (Fintype.card ι) = c (j + 1) := by
      rw [show nodes q j (Fintype.card ι) = c j + ∑ i, d q j i from scheduleNodes_card _ _ _,
        hds q j hjn]
      ring
    change volume {s ∈ Ioc (nodes q j 0) (nodes q j (Fintype.card ι)) |
      cellSchedule (c j) (d q j) fallback s ≠ cellSchedule (c j) (d p j) fallback s} ≤ _ at hmass
    rw [hzero, hlast] at hmass
    apply (measure_mono ?_).trans hmass
    intro s hs
    refine ⟨hs.1, ?_⟩
    rw [← piecewiseCellControl_apply c hc (fun k ↦ cellSchedule (c k) (d q k) fallback)
      fallback hjn hs.1, ← piecewiseCellControl_apply c hc
      (fun k ↦ cellSchedule (c k) (d p k) fallback) fallback hjn hs.1]
    exact hs.2

set_option maxHeartbeats 650000 in
-- Each coordinate integral supplies a dwell duration and determines the exact frozen match.
/-- A common mesh gives continuous ordinary approximations to a parameterized
family of relaxed trajectories. The integrated action weights are continuous
in the parameter. The spatial Lipschitz constant and the nominal velocity
modulus give an error bound uniform in that parameter. -/
theorem exists_continuous_chattering_on_cells
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (K : ℝ≥0) (hK : ∀ i t, LipschitzWith K (fun x ↦ F i (t, x)))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ i t, t ∈ Icc 0 T → ∀ x, ‖F i (t, x)‖ ≤ M)
    (x₀ : E) (c : ℕ → ℝ) (hc : Monotone c) (n : ℕ) (hc₀ : c 0 = 0) (hcn : c n = T)
    {δ ω : ℝ} (hδ : 0 ≤ δ) (hω : 0 ≤ ω) (hmesh : ∀ j < n, c (j + 1) - c j ≤ δ)
    (w : P → ℝ → ι → ℝ) (hw : ∀ p s, w p s ∈ finiteActionSimplex ι)
    (hwm : ∀ p i, StronglyMeasurable (fun s ↦ w p s i))
    (hwi : ∀ j < n, ∀ i, Continuous (fun p ↦ ∫ s in c j..c (j + 1), w p s i))
    (γ : P → C(Icc 0 T, E))
    (hγ : ∀ p (t : Icc (0 : ℝ) T), γ p t = x₀ + ∫ s in 0..(t : ℝ),
      ∑ i, w p s i • F i (s, γ p (projIcc 0 T hT s)))
    (hosc : ∀ p i s t, s ∈ Icc 0 T → t ∈ Icc 0 T → |s - t| ≤ δ →
      ‖F i (s, γ p (projIcc 0 T hT s)) - F i (t, γ p (projIcc 0 T hT t))‖ ≤ ω)
    (fallback : ι) :
    ∃ (u : P → ℝ → ι) (z : P → C(Icc 0 T, E)), Continuous z ∧ ∀ p,
      Measurable (u p) ∧
      IsCaratheodorySolutionOn (fun s ↦ z p (projIcc 0 T hT s))
        (fun s x ↦ F (u p s) (s, x)) 0 x₀ (Icc 0 T) ∧
      ‖z p - γ p‖ ≤ (2 * ω * T + 2 * M * δ) * Real.exp ((K : ℝ) * T) := by
  let d (p : P) (j : ℕ) (i : ι) := ∫ s in c j..c (j + 1), w p s i
  have hwI (p : P) (i : ι) (a b : ℝ) : IntervalIntegrable (fun s ↦ w p s i) volume a b := by
    apply intervalIntegrable_iff.2
    have : IsFiniteMeasure (volume.restrict (uIoc a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
    refine Integrable.of_bound (hwm p i).aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((hw p s).1 i)]
    exact (Finset.single_le_sum (f := w p s) (fun j _ ↦ (hw p s).1 j) (Finset.mem_univ _)).trans_eq
      (hw p s).2
  have hd₀ (p : P) (j : ℕ) (_ : j < n) (i : ι) : 0 ≤ d p j i :=
    intervalIntegral.integral_nonneg_of_forall (hc (Nat.le_succ j)) (fun s ↦ (hw p s).1 i)
  have hds (p : P) (j : ℕ) (_ : j < n) : ∑ i, d p j i = c (j + 1) - c j := by
    dsimp only [d]
    rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hwI p i _ _)]
    simp_rw [fun s ↦ (hw p s).2]
    simp
  obtain ⟨z, hzc, hz⟩ := exists_continuous_dwellTrajectories_on_cells hT F hF K hK hM₀ hM
    x₀ c hc n hc₀ hcn d hd₀ hds hwi fallback
  let u (p : P) := ordinaryDwellFromDurations c n (d p) fallback
  have hu (p : P) : Measurable (u p) := measurable_ordinaryDwellFromDurations c n (d p) fallback
  refine ⟨u, z, hzc, fun p ↦ ⟨hu p, hz p, ?_⟩⟩
  have hmatch (j : ℕ) (hj : j < n) (q : ι → E) :
      (∫ s in c j..c (j + 1), q (u p s)) = ∫ s in c j..c (j + 1), ∑ i, w p s i • q i := by
    rw [integral_ordinaryDwellFromDurations q c hc n (d p) fallback hj (hd₀ p j hj) (hds p j hj)]
    have he (i : ι) : IntervalIntegrable (fun s ↦ w p s i • q i) volume (c j) (c (j + 1)) :=
      ⟨(hwI p i _ _).1.smul_const (q i), (hwI p i _ _).2.smul_const (q i)⟩
    rw [intervalIntegral.integral_finsetSum (fun i _ ↦ he i)]
    simp only [intervalIntegral.integral_smul_const, d]
  let f (i : ι) (s : ℝ) := F i (s, γ p (projIcc 0 T hT s))
  have hf (i : ι) : Continuous (f i) :=
    (hF i).comp (continuous_id.prodMk ((γ p).continuous.comp continuous_projIcc))
  have he := norm_ordinarySwitch_primitiveDefect_le_of_matching_cells (w p) (hw p) (hwm p)
    c hc n hδ hmesh (u p) (hu p) hmatch f M ω (fun i ↦ (hf i).stronglyMeasurable) hM₀ hω
  simp only [hc₀, hcn, sub_zero] at he
  have hdefect := he (fun i s hs ↦ hM i s hs _) (hosc p)
  obtain ⟨z', hz', herror⟩ := exists_switchedTrajectory_of_primitive_defect hT F hF K hK
    (u p) (hu p) x₀ (w p) (hw p) (hwm p) (γ p) (hγ p) (by positivity) hdefect
  obtain ⟨_, _, huniq⟩ := existsUnique_boundedSwitchedTrajectory hT F hF K hK hM (u p) (hu p) x₀
  simpa only [(huniq z' hz').trans (huniq (z p) (hz p)).symm] using herror

set_option maxHeartbeats 650000 in
-- A common modulus on the compact parameter-time product selects the uniform mesh.
/-- On a compact metric parameter space, continuous relaxed trajectories and
continuous integrated weights admit arbitrarily accurate continuous ordinary
approximations for a bounded spatially Lipschitz system. -/
theorem exists_continuous_chattering_approximation
    {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (K : ℝ≥0) (hK : ∀ i t, LipschitzWith K (fun x ↦ F i (t, x)))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ i t, t ∈ Icc 0 T → ∀ x, ‖F i (t, x)‖ ≤ M)
    (x₀ : E) (w : Q → ℝ → ι → ℝ) (hw : ∀ p s, w p s ∈ finiteActionSimplex ι)
    (hwm : ∀ p i, StronglyMeasurable (fun s ↦ w p s i))
    (hwi : ∀ a b i, Continuous (fun p ↦ ∫ s in a..b, w p s i))
    (γ : Q → C(Icc 0 T, E)) (hγc : Continuous γ)
    (hγ : ∀ p (t : Icc (0 : ℝ) T), γ p t = x₀ + ∫ s in 0..(t : ℝ),
      ∑ i, w p s i • F i (s, γ p (projIcc 0 T hT s)))
    (fallback : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : Q → ℝ → ι) (z : Q → C(Icc 0 T, E)), Continuous z ∧ ∀ p,
      Measurable (u p) ∧
      IsCaratheodorySolutionOn (fun s ↦ z p (projIcc 0 T hT s))
        (fun s x ↦ F (u p s) (s, x)) 0 x₀ (Icc 0 T) ∧ ‖z p - γ p‖ < ε := by
  let cl := projIcc 0 T hT
  let f (z : Q × ℝ) (i : ι) := F i (z.2, γ z.1 (cl z.2))
  have hEval : Continuous (fun z : C(Icc (0 : ℝ) T, E) × (Icc (0 : ℝ) T) ↦ z.1 z.2) :=
    continuous_eval
  have hPair : Continuous (fun z : Q × ℝ ↦ (γ z.1, cl z.2)) :=
    (hγc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
  have he : Continuous (fun z : Q × ℝ ↦ γ z.1 (cl z.2)) := hEval.comp hPair
  have hf : Continuous f := continuous_pi fun i ↦ (hF i).comp (continuous_snd.prodMk he)
  let C := Real.exp ((K : ℝ) * T)
  have hC : 0 < C := Real.exp_pos _
  let ω := ε / (4 * (T + 1) * C)
  have hω : 0 < ω := div_pos hε (by positivity)
  have hcompact : IsCompact ((univ : Set Q) ×ˢ Icc (0 : ℝ) T) := isCompact_univ.prod isCompact_Icc
  obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hf.continuousOn) ω hω
  let cap := min d (ε / (4 * (M + 1) * C))
  have hcap : 0 < cap := lt_min hd (div_pos hε (by positivity))
  obtain ⟨n, hn⟩ := exists_nat_gt (T / cap)
  have hn' : 0 < (n : ℝ) := (div_nonneg hT hcap.le).trans_lt hn
  let δ := T / (n : ℝ)
  have hδ : 0 ≤ δ := div_nonneg hT hn'.le
  have hδcap : δ < cap := (div_lt_iff₀ hn').2 (by
    rw [mul_comm]
    exact (div_lt_iff₀ hcap).1 hn)
  let c (j : ℕ) := (j : ℝ) * δ
  have hc : Monotone c := fun j k hj ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ
  have hc₀ : c 0 = 0 := by simp [c]
  have hcn : c n = T := by dsimp [c, δ]; field_simp
  have hmesh (j : ℕ) (_ : j < n) : c (j + 1) - c j ≤ δ := by
    simp only [c, Nat.cast_add, Nat.cast_one]
    linarith
  have hosc (p : Q) (i : ι) (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
      (hst : |s - t| ≤ δ) : ‖f (p, s) i - f (p, t) i‖ ≤ ω := by
    have hb := hmod (p,s) ⟨mem_univ _, hs⟩ (p,t) ⟨mem_univ _, ht⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact hst.trans_lt (hδcap.trans_le (min_le_left _ _)))
    rw [dist_eq_norm] at hb
    exact ((norm_le_pi_norm (f (p,s) - f (p,t)) i).trans_lt hb).le
  obtain ⟨u, z, hzc, hz⟩ := exists_continuous_chattering_on_cells hT F hF K hK hM₀ hM x₀
    c hc n hc₀ hcn hδ hω.le hmesh w hw hwm (fun j _ i ↦ hwi _ _ i) γ hγ hosc fallback
  refine ⟨u, z, hzc, fun p ↦ ⟨(hz p).1, (hz p).2.1, (hz p).2.2.trans_lt ?_⟩⟩
  have h₁ : ω * (4 * (T + 1) * C) = ε := div_mul_cancel₀ _ (by positivity)
  have h₂ : δ * (4 * (M + 1) * C) < ε :=
    (lt_div_iff₀ (by positivity)).1 (hδcap.trans_le (min_le_right _ _))
  change (2 * ω * T + 2 * M * δ) * C < ε
  nlinarith [mul_nonneg hω.le hC.le, mul_nonneg hδ hC.le]

end OptimalControl

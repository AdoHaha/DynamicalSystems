/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryDwellComparisons
public import DynamicalSystems.Mathlib.Analysis.ODE.IntegralGronwall

/-! Finite-action chattering for state-dependent Carathéodory systems. -/

public noncomputable section

open Set Filter MeasureTheory DynamicalSystems
open scoped Interval Topology NNReal

namespace OptimalControl

variable {ι E : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ}

omit [Fintype ι] [NormedSpace ℝ E] [CompleteSpace E] in
private theorem stronglyMeasurable_finite_switch [Finite ι] (f : ι → ℝ → E)
    (hf : ∀ i, StronglyMeasurable (f i)) {u : ℝ → ι} (hu : Measurable u) :
    StronglyMeasurable (fun s ↦ f (u s) s) := by
  classical
  let := Fintype.ofFinite ι
  have he : (fun s ↦ f (u s) s) = ∑ i, (u ⁻¹' {i}).indicator (f i) := by
    funext s
    simp only [Finset.sum_apply, indicator_apply, mem_preimage, mem_singleton_iff]
    rw [Finset.sum_ite_eq]
    simp
  rw [he]
  exact Finset.stronglyMeasurable_sum _ fun i _ ↦
    (hf i).indicator (hu (measurableSet_singleton i))

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem intervalIntegrable_bounded_process {f : ℝ → E} {C : ℝ}
    (a b : ℝ) (hf : StronglyMeasurable f) (hfC : ∀ t ∈ uIoc a b, ‖f t‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  apply intervalIntegrable_iff.2
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall hfC))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [CompleteSpace E] in
private theorem norm_simplex_sum_le (w : ι → ℝ) (hw : w ∈ finiteActionSimplex ι)
    (f : ι → E) {M : ℝ} (hM : ∀ i, ‖f i‖ ≤ M) : ‖∑ i, w i • f i‖ ≤ M := by
  calc
    _ ≤ ∑ i, ‖w i • f i‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw.1 i)]
      exact mul_le_mul_of_nonneg_left (hM i) (hw.1 i)
    _ = M := by rw [← Finset.sum_mul, hw.2, one_mul]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [CompleteSpace E] in
private theorem intervalIntegrable_simplex_profile (w : ℝ → ι → ℝ)
    (hw : ∀ s, w s ∈ finiteActionSimplex ι) (hwm : ∀ i, StronglyMeasurable (fun s ↦ w s i))
    (f : ι → ℝ → E) (hf : ∀ i, StronglyMeasurable (f i))
    (a b : ℝ) {M : ℝ} (hM : ∀ i s, s ∈ uIoc a b → ‖f i s‖ ≤ M) :
    IntervalIntegrable (fun s ↦ ∑ i, w s i • f i s) volume a b := by
  have he : (fun s ↦ ∑ i, w s i • f i s) = ∑ i, (fun s ↦ w s i) • f i := by
    funext s
    rw [Finset.sum_apply]
    rfl
  apply intervalIntegrable_bounded_process a b _ (fun s hs ↦
    norm_simplex_sum_le (w s) (hw s) (fun i ↦ f i s) (fun i ↦ hM i s hs))
  rw [he]
  exact Finset.stronglyMeasurable_sum _ fun i _ ↦ (hwm i).smul (hf i)

set_option maxHeartbeats 650000 in
-- Comparing the two integral equations separates primitive forcing from state error.
/-- A measurable pure control with uniformly small velocity primitive defect
along a relaxed path has an actual Carathéodory trajectory within the
Gronwall bound. The Lipschitz bound is common to all actions and times. -/
theorem exists_switchedTrajectory_of_primitive_defect
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (K : ℝ≥0) (hK : ∀ i t, LipschitzWith K (fun x ↦ F i (t, x)))
    (u : ℝ → ι) (hu : Measurable u) (x₀ : E)
    (w : ℝ → ι → ℝ) (hw : ∀ s, w s ∈ finiteActionSimplex ι)
    (hwm : ∀ i, StronglyMeasurable (fun s ↦ w s i)) (γ : C(Icc 0 T, E))
    (hγ : ∀ t : Icc (0 : ℝ) T, γ t = x₀ + ∫ s in 0..(t : ℝ),
      ∑ i, w s i • F i (s, γ (projIcc 0 T hT s)))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdefect : ∀ t ∈ Icc (0 : ℝ) T, ‖∫ s in 0..t,
      F (u s) (s, γ (projIcc 0 T hT s)) - ∑ i, w s i • F i (s, γ (projIcc 0 T hT s))‖ ≤ ε) :
    ∃ z : C(Icc 0 T, E),
      IsCaratheodorySolutionOn (fun s ↦ z (projIcc 0 T hT s))
        (fun s x ↦ F (u s) (s, x)) 0 x₀ (Icc 0 T) ∧
      ‖z - γ‖ ≤ ε * Real.exp ((K : ℝ) * T) := by
  let cl := projIcc 0 T hT
  let φ (z : C(Icc 0 T, E)) (i : ι) (s : ℝ) := F i (s, z (cl s))
  have hφ (z : C(Icc 0 T, E)) (i : ι) : Continuous (φ z i) :=
    (hF i).comp (continuous_id.prodMk (z.continuous.comp continuous_projIcc))
  have hb (z : C(Icc 0 T, E)) : ∃ M : ℝ, ∀ i s, s ∈ Icc 0 T → ‖φ z i s‖ ≤ M := by
    have H (i : ι) : ∃ B ≥ 0, ∀ s : Icc (0 : ℝ) T, ‖φ z i s‖ ≤ B := by
      have hc : Continuous (fun s : Icc (0 : ℝ) T ↦ φ z i s) :=
        (hφ z i).comp continuous_subtype_val
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact ⟨max B 0, le_max_right _ _, fun s ↦ (hB s (mem_univ s)).trans (le_max_left _ _)⟩
    choose B hB₀ hB using H
    exact ⟨∑ i, B i, fun i s hs ↦ (hB i ⟨s, hs⟩).trans
      (Finset.single_le_sum (f := B) (fun j _ ↦ hB₀ j) (Finset.mem_univ i))⟩
  have hInt (z : C(Icc 0 T, E)) : IntervalIntegrable (fun s ↦ φ z (u s) s) volume 0 T := by
    obtain ⟨M, hM⟩ := hb z
    exact intervalIntegrable_bounded_process 0 T
      (stronglyMeasurable_finite_switch (φ z) (fun i ↦ (hφ z i).stronglyMeasurable) hu)
      (fun s hs ↦ hM (u s) s (Ioc_subset_Icc_self (uIoc_of_le hT ▸ hs)))
  obtain ⟨M, hM⟩ := hb γ
  have hWI : IntervalIntegrable (fun s ↦ ∑ i, w s i • φ γ i s) volume 0 T :=
    intervalIntegrable_simplex_profile w hw hwm (φ γ) (fun i ↦ (hφ γ i).stronglyMeasurable) 0 T
      (fun i s hs ↦ hM i s (Ioc_subset_Icc_self (uIoc_of_le hT ▸ hs)))
  have hLip (s : ℝ) (x y : E) :
      ‖F (u s) (s, x) - F (u s) (s, y)‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using (hK (u s) s).dist_le_mul x y
  obtain ⟨z, hz, _⟩ := exists_unique_caratheodory_solution_on_Icc
    (fun s x ↦ F (u s) (s, x)) (fun _ ↦ (K : ℝ)) hT x₀ hInt intervalIntegrable_const
    (Eventually.of_forall fun _ ↦ K.coe_nonneg) (Eventually.of_forall hLip)
  let U (s : ℝ) := ‖z (cl s) - γ (cl s)‖
  have hU : Continuous U := ((z.continuous.comp continuous_projIcc).sub
    (γ.continuous.comp continuous_projIcc)).norm
  have hKU : IntervalIntegrable (fun s ↦ (K : ℝ) * U s) volume 0 T :=
    (continuous_const.mul hU).intervalIntegrable _ _
  have step (t : ℝ) (ht : t ∈ Icc 0 T) : U t ≤ ε + ∫ s in 0..t, (K : ℝ) * U s := by
    have hs : t ∈ uIcc (0 : ℝ) T := uIcc_of_le hT ▸ ht
    have hit (f : ℝ → E) (h : IntervalIntegrable f volume 0 T) : IntervalIntegrable f volume 0 t :=
      h.mono_set (uIcc_subset_uIcc_left hs)
    have hzI := hit _ (hInt z)
    have hγI := hit _ (hInt γ)
    have hwI := hit _ hWI
    have he : z (cl t) - γ (cl t) =
        (∫ s in 0..t, φ z (u s) s - φ γ (u s) s) +
          ∫ s in 0..t, φ γ (u s) s - ∑ i, w s i • φ γ i s := by
      have hzt := hz t ht
      change z (cl t) = x₀ + ∫ s in 0..t, φ z (u s) s at hzt
      have hγt : γ (cl t) = x₀ + ∫ s in 0..t, ∑ i, w s i • φ γ i s := by
        simpa only [cl, projIcc_of_mem hT ht] using hγ ⟨t, ht⟩
      rw [hzt, hγt, intervalIntegral.integral_sub hzI hγI, intervalIntegral.integral_sub hγI hwI,
        add_sub_add_left_eq_sub]
      abel
    have hForce : ‖∫ s in 0..t, φ z (u s) s - φ γ (u s) s‖ ≤
        ∫ s in 0..t, (K : ℝ) * U s :=
      intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s _ ↦ hLip s (z (cl s)) (γ (cl s)))
        (hKU.mono_set (uIcc_subset_uIcc_left hs))
    rw [show U t = ‖z (cl t) - γ (cl t)‖ from rfl, he, add_comm ε]
    exact (norm_add_le _ _).trans (add_le_add hForce (hdefect t ht))
  refine ⟨z, hz, (ContinuousMap.norm_le _ (mul_nonneg hε (Real.exp_pos _).le)).2 fun t ↦ ?_⟩
  have hbound := le_mul_exp_of_le_add_intervalIntegral hT intervalIntegrable_const
    (fun _ _ ↦ K.coe_nonneg) hKU step t t.2
  have htcl : cl t = t := projIcc_of_mem hT t.2
  rw [show U t = ‖(z - γ) t‖ by simp only [U, htcl, ContinuousMap.sub_apply],
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbound
  rw [mul_comm (t : ℝ)] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 K.coe_nonneg)) hε)

/-- A single ordinary dwell schedule matches every frozen action profile on
all mesh cells. The schedule depends on the weight law and mesh alone. -/
theorem exists_ordinarySwitch_matching_cells [Nonempty ι]
    (w : ℝ → ι → ℝ) (hw : ∀ s, w s ∈ finiteActionSimplex ι)
    (hwm : ∀ i, StronglyMeasurable (fun s ↦ w s i)) (c : ℕ → ℝ) (hc : Monotone c) (n : ℕ) :
    ∃ u : ℝ → ι, Measurable u ∧ ∀ j < n, ∀ q : ι → E,
      (∫ s in c j..c (j + 1), q (u s)) = ∫ s in c j..c (j + 1), ∑ i, w s i • q i := by
  classical
  let e (i : ι) : ι → ℝ := Pi.single i 1
  let M := ∑ i, ‖e i‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hM' (i : ι) : ‖e i‖ ≤ M :=
    Finset.single_le_sum (f := fun i ↦ ‖e i‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ _)
  have hmesh (j : ℕ) (hj : j < n) : c (j + 1) - c j ≤ c n - c 0 :=
    sub_le_sub (hc (Nat.succ_le_iff.2 hj)) (hc (Nat.zero_le j))
  obtain ⟨u, hu, hnode, -⟩ := exists_measurable_ordinary_dwell_approximation_on_cells
    e hM hM' w hw hwm c hc n (sub_nonneg.mpr (hc (Nat.zero_le n))) hmesh
  have huI (a b : ℝ) : IntervalIntegrable (fun s ↦ e (u s)) volume a b :=
    intervalIntegrable_bounded_process a b
      (stronglyMeasurable_finite_switch (fun i _ ↦ e i) (fun _ ↦ stronglyMeasurable_const) hu)
      (fun s _ ↦ hM' (u s))
  have hwI (a b : ℝ) : IntervalIntegrable (fun s ↦ ∑ i, w s i • e i) volume a b :=
    intervalIntegrable_simplex_profile w hw hwm (fun i _ ↦ e i)
      (fun _ ↦ stronglyMeasurable_const) a b (fun i _ _ ↦ hM' i)
  refine ⟨u, hu, fun j hj q ↦ ?_⟩
  have hmatch : (∫ s in c j..c (j + 1), e (u s)) = ∫ s in c j..c (j + 1), ∑ i, w s i • e i := by
    rw [← intervalIntegral.integral_interval_sub_left (huI (c 0) (c (j + 1))) (huI (c 0) (c j)),
      ← intervalIntegral.integral_interval_sub_left (hwI (c 0) (c (j + 1))) (hwI (c 0) (c j)),
      hnode j hj.le, hnode (j + 1) hj]
  let L : (ι → ℝ) →L[ℝ] E := ∑ i, (ContinuousLinearMap.proj i).smulRight (q i)
  have hL (v : ι → ℝ) : L v = ∑ i, v i • q i := by
    simp [L]
  have hLe (i : ι) : L (e i) = q i := by
    simp [hL, e, Pi.single_apply, Finset.sum_ite_eq']
  have hq := congrArg L hmatch
  rw [← L.intervalIntegral_comp_comm (huI (c j) (c (j + 1))),
    ← L.intervalIntegral_comp_comm (hwI (c j) (c (j + 1)))] at hq
  simpa only [map_sum, map_smul, hLe] using hq

set_option maxHeartbeats 650000 in
-- Matching each frozen integral leaves only cell oscillation and the final partial cell.
omit [CompleteSpace E] in
/-- Exact matching of the frozen fields on all mesh cells bounds the integrated
velocity error for any velocity profile with a common mesh-scale modulus. -/
theorem norm_ordinarySwitch_primitiveDefect_le_of_matching_cells
    (w : ℝ → ι → ℝ) (hw : ∀ s, w s ∈ finiteActionSimplex ι)
    (hwm : ∀ i, StronglyMeasurable (fun s ↦ w s i))
    (c : ℕ → ℝ) (hc : Monotone c) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmesh : ∀ j < n, c (j + 1) - c j ≤ δ)
    (u : ℝ → ι) (hu : Measurable u)
    (hmatch : ∀ j < n, ∀ q : ι → E,
      (∫ s in c j..c (j + 1), q (u s)) = ∫ s in c j..c (j + 1), ∑ i, w s i • q i)
    (f : ι → ℝ → E) (M ω : ℝ) (hfm : ∀ i, StronglyMeasurable (f i))
    (hM : 0 ≤ M) (hω : 0 ≤ ω) (hbound : ∀ i s, s ∈ Icc (c 0) (c n) → ‖f i s‖ ≤ M)
    (hosc : ∀ i s t, s ∈ Icc (c 0) (c n) → t ∈ Icc (c 0) (c n) → |s - t| ≤ δ →
      ‖f i s - f i t‖ ≤ ω) (t : ℝ) (ht : t ∈ Icc (c 0) (c n)) :
    ‖∫ s in c 0..t, f (u s) s - ∑ i, w s i • f i s‖ ≤ 2 * ω * (c n - c 0) + 2 * M * δ := by
  let D (s : ℝ) := f (u s) s - ∑ i, w s i • f i s
  have hfs := stronglyMeasurable_finite_switch f hfm hu
  have hInt {a b : ℝ} (ha : c 0 ≤ a) (hab : a ≤ b) (hb : b ≤ c n) :
      IntervalIntegrable D volume a b := by
    have hs (s : ℝ) (hs : s ∈ uIoc a b) : s ∈ Icc (c 0) (c n) := by
      rw [uIoc_of_le hab] at hs
      exact ⟨ha.trans hs.1.le, hs.2.trans hb⟩
    exact (intervalIntegrable_bounded_process a b hfs (fun s h ↦ hbound (u s) s (hs s h))).sub
      (intervalIntegrable_simplex_profile w hw hwm f hfm a b (fun i s h ↦ hbound i s (hs s h)))
  have hcell (j : ℕ) (hj : j < n) :
      ‖∫ s in c j..c (j + 1), D s‖ ≤ 2 * ω * (c (j + 1) - c j) := by
    let q (i : ι) := f i (c j)
    let freeze (s : ℝ) := q (u s) - ∑ i, w s i • q i
    let err (s : ℝ) := f (u s) s - q (u s) - ∑ i, w s i • (f i s - q i)
    have hle : c j ≤ c (j + 1) := hc (Nat.le_succ j)
    have hleft : c j ∈ Icc (c 0) (c n) := ⟨hc (Nat.zero_le j), hc hj.le⟩
    have hright : c (j + 1) ≤ c n := hc hj
    have he (s : ℝ) (hs : s ∈ uIoc (c j) (c (j + 1))) (i : ι) : ‖f i s - q i‖ ≤ ω := by
      rw [uIoc_of_le hle] at hs
      refine hosc i s (c j) ⟨hleft.1.trans hs.1.le, hs.2.trans hright⟩ hleft ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
      exact (sub_le_sub_right hs.2 _).trans (hmesh j hj)
    have hq₁ : IntervalIntegrable (fun s ↦ q (u s)) volume (c j) (c (j + 1)) :=
      intervalIntegrable_bounded_process _ _
        (stronglyMeasurable_finite_switch (fun i _ ↦ q i) (fun _ ↦ stronglyMeasurable_const) hu)
        (fun s _ ↦ hbound (u s) _ hleft)
    have hq₂ : IntervalIntegrable (fun s ↦ ∑ i, w s i • q i) volume (c j) (c (j + 1)) :=
      intervalIntegrable_simplex_profile w hw hwm (fun i _ ↦ q i)
        (fun _ ↦ stronglyMeasurable_const) _ _ (fun i _ _ ↦ hbound i _ hleft)
    have hfrozen : (∫ s in c j..c (j + 1), freeze s) = 0 := by
      change (∫ s in c j..c (j + 1), q (u s) - ∑ i, w s i • q i) = 0
      rw [intervalIntegral.integral_sub hq₁ hq₂, hmatch j hj q, sub_self]
    have hde : (∫ s in c j..c (j + 1), err s) = ∫ s in c j..c (j + 1), D s := by
      have heq : err = fun s ↦ D s - freeze s := by
        funext s
        simp only [err, D, freeze, smul_sub, Finset.sum_sub_distrib]
        abel
      rw [heq, intervalIntegral.integral_sub (hInt hleft.1 hle hright) (hq₁.sub hq₂),
        hfrozen, sub_zero]
    rw [← hde, ← abs_of_nonneg (sub_nonneg.mpr hle)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    calc
      _ ≤ ‖f (u s) s - q (u s)‖ + ‖∑ i, w s i • (f i s - q i)‖ := norm_sub_le _ _
      _ ≤ ω + ω := add_le_add (he s hs (u s))
        (norm_simplex_sum_le (w s) (hw s) _ (he s hs))
      _ = 2 * ω := by ring
  have hnode (j : ℕ) (hj : j ≤ n) :
      ‖∫ s in c 0..c j, D s‖ ≤ 2 * ω * (c j - c 0) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals
      (fun k hk ↦ hInt (hc (Nat.zero_le k)) (hc (Nat.le_succ k))
        (hc ((Nat.succ_le_iff.2 hk).trans hj)))]
    calc
      _ ≤ ∑ k ∈ Finset.range j, ‖∫ s in c k..c (k + 1), D s‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range j, 2 * ω * (c (k + 1) - c k) := Finset.sum_le_sum fun k hk ↦
        hcell k ((Finset.mem_range.mp hk).trans_le hj)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub c]
  change ‖∫ s in c 0..t, D s‖ ≤ _
  rcases ht.1.eq_or_lt with he | hlt
  · rw [← he, intervalIntegral.integral_same, norm_zero]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hc (Nat.zero_le n))))
      (by positivity)
  obtain ⟨j, hj, hjt⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n c ⟨hlt, ht.2⟩)
  have hjn := Finset.mem_range.mp hj
  have hleft : c 0 ≤ c j := hc (Nat.zero_le j)
  have hrest : ‖∫ s in c j..t, D s‖ ≤ 2 * M * (t - c j) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hjt.1.le)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le hjt.1.le] at hs
    have hsi : s ∈ Icc (c 0) (c n) := ⟨hleft.trans hs.1.le, hs.2.trans ht.2⟩
    exact (norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (hbound (u s) s hsi)
        (norm_simplex_sum_le (w s) (hw s) _ (fun i ↦ hbound i s hsi)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hInt le_rfl hleft (hc hjn.le)) (hInt hleft hjt.1.le ht.2)]
  apply (norm_add_le _ _).trans
  refine add_le_add ((hnode j hjn.le).trans ?_) (hrest.trans ?_)
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hc hjn.le) _) (by positivity)
  · exact mul_le_mul_of_nonneg_left ((sub_le_sub_right hjt.2 _).trans (hmesh j hjn)) (by positivity)

/-- A pure dwell schedule on the mesh controls the primitive defect for every
velocity profile satisfying the same bound and mesh-scale modulus. -/
theorem exists_ordinarySwitch_primitiveDefect_on_cells [Nonempty ι]
    (w : ℝ → ι → ℝ) (hw : ∀ s, w s ∈ finiteActionSimplex ι)
    (hwm : ∀ i, StronglyMeasurable (fun s ↦ w s i))
    (c : ℕ → ℝ) (hc : Monotone c) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmesh : ∀ j < n, c (j + 1) - c j ≤ δ) :
    ∃ u : ℝ → ι, Measurable u ∧ ∀ (f : ι → ℝ → E) (M ω : ℝ),
      (∀ i, StronglyMeasurable (f i)) →
      0 ≤ M → 0 ≤ ω → (∀ i s, s ∈ Icc (c 0) (c n) → ‖f i s‖ ≤ M) →
      (∀ i s t, s ∈ Icc (c 0) (c n) → t ∈ Icc (c 0) (c n) → |s - t| ≤ δ →
        ‖f i s - f i t‖ ≤ ω) →
      ∀ t ∈ Icc (c 0) (c n), ‖∫ s in c 0..t, f (u s) s - ∑ i, w s i • f i s‖ ≤
        2 * ω * (c n - c 0) + 2 * M * δ := by
  obtain ⟨u, hu, hmatch⟩ := exists_ordinarySwitch_matching_cells (E := E) w hw hwm c hc n
  exact ⟨u, hu, norm_ordinarySwitch_primitiveDefect_le_of_matching_cells w hw hwm c hc n
    hδ hmesh u hu hmatch⟩

/-- A fixed mesh and a modulus for the nominal velocities determine a
quantitative trajectory error for measurable ordinary switching. -/
theorem exists_switchedTrajectory_on_cells [Nonempty ι]
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (K : ℝ≥0) (hK : ∀ i t, LipschitzWith K (fun x ↦ F i (t, x)))
    (x₀ : E) (w : ℝ → ι → ℝ) (hw : ∀ s, w s ∈ finiteActionSimplex ι)
    (hwm : ∀ i, StronglyMeasurable (fun s ↦ w s i)) (γ : C(Icc 0 T, E))
    (hγ : ∀ t : Icc (0 : ℝ) T, γ t = x₀ + ∫ s in 0..(t : ℝ),
      ∑ i, w s i • F i (s, γ (projIcc 0 T hT s)))
    (c : ℕ → ℝ) (hc : Monotone c) (n : ℕ) (hc₀ : c 0 = 0) (hcn : c n = T)
    {δ M ω : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hω : 0 ≤ ω)
    (hmesh : ∀ j < n, c (j + 1) - c j ≤ δ)
    (hbound : ∀ i s, s ∈ Icc 0 T → ‖F i (s, γ (projIcc 0 T hT s))‖ ≤ M)
    (hosc : ∀ i s t, s ∈ Icc 0 T → t ∈ Icc 0 T → |s - t| ≤ δ →
      ‖F i (s, γ (projIcc 0 T hT s)) - F i (t, γ (projIcc 0 T hT t))‖ ≤ ω) :
    ∃ (u : ℝ → ι) (z : C(Icc 0 T, E)), Measurable u ∧
      IsCaratheodorySolutionOn (fun s ↦ z (projIcc 0 T hT s))
        (fun s x ↦ F (u s) (s, x)) 0 x₀ (Icc 0 T) ∧
      ‖z - γ‖ ≤ (2 * ω * T + 2 * M * δ) * Real.exp ((K : ℝ) * T) := by
  obtain ⟨u, hu, hdefect⟩ :=
    exists_ordinarySwitch_primitiveDefect_on_cells (E := E) w hw hwm c hc n hδ hmesh
  let f (i : ι) (s : ℝ) := F i (s, γ (projIcc 0 T hT s))
  have hf (i : ι) : Continuous (f i) :=
    (hF i).comp (continuous_id.prodMk (γ.continuous.comp continuous_projIcc))
  simp only [hc₀, hcn, sub_zero] at hdefect
  obtain ⟨z, hz, herror⟩ := exists_switchedTrajectory_of_primitive_defect hT F hF K hK
    u hu x₀ w hw hwm γ hγ (ε := 2 * ω * T + 2 * M * δ) (by positivity)
    (hdefect f M ω (fun i ↦ (hf i).stronglyMeasurable) hM hω hbound hosc)
  exact ⟨u, z, hu, hz, herror⟩

set_option maxHeartbeats 650000 in
-- Uniform continuity determines the mesh needed for the Gronwall accuracy.
/-- Every relaxed trajectory of a finite-action system with a shared global
spatial Lipschitz constant is uniformly approximated by actual ordinary
Carathéodory trajectories with the same initial value. -/
theorem exists_switchedTrajectory_approximation [Nonempty ι]
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (K : ℝ≥0) (hK : ∀ i t, LipschitzWith K (fun x ↦ F i (t, x)))
    (x₀ : E) (w : ℝ → ι → ℝ) (hw : ∀ s, w s ∈ finiteActionSimplex ι)
    (hwm : ∀ i, StronglyMeasurable (fun s ↦ w s i)) (γ : C(Icc 0 T, E))
    (hγ : ∀ t : Icc (0 : ℝ) T, γ t = x₀ + ∫ s in 0..(t : ℝ),
      ∑ i, w s i • F i (s, γ (projIcc 0 T hT s)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → ι) (z : C(Icc 0 T, E)), Measurable u ∧
      IsCaratheodorySolutionOn (fun s ↦ z (projIcc 0 T hT s))
        (fun s x ↦ F (u s) (s, x)) 0 x₀ (Icc 0 T) ∧ ‖z - γ‖ < ε := by
  let f (s : ℝ) (i : ι) := F i (s, γ (projIcc 0 T hT s))
  have hf : Continuous f := continuous_pi fun i ↦
    (hF i).comp (continuous_id.prodMk (γ.continuous.comp continuous_projIcc))
  obtain ⟨M₀, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound (i : ι) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖f s i‖ ≤ M :=
    (norm_le_pi_norm (f s) i).trans ((hb s hs).trans (le_max_left _ _))
  let C := Real.exp ((K : ℝ) * T)
  have hC : 0 < C := Real.exp_pos _
  let ω := ε / (4 * (T + 1) * C)
  have hω : 0 < ω := div_pos hε (by positivity)
  obtain ⟨d, hd, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) ω hω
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
  have hmod (i : ι) (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : |s - t| ≤ δ) :
      ‖f s i - f t i‖ ≤ ω := by
    have hb' := hosc s hs t ht (by
      rw [Real.dist_eq]
      exact hst.trans_lt (hδcap.trans_le (min_le_left _ _)))
    rw [dist_eq_norm] at hb'
    exact ((norm_le_pi_norm (f s - f t) i).trans_lt hb').le
  obtain ⟨u, z, hu, hz, he⟩ := exists_switchedTrajectory_on_cells hT F hF K hK x₀ w hw hwm γ hγ
    c hc n hc₀ hcn hδ hM hω.le hmesh hbound hmod
  refine ⟨u, z, hu, hz, he.trans_lt ?_⟩
  have h₁ : ω * (4 * (T + 1) * C) = ε := div_mul_cancel₀ _ (by positivity)
  have h₂ : δ * (4 * (M + 1) * C) < ε :=
    (lt_div_iff₀ (by positivity)).1 (hδcap.trans_le (min_le_right _ _))
  change (2 * ω * T + 2 * M * δ) * C < ε
  nlinarith [mul_nonneg hω.le hC.le, mul_nonneg hδ hC.le]

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.MeasurablePathConstraintPMP
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.Prod

open MeasureTheory Set Filter OptimalControl
open scoped ENNReal Interval Topology

noncomputable section

namespace MeasurablePathConstraintRegression

private abbrev E := ℝ × ℝ
private abbrev Time := Icc (0 : ℝ) 1
private abbrev U := MeasurableControl 1 E
private theorem hT : (0 : ℝ) ≤ 1 := zero_le_one
private def mid : Time := ⟨1 / 2, by norm_num, by norm_num⟩
private def finish : Time := ⟨1, hT, le_rfl⟩
private abbrev fst := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev snd := ContinuousLinearMap.snd ℝ ℝ ℝ
private def u₁ : E × E →L[ℝ] ℝ := fst.comp (ContinuousLinearMap.fst ℝ E E)
private def u₂ : E × E →L[ℝ] ℝ := snd.comp (ContinuousLinearMap.fst ℝ E E)
private def y : E × E →L[ℝ] ℝ := snd.comp (ContinuousLinearMap.snd ℝ E E)

private def plant : SmoothControlDynamics 1 E E where
  field z := (z.2.1.1, z.2.1.2 + z.2.2.2 ^ 2)
  field_continuous := by fun_prop
  derivative z := u₁.prod (u₂ + (2 * z.2.2.2) • y)
  derivative_continuous := by
    change Continuous (fun z : Time × (E × E) ↦ u₁.prod (u₂ + (2 * z.2.2.2) • y))
    have hc : Continuous (fun z : Time × (E × E) ↦ (2 * z.2.2.2) • y) := by fun_prop
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      (continuous_const.prodMk (continuous_const.add hc))
  hasFDerivAt_field := by
    intro t q
    have h : HasFDerivAt (fun z : E × E ↦ z.2.2 ^ 2) ((2 * q.2.2) • y) q := by
      have hy := (y.hasFDerivAt (x := q)).pow 2
      change HasFDerivAt (fun z : E × E ↦ z.2.2 ^ 2) _ q at hy
      simpa [y, nsmul_eq_mul] using hy
    exact u₁.hasFDerivAt.prodMk (u₂.hasFDerivAt.add h)

private def box : Set E := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
private theorem box_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
private theorem box_convex : Convex ℝ box := (convex_Icc _ _).prod (convex_Icc _ _)
private def κ : C(Unit, Time) := ContinuousMap.const _ mid

private def step (t : ℝ) : ℝ := (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ 1) t
private theorem step_nonneg (t : ℝ) : 0 ≤ step t := by
  unfold step
  by_cases ht : t ∈ Ioc (1 / 2 : ℝ) 1
  · rw [indicator_of_mem ht]; exact zero_le_one
  · rw [indicator_of_notMem ht]
private theorem step_le_one (t : ℝ) : step t ≤ 1 := by
  unfold step
  by_cases ht : t ∈ Ioc (1 / 2 : ℝ) 1
  · rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht]; exact zero_le_one

private def referenceControl : U :=
  MeasurableControl.ofFunction (fun t ↦ (step t, 0))
    (((stronglyMeasurable_const (b := (1 : ℝ))).indicator measurableSet_Ioc).comp_measurable
      continuous_subtype_val.measurable |>.prodMk stronglyMeasurable_const)
    ⟨1, fun t ↦ by
      simpa [Prod.norm_def, Real.norm_of_nonneg (step_nonneg t)] using step_le_one t⟩

private theorem referenceControl_mem (t : Time) : referenceControl t ∈ box := by
  show (step t, (0 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  exact ⟨⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (step_nonneg t), step_le_one t⟩, by norm_num⟩

private def path : C(Time, E) :=
  ⟨fun t ↦ (max (t - 1 / 2) 0, 0), by fun_prop⟩

private theorem path_mid : path mid = 0 := by
  change (max (1 / 2 - 1 / 2) 0, (0 : ℝ)) = _
  norm_num

private theorem path_end : path finish = (1 / 2, 0) := by
  change (max (1 - 1 / 2) 0, (0 : ℝ)) = _
  norm_num

private theorem A_zero : plant.measurableStateCoefficient hT referenceControl path = 0 := by
  funext t
  apply ContinuousLinearMap.ext
  intro v
  simp [SmoothControlDynamics.measurableStateCoefficient, plant, path, u₁, u₂, y]

private theorem B_id : plant.measurableControlCoefficient hT referenceControl path =
    fun _ ↦ ContinuousLinearMap.id ℝ E := by
  funext t
  apply ContinuousLinearMap.ext
  intro v
  simp [SmoothControlDynamics.measurableControlCoefficient, plant, path, u₁, u₂, y]

private theorem intervalIntegrable_bounded {W : Type*} [NormedAddCommGroup W]
    {f : ℝ → W} (h : StronglyMeasurable f) {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M)
    {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (integrable_const M).mono' h.aestronglyMeasurable (Eventually.of_forall hM)

private theorem field_integrable (v : U) (z : C(Time, E)) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ plant.field
      (projIcc 0 1 hT s, v (projIcc 0 1 hT s), z (projIcc 0 1 hT s))) volume a b := by
  let f (s : ℝ) := v (projIcc 0 1 hT s)
  let g (s : ℝ) := z (projIcc 0 1 hT s)
  have hf : StronglyMeasurable f :=
    v.stronglyMeasurable.comp_measurable continuous_projIcc.measurable
  have hg : StronglyMeasurable g :=
    (z.continuous.comp continuous_projIcc).stronglyMeasurable
  have hmeas : StronglyMeasurable (fun s ↦ plant.field (projIcc 0 1 hT s, f s, g s)) :=
    plant.field_continuous.comp_stronglyMeasurable
      (continuous_projIcc.stronglyMeasurable.prodMk (hf.prodMk hg))
  apply intervalIntegrable_bounded hmeas (M := ‖v‖ + ‖z‖ ^ 2) _ hab
  intro s
  have hx : |(f s).1| ≤ ‖v‖ := (norm_fst_le (f s)).trans (v.norm_apply_le _)
  have hy : |(f s).2| ≤ ‖v‖ := (norm_snd_le (f s)).trans (v.norm_apply_le _)
  have hz : |(g s).2| ≤ ‖z‖ := (norm_snd_le (g s)).trans (z.norm_coe_le_norm _)
  change max ‖(f s).1‖ ‖(f s).2 + (g s).2 ^ 2‖ ≤ _
  refine max_le (hx.trans (le_add_of_nonneg_right (sq_nonneg _))) ((norm_add_le _ _).trans ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact add_le_add hy (by nlinarith [abs_mul_abs_self ((g s).2), abs_nonneg ((g s).2)])

private theorem integral_step (t : Time) :
    (∫ s in 0..(t : ℝ), step s) = max ((t : ℝ) - 1 / 2) 0 := by
  rw [intervalIntegral.integral_of_le t.property.1]
  unfold step
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hset : Ioc (1 / 2 : ℝ) 1 ∩ Ioc 0 t = Ioc (1 / 2 : ℝ) t := by
    ext s
    constructor
    · exact fun h ↦ ⟨h.1.1, h.2.2⟩
    · exact fun h ↦ ⟨⟨h.1, h.2.trans t.property.2⟩,
        (by norm_num : (0 : ℝ) ≤ 1 / 2).trans_lt h.1, h.2⟩
  rw [hset, integral_const, smul_eq_mul, mul_one]
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.toReal_ofReal'

private theorem reference_trajectory : plant.IsMeasurableTrajectory hT 0 referenceControl path := by
  let f (s : ℝ) := plant.field
    (projIcc 0 1 hT s, referenceControl (projIcc 0 1 hT s), path (projIcc 0 1 hT s))
  intro t ht
  change path (projIcc 0 1 hT t) = 0 + ∫ s in 0..t, f s
  rw [projIcc_of_mem hT ht, zero_add]
  have hi : IntervalIntegrable f volume 0 t := field_integrable referenceControl path ht.1
  apply Prod.ext
  · change max (t - 1 / 2) 0 = fst (∫ s in 0..t, f s)
    rw [← fst.intervalIntegral_comp_comm hi, ← integral_step ⟨t, ht⟩]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    change step s = step (projIcc 0 1 hT s)
    rw [projIcc_of_mem hT ⟨hs.1, hs.2.trans ht.2⟩]
  · change 0 = snd (∫ s in 0..t, f s)
    rw [← snd.intervalIntegral_comp_comm hi]
    have hzero (s : ℝ) : snd (f s) = 0 := by
      change (0 : ℝ) + 0 ^ 2 = 0
      norm_num
    simp [hzero]

private theorem endpoint_value_le {v : U} {z : C(Time, E)}
    (hv : ∀ t, v t ∈ box) (hz : plant.IsMeasurableTrajectory hT 0 v z)
    (hmid : (z mid).1 ≤ 0) : (z finish).1 ≤ 1 / 2 := by
  let f (s : ℝ) := plant.field
    (projIcc 0 1 hT s, v (projIcc 0 1 hT s), z (projIcc 0 1 hT s))
  have h_start := hz mid mid.property
  have h_end := hz finish finish.property
  change z (projIcc 0 1 hT mid) = 0 + ∫ s in 0..(mid : ℝ), f s at h_start
  change z (projIcc 0 1 hT finish) = 0 + ∫ s in 0..(finish : ℝ), f s at h_end
  rw [projIcc_of_mem hT mid.property, zero_add] at h_start
  rw [projIcc_of_mem hT finish.property, zero_add] at h_end
  have hmid_le : (mid : ℝ) ≤ finish := by norm_num [mid, finish]
  have hi₀ : IntervalIntegrable f volume 0 mid := field_integrable v z mid.property.1
  have hi₁ : IntervalIntegrable f volume mid finish := field_integrable v z hmid_le
  have hsum : z finish = z mid + ∫ s in (mid : ℝ)..(finish : ℝ), f s := by
    rw [h_start, h_end, intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁]
  have hbound : (∫ s in (mid : ℝ)..(finish : ℝ), fst (f s)) ≤ 1 / 2 := by
    calc
      _ ≤ ∫ s in (mid : ℝ)..(finish : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hmid_le (fst.integrable_comp hi₁.1 |> fun h ↦
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hmid_le).mpr h) intervalIntegrable_const
          (fun s _ ↦ (hv (projIcc 0 1 hT s)).1.2)
      _ = 1 / 2 := by norm_num [mid, finish, intervalIntegral.integral_const]
  have he := congrArg fst hsum
  rw [map_add, ← fst.intervalIntegral_comp_comm hi₁] at he
  change (z finish).1 = (z mid).1 + _ at he
  linarith

private def constControl (w : E) : U :=
  MeasurableControl.ofFunction (fun _ ↦ w) stronglyMeasurable_const ⟨‖w‖, fun _ ↦ le_rfl⟩

private theorem constControl_apply (w : E) (t : Time) : constControl w t = w := rfl

private def constResponse (w : E) : C(Time, E) :=
  ⟨fun t ↦ (t : ℝ) • w, continuous_subtype_val.smul continuous_const⟩

private theorem constResponse_eq (w : E) (t : Time) : constResponse w t =
    ∫ s in 0..(t : ℝ),
      plant.measurableStateCoefficient hT referenceControl path s
        (constResponse w (projIcc 0 1 hT s)) +
      plant.measurableControlCoefficient hT referenceControl path s
        (constControl w (projIcc 0 1 hT s)) := by
  rw [A_zero, B_id]
  simp [constResponse, constControl_apply, intervalIntegral.integral_const]

private def correction : ℝ →L[ℝ] U :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (constControl (0, 1))

private theorem correction_eq (w : ℝ) : correction w = constControl (0, w) := by
  apply MeasurableControl.ext
  intro t
  change (w • constControl (0, 1)) t = constControl (0, w) t
  simp [constControl_apply]

private theorem correction_feasible :
    ∀ᶠ w in 𝓝 (0 : ℝ), ∀ t, (referenceControl + correction w) t ∈ box := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with w hw t
  have hw' : |w| < 1 := by simpa [Real.dist_eq] using hw
  change referenceControl t + correction w t ∈ box
  rw [correction_eq]
  change (step t + 0, (0 : ℝ) + w) ∈ box
  simp only [add_zero, zero_add]
  exact ⟨⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (step_nonneg t), step_le_one t⟩,
    ⟨(neg_lt_of_abs_lt hw').le, (lt_of_abs_lt hw').le⟩⟩

private def inwardControl : U := referenceControl + constControl (-1 / 2, 0)
private theorem inward_feasible (t : Time) : inwardControl t ∈ box := by
  change (step t + (-1 / 2), 0 + 0) ∈ box
  exact ⟨⟨by linarith [step_nonneg t], by linarith [step_le_one t]⟩, by norm_num⟩
private theorem inward_eq : inwardControl - referenceControl = constControl (-1 / 2, 0) := by
  unfold inwardControl
  abel

private theorem before_mid_control (t : Time) (ht : (t : ℝ) ≤ 1 / 2) :
    referenceControl t = 0 := by
  change (step t, (0 : ℝ)) = _
  unfold step
  rw [indicator_of_notMem (notMem_Ioc_of_le ht)]
  rfl

private theorem after_mid_control (t : Time) (ht : 1 / 2 < (t : ℝ)) :
    referenceControl t = (1, 0) := by
  change (step t, (0 : ℝ)) = _
  unfold step
  rw [indicator_of_mem (show (t : ℝ) ∈ Ioc (1 / 2 : ℝ) 1 from ⟨ht, t.property.2⟩)]

/-- The actual optimal control jumps at the constrained midpoint. -/
theorem referenceControl_discontinuous : ¬ ContinuousAt (fun t ↦ referenceControl t) mid := by
  intro hc
  let seq (n : ℕ) : Time := ⟨1 / 2 + 1 / ((n : ℝ) + 2), by positivity, by
    have h : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith⟩
  have hc_seq : Tendsto seq atTop (𝓝 mid) := by
    apply tendsto_subtype_rng.2
    have h : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
    simpa [mid, seq] using h.const_add (1 / 2 : ℝ)
  have hc_ref := hc.tendsto.comp hc_seq
  have hseq (n : ℕ) : referenceControl (seq n) = (1, 0) :=
    after_mid_control _ (lt_add_of_pos_right _ (by positivity))
  have hconst : Tendsto (fun _ : ℕ ↦ ((1, 0) : E)) atTop (𝓝 (0 : E)) := by
    simpa only [Function.comp_def, hseq, before_mid_control mid (by rfl)] using hc_ref
  have he := tendsto_nhds_unique tendsto_const_nhds hconst
  exact one_ne_zero (congrArg Prod.fst he)

private theorem nominal_field (t : Time) (w : E) : plant.field (t, w, path t) = w := by
  change (w.1, w.2 + 0 ^ 2) = w
  simp

/-- The box-constrained system `x′ = u₁, y′ = u₂ + y²` maximizes `x(1)` with
`x(1/2) ≤ 0` and `y(1) = 0`. Its discontinuous optimal control jumps at
the midpoint. The path multiplier has mass equal to the positive cost
multiplier, so the BV adjoint has a genuine nonzero jump. -/
theorem discontinuous_optimum_has_nonzero_path_multiplier :
    ∃ (α : ℝ) (l : ℝ →L[ℝ] ℝ) (μ : Measure Unit) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ μ.real univ = α ∧
      IsPathMeasureAdjoint Unit 1 hT κ (fun _ ↦ fst) μ
        (plant.measurableStateCoefficient hT referenceControl path) (α • -fst + l.comp snd) p ∧
      p (1 / 2) - Function.leftLim p (1 / 2) = -(α • fst) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ w ∈ box,
        p t (referenceControl (projIcc 0 1 hT t)) ≤ p t w := by
  have hSafe : ∀ q : Unit, fst (path (κ q)) ≤ 0 := by
    intro q
    change (path mid).1 ≤ 0
    simp [path_mid]
  have hopt : ∀ᶠ z : U × C(Time, E) in 𝓝 (referenceControl, path),
      (∀ t, z.1 t ∈ box) → plant.IsMeasurableTrajectory hT 0 z.1 z.2 →
        snd (z.2 finish) = snd (path finish) → (∀ q : Unit, fst (z.2 (κ q)) ≤ 0) →
        -fst (path finish) ≤ -fst (z.2 finish) := by
    refine Eventually.of_forall fun z hz htraj _ hpath ↦ ?_
    have h := endpoint_value_le hz htraj (hpath ())
    rw [path_end]
    exact neg_le_neg h
  have hEndpoint (a : ℝ) :
      ∃ v, plant.IsMeasurableVariation hT referenceControl path (correction a) v ∧
        snd (v finish) = a := by
    refine ⟨constResponse (0, a), ?_, ?_⟩
    · rw [correction_eq]
      exact constResponse_eq (0, a)
    · change 1 * a = a
      ring
  have hInward : ∃ w v, (∀ t, w t ∈ box) ∧
      plant.IsMeasurableVariation hT referenceControl path (w - referenceControl) v ∧
      snd (v finish) = 0 ∧ ∀ q : Unit, fst (path (κ q)) = 0 → fst (v (κ q)) < 0 := by
    refine ⟨inwardControl, constResponse (-1 / 2, 0), inward_feasible, ?_, ?_, ?_⟩
    · rw [inward_eq]
      exact constResponse_eq (-1 / 2, 0)
    · change (1 : ℝ) * 0 = 0
      norm_num
    · intro q _
      change (1 / 2 : ℝ) * (-1 / 2) < 0
      norm_num
  have hA : Continuous (plant.measurableStateCoefficient hT referenceControl path) := by
    rw [A_zero]
    exact continuous_const
  obtain ⟨α, l, μ, p, hα, hμ, _, _, hAdj, hMin⟩ :=
    plant.exists_normal_measurablePathConstraintPMP hT 0 referenceControl path
      reference_trajectory box box_compact box_convex referenceControl_mem hA κ
      (fun q : Unit × E ↦ fst q.2) (fst.continuous.comp continuous_snd) (fun _ ↦ fst)
      continuous_const (fun _ _ ↦ fst.hasFDerivAt)
      (fun z ↦ -fst z) snd (-fst) snd fst.hasFDerivAt.neg snd.hasStrictFDerivAt
      hSafe hopt correction correction_feasible hEndpoint hInward
  have hPointwise : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ w ∈ box,
      p t (referenceControl (projIcc 0 1 hT t)) ≤ p t w := by
    filter_upwards [hMin] with t ht
    dsimp only at ht
    simp only [nominal_field] at ht
    exact ht ((p t).toLinearMap.convexOn box_convex)
  have hmass : μ.real univ = α := by
    have hpos : (volume.restrict (Icc (0 : ℝ) 1)) (Ioo 0 (1 / 2)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr, Real.volume_Ioo]
      · norm_num
      · exact fun s hs ↦ ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩
    obtain ⟨t, ht, hAt⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
      (ae_restrict_of_ae hPointwise)
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩
    have hz : referenceControl (projIcc 0 1 hT t) = 0 := by
      rw [projIcc_of_mem hT htI]
      exact before_mid_control ⟨t, htI⟩ ht.2.le
    rw [hz, map_zero] at hAt
    have hp := hAt (1, 0) (by norm_num [box])
    have hn := hAt (-1, 0) (by norm_num [box])
    have hneg : ((-1, 0) : E) = -((1, 0) : E) := by simp
    rw [hneg, map_neg] at hn
    have hp0 : p t (1, 0) = 0 := le_antisymm (by linarith) hp
    have hterm : p 1 (1, 0) = -α := by
      rw [hAdj.terminal_eq]
      simp
    have hfiber : {q : Unit | t < (κ q : ℝ) ∧ (κ q : ℝ) ≤ 1} = univ := by
      ext q
      change (t < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1) ↔ q ∈ univ
      exact ⟨fun _ ↦ mem_univ q, fun _ ↦ ⟨ht.2, by norm_num⟩⟩
    have hi := hAdj.increment t 1 ht.1.le htI.2 le_rfl
    rw [hfiber, setIntegral_univ, integral_const, A_zero] at hi
    have he := congrArg (fun d : E →L[ℝ] ℝ ↦ d (1, 0)) hi
    simpa [hp0, hterm] using congrArg Neg.neg he.symm
  have hjump := hAdj.jump (1 / 2)
  have heq : {q : Unit | (κ q : ℝ) = 1 / 2} = univ := by
    ext q
    exact ⟨fun _ ↦ mem_univ q, fun _ ↦ rfl⟩
  rw [heq, setIntegral_univ, integral_const, hmass] at hjump
  exact ⟨α, l, μ, p, hα, hμ, hmass, hAdj, hjump, hPointwise⟩

#print axioms referenceControl_discontinuous
#print axioms discontinuous_optimum_has_nonzero_path_multiplier

end MeasurablePathConstraintRegression

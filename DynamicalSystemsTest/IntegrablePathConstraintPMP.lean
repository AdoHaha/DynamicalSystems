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

namespace IntegrablePathConstraintRegression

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
  field z := (z.2.1.1, z.2.1.2 + z.2.1.1 * z.2.2.2 + z.2.2.2 ^ 2)
  field_continuous := by fun_prop
  derivative z := u₁.prod (u₂ + z.2.2.2 • u₁ + (z.2.1.1 + 2 * z.2.2.2) • y)
  derivative_continuous := by
    have hc : Continuous (fun z : Time × (E × E) ↦
        u₂ + z.2.2.2 • u₁ + (z.2.1.1 + 2 * z.2.2.2) • y) := by fun_prop
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk hc)
  hasFDerivAt_field := by
    intro t q
    have h : HasFDerivAt (fun z : E × E ↦ z.2.2 ^ 2) ((2 * q.2.2) • y) q := by
      have hy := (y.hasFDerivAt (x := q)).pow 2
      change HasFDerivAt (fun z : E × E ↦ z.2.2 ^ 2) _ q at hy
      simpa [y, nsmul_eq_mul] using hy
    have hcross := (u₁.hasFDerivAt (x := q)).mul (y.hasFDerivAt (x := q))
    have hd := u₁.hasFDerivAt.prodMk ((u₂.hasFDerivAt.add hcross).add h)
    apply hd.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp [u₁, u₂, y]
    ring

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

private theorem A_apply (t : ℝ) (v : E) :
    plant.measurableStateCoefficient hT referenceControl path t v =
      (0, step (projIcc 0 1 hT t) * v.2) := by
  have href (s : Time) : (referenceControl s).1 = step s := rfl
  simp [SmoothControlDynamics.measurableStateCoefficient, plant, path, href, u₁, u₂, y]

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
  let K := (univ : Set Time) ×ˢ Metric.closedBall (0 : E × E) (max ‖v‖ ‖z‖)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn plant.field_continuous.continuousOn
  refine intervalIntegrable_bounded hmeas (fun s ↦ hM _ ⟨mem_univ _, ?_⟩) hab
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_max (v.norm_apply_le _) (z.norm_coe_le_norm _)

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
      change (0 : ℝ) + step (projIcc 0 1 hT s) * 0 + 0 ^ 2 = 0
      simp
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

private def correctionProfile : U :=
  MeasurableControl.ofFunction (fun t ↦ (0, 1 - step t * t))
    (stronglyMeasurable_const.prodMk
      (stronglyMeasurable_const.sub
        (referenceControl.stronglyMeasurable.fst.mul continuous_subtype_val.stronglyMeasurable)))
    ⟨1, fun t ↦ by
      have h₀ : 0 ≤ step t * t := mul_nonneg (step_nonneg t) t.property.1
      have h₁ : step t * t ≤ 1 := by
        simpa using mul_le_mul (step_le_one t) t.property.2 t.property.1 zero_le_one
      change max ‖(0 : ℝ)‖ ‖1 - step t * t‖ ≤ 1
      simp only [norm_zero, max_le_iff, Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
      exact ⟨zero_le_one, by linarith⟩⟩

private def correction : ℝ →L[ℝ] U :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight correctionProfile

private theorem correction_apply (a : ℝ) (t : Time) :
    correction a t = (0, a * (1 - step t * t)) := by
  change (a * 0, a * (1 - step t * t)) = _
  rw [mul_zero]

private theorem correction_feasible :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ t, (referenceControl + correction a) t ∈ box := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with a ha t
  change referenceControl t + correction a t ∈ box
  rw [correction_apply]
  have h₀ : 0 ≤ step t * t := mul_nonneg (step_nonneg t) t.property.1
  have h₁ : step t * t ≤ 1 := by
    simpa using mul_le_mul (step_le_one t) t.property.2 t.property.1 zero_le_one
  have ha' : |a| ≤ 1 := (show |a| < 1 by simpa [Real.dist_eq] using ha).le
  have hnorm : |a * (1 - step t * t)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁)]
    simpa using mul_le_mul ha' (show 1 - step t * t ≤ 1 by linarith)
      (sub_nonneg.mpr h₁) zero_le_one
  change (step t + 0, (0 : ℝ) + _) ∈ box
  simp only [add_zero, zero_add]
  exact ⟨(referenceControl_mem t).1, abs_le.mp hnorm⟩

private theorem correction_variation (a : ℝ) :
    plant.IsMeasurableVariation hT referenceControl path (correction a) (constResponse (0, a)) := by
  intro t
  change constResponse (0, a) t = ∫ s in 0..(t : ℝ),
    plant.measurableStateCoefficient hT referenceControl path s
      (constResponse (0, a) (projIcc 0 1 hT s)) +
    plant.measurableControlCoefficient hT referenceControl path s (correction a (projIcc 0 1 hT s))
  have hs (s : ℝ) : plant.measurableStateCoefficient hT referenceControl path s
      (constResponse (0, a) (projIcc 0 1 hT s)) +
      plant.measurableControlCoefficient hT referenceControl path s
        (correction a (projIcc 0 1 hT s)) = (0, a) := by
    rw [A_apply, B_id, ContinuousLinearMap.id_apply, correction_apply]
    apply Prod.ext
    · simp
    · change step (projIcc 0 1 hT s) * ((projIcc 0 1 hT s : ℝ) * a) +
        a * (1 - step (projIcc 0 1 hT s) * (projIcc 0 1 hT s : ℝ)) = a
      ring
  symm
  calc
    _ = ∫ _ in (0 : ℝ)..(t : ℝ), ((0, a) : E) :=
      intervalIntegral.integral_congr (fun s _ ↦ hs s)
    _ = constResponse (0, a) t := by simp [intervalIntegral.integral_const, constResponse]

private def inwardControl : U := referenceControl + constControl (-1 / 2, 0)
private theorem inward_feasible (t : Time) : inwardControl t ∈ box := by
  change (step t + (-1 / 2), 0 + 0) ∈ box
  exact ⟨⟨by linarith [step_nonneg t], by linarith [step_le_one t]⟩, by norm_num⟩
private theorem inward_variation :
    plant.IsMeasurableVariation hT referenceControl path
      (inwardControl - referenceControl) (constResponse (-1 / 2, 0)) := by
  have he : inwardControl - referenceControl = constControl (-1 / 2, 0) := by
    unfold inwardControl
    abel
  rw [he]
  intro t
  have hs (s : ℝ) : plant.measurableStateCoefficient hT referenceControl path s
      (constResponse (-1 / 2, 0) (projIcc 0 1 hT s)) +
      plant.measurableControlCoefficient hT referenceControl path s
        (constControl (-1 / 2, 0) (projIcc 0 1 hT s)) = (-1 / 2, 0) := by
    rw [A_apply, B_id, ContinuousLinearMap.id_apply, constControl_apply]
    change (0, step (projIcc 0 1 hT s) * ((projIcc 0 1 hT s : ℝ) * 0)) + _ = _
    simp
  symm
  calc
    _ = ∫ _ in (0 : ℝ)..(t : ℝ), ((-1 / 2, 0) : E) :=
      intervalIntegral.integral_congr (fun s _ ↦ hs s)
    _ = constResponse (-1 / 2, 0) t := by simp [intervalIntegral.integral_const, constResponse]

private theorem before_mid_control (t : Time) (ht : (t : ℝ) ≤ 1 / 2) :
    referenceControl t = 0 := by
  change (step t, (0 : ℝ)) = _
  unfold step
  rw [indicator_of_notMem (notMem_Ioc_of_le ht)]
  rfl

/-- The state Jacobian along the optimum genuinely jumps at the constrained midpoint. -/
theorem nominalJacobian_discontinuous :
    ¬ ContinuousAt (plant.measurableStateCoefficient hT referenceControl path) (1 / 2) := by
  intro hc
  let seq (n : ℕ) : ℝ := 1 / 2 + 1 / ((n : ℝ) + 2)
  have hc_seq : Tendsto seq atTop (𝓝 (1 / 2)) := by
    have h : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
    simpa [seq] using h.const_add (1 / 2 : ℝ)
  let A := plant.measurableStateCoefficient hT referenceControl path
  have hjump (n : ℕ) : A (seq n) (0, 1) = (0, 1) := by
    have hlt : 1 / 2 < seq n := lt_add_of_pos_right _ (by positivity)
    have hle : seq n ≤ 1 := by
      have h : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      change (1 / 2 : ℝ) + 1 / ((n : ℝ) + 2) ≤ 1
      linarith
    have hm : seq n ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hlt.le, hle⟩
    change plant.measurableStateCoefficient hT referenceControl path (seq n) (0, 1) = _
    rw [A_apply, projIcc_of_mem hT hm, mul_one]
    unfold step
    exact congrArg (Prod.mk 0) (indicator_of_mem (show seq n ∈ Ioc (1 / 2 : ℝ) 1 from ⟨hlt, hle⟩) _)
  have h₀ : A (1 / 2) (0, 1) = 0 := by
    change plant.measurableStateCoefficient hT referenceControl path (1 / 2) (0, 1) = _
    have hm : (1 / 2 : ℝ) ∈ Icc 0 1 := mid.property
    rw [A_apply, projIcc_of_mem hT hm, mul_one]
    unfold step
    rw [indicator_of_notMem (notMem_Ioc_of_le le_rfl)]
    rfl
  have hlim := (hc.clm_apply continuousAt_const (g := fun _ ↦ ((0, 1) : E))).tendsto.comp hc_seq
  have hconst : Tendsto (fun _ : ℕ ↦ ((0, 1) : E)) atTop (𝓝 (0 : E)) := by
    change Tendsto (fun n ↦ A (seq n) (0, 1)) atTop (𝓝 (A (1 / 2) (0, 1))) at hlim
    simpa only [hjump, h₀] using hlim
  have he := tendsto_nhds_unique tendsto_const_nhds hconst
  exact one_ne_zero (congrArg Prod.snd he)

private theorem nominal_field (t : Time) (w : E) : plant.field (t, w, path t) = w := by
  change (w.1, w.2 + w.1 * 0 + 0 ^ 2) = w
  simp

private theorem midpoint_mass_and_jump
    {α : ℝ} {l : ℝ →L[ℝ] ℝ} {μ : Measure Unit} {p : ℝ → E →L[ℝ] ℝ}
    (hAdj : IsPathMeasureAdjoint Unit 1 hT κ (fun _ ↦ fst) μ
      (plant.measurableStateCoefficient hT referenceControl path) (α • -fst + l.comp snd) p)
    (hPointwise : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ w ∈ box,
      p t (referenceControl (projIcc 0 1 hT t)) ≤ p t w) :
    μ.real univ = α ∧ p (1 / 2) - Function.leftLim p (1 / 2) = -(α • fst) := by
  have hY : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), p t (0, 1) = 0 := by
    filter_upwards [hPointwise] with t ht
    let x := referenceControl (projIcc 0 1 hT t)
    have hx : x.2 = 0 := rfl
    have hplus : x + ((0, 1) : E) ∈ box := by
      exact ⟨by simpa only [Prod.fst_add, add_zero] using
        (referenceControl_mem (projIcc 0 1 hT t)).1, by simp [hx]⟩
    have hminus : x - ((0, 1) : E) ∈ box := by
      exact ⟨by simpa only [Prod.fst_sub, sub_zero] using
        (referenceControl_mem (projIcc 0 1 hT t)).1, by simp [hx]⟩
    have hp := ht _ hplus
    have hn := ht _ hminus
    change p t x ≤ p t (x + (0, 1)) at hp
    change p t x ≤ p t (x - (0, 1)) at hn
    rw [map_add] at hp
    rw [map_sub] at hn
    linarith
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
    have hzero : (∫ s in t..1, (p s).comp
        (plant.measurableStateCoefficient hT referenceControl path s)) = 0 := by
      rw [intervalIntegral.integral_of_le htI.2]
      apply integral_eq_zero_of_ae
      have hY' := ae_restrict_of_ae_restrict_of_subset
        (show Ioc t 1 ⊆ Icc (0 : ℝ) 1 from fun _ hs ↦ ⟨htI.1.trans hs.1.le, hs.2⟩) hY
      filter_upwards [hY'] with s hs
      apply ContinuousLinearMap.ext
      intro v
      rw [ContinuousLinearMap.comp_apply, A_apply]
      simp only [Pi.zero_apply, zero_apply]
      rw [show (0, step (projIcc 0 1 hT s) * v.2) =
        (step (projIcc 0 1 hT s) * v.2) • ((0, 1) : E) by simp, map_smul, hs, smul_zero]
    rw [hfiber, setIntegral_univ, integral_const, hzero] at hi
    have he := congrArg (fun d : E →L[ℝ] ℝ ↦ d (1, 0)) hi
    simpa [hp0, hterm] using congrArg Neg.neg he.symm
  have hjump := hAdj.jump (1 / 2)
  have heq : {q : Unit | (κ q : ℝ) = 1 / 2} = univ := by
    ext q
    exact ⟨fun _ ↦ mem_univ q, fun _ ↦ rfl⟩
  rw [heq, setIntegral_univ, integral_const, hmass] at hjump
  exact ⟨hmass, hjump⟩

/-- The optimum for `x′ = u₁, y′ = u₂ + u₁*y + y²` has a discontinuous
nominal state Jacobian. The measurable-Jacobian maximum principle yields
a positive midpoint constraint measure and its exact costate jump. -/
theorem discontinuous_jacobian_has_nonzero_path_multiplier :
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
    · exact correction_variation a
    · change 1 * a = a
      ring
  have hInward : ∃ w v, (∀ t, w t ∈ box) ∧
      plant.IsMeasurableVariation hT referenceControl path (w - referenceControl) v ∧
      snd (v finish) = 0 ∧ ∀ q : Unit, fst (path (κ q)) = 0 → fst (v (κ q)) < 0 := by
    refine ⟨inwardControl, constResponse (-1 / 2, 0), inward_feasible, ?_, ?_, ?_⟩
    · exact inward_variation
    · change (1 : ℝ) * 0 = 0
      norm_num
    · intro q _
      change (1 / 2 : ℝ) * (-1 / 2) < 0
      norm_num
  obtain ⟨α, l, μ, p, hα, hμ, _, _, hAdj, hMin⟩ :=
    plant.exists_normal_measurablePathConstraintPMP_measurableState hT 0 referenceControl path
      reference_trajectory box box_compact box_convex referenceControl_mem κ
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
  obtain ⟨hmass, hjump⟩ := midpoint_mass_and_jump hAdj hPointwise
  exact ⟨α, l, μ, p, hα, hμ, hmass, hAdj, hjump, hPointwise⟩

#print axioms nominalJacobian_discontinuous
#print axioms discontinuous_jacobian_has_nonzero_path_multiplier

end IntegrablePathConstraintRegression

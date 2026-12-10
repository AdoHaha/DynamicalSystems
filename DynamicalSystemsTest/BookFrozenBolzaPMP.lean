/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.BookFrozenBolzaPMP

open Set Filter MeasureTheory ContinuousLinearMap OptimalControl
open scoped ContDiff NNReal Topology

namespace BookFrozenBolzaRegression

private abbrev Y := BolzaMayerState ℝ
private noncomputable abbrev N := Module.finrank ℝ (ℝ × ℝ) + 1
private abbrev Dual := ℝ →L[ℝ] ℝ

private noncomputable def penalty (u : ℝ) : ℝ := min (u ^ 2) 1

private theorem penalty_nonneg (u : ℝ) : 0 ≤ penalty u := le_min (sq_nonneg u) zero_le_one

private theorem penalty_le_one (u : ℝ) : penalty u ≤ 1 := min_le_right _ _

private theorem penalty_continuous : Continuous penalty := (continuous_id.pow 2).min continuous_const

private noncomputable def problem : FiniteRelaxedBolzaData ℝ ℝ where
  a := 0
  b := 1
  time_order := zero_le_one
  stateDomain := univ
  controlGraph := univ
  dynamics := fun _ ↦ 0
  runningCost := fun z ↦ z.2.1 + penalty z.2.2
  boundary := {z | z.2.1 = 0}
  terminalCost := fun _ ↦ 0

private def first : Fin N := ⟨0, Nat.succ_pos _⟩

private noncomputable def law : FiniteRelaxedControl N ℝ :=
  (fun i ↦ if i = first then 1 else 0, fun _ ↦ 0)

private theorem weight_nonneg (i : Fin N) : 0 ≤ law.1 i := by
  change 0 ≤ if i = first then (1 : ℝ) else 0
  split <;> norm_num

private theorem weight_sum : ∑ i, law.1 i = 1 := by
  classical
  rw [Finset.sum_eq_single first]
  · simp [law]
  · intro i _ hi
    simp [law, hi]
  · simp

private noncomputable def reference : FiniteRelaxedAdmissiblePair N problem where
  startTime := ⟨0, by simp [problem]⟩
  endTime := ⟨1, by simp [problem]⟩
  time_lt := zero_lt_one
  path := fun _ ↦ 0
  control := fun _ ↦ law
  measurable_control := measurable_const
  continuous_path := continuousOn_const
  state_mem := fun _ _ ↦ mem_univ _
  graph_mem := Eventually.of_forall fun _ ↦ ⟨weight_nonneg, weight_sum, fun _ ↦ mem_univ _⟩
  velocity_integrable := by simp [problem, finiteRelaxedVelocity, IntegrableOn]
  cost_integrable := by simp [problem, finiteRelaxedRunningCost, penalty, law, IntegrableOn]
  integral_law := by simp [problem, finiteRelaxedVelocity]
  boundary_mem := rfl

private theorem reference_global_minimum (q : FiniteRelaxedAdmissiblePair N problem) :
    reference.objective ≤ q.objective := by
  have hx (t : ℝ) (ht : t ∈ Icc (q.startTime : ℝ) q.endTime) : q.path t = 0 := by
    have h := q.integral_law q.startTime (left_mem_Icc.mpr q.time_lt.le) t ht ht.1
    have hzero : q.path q.startTime = 0 := q.boundary_mem
    simpa [problem, finiteRelaxedVelocity, hzero] using h
  have hnonneg : 0 ≤ ∫ t in Icc (q.startTime : ℝ) q.endTime, q.cost t := by
    apply integral_nonneg_of_ae
    filter_upwards [q.graph_mem, ae_restrict_mem measurableSet_Icc] with t hw ht
    change 0 ≤ ∑ i, (q.control t).1 i * (q.path t + penalty ((q.control t).2 i))
    rw [hx t ht]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.1 i) (by simpa using penalty_nonneg _)
  simpa [FiniteRelaxedAdmissiblePair.objective, FiniteRelaxedAdmissiblePair.cost,
    finiteRelaxedRunningCost, problem, reference, penalty, law] using hnonneg

private noncomputable def derivative : ℝ →L[ℝ] Y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp (inr ℝ ℝ ℝ)

private theorem field_eq (t x u : ℝ) :
    problem.bolzaStateField (t, x, u) = derivative x + WithLp.toLp 2 (0, penalty u) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
  change ((0 : ℝ), x + penalty u) = (0 + 0, x + penalty u)
  simp

private theorem field_bound (t x u : ℝ) (hx : x ∈ Metric.ball (0 : ℝ) 1) :
    ‖problem.bolzaStateField (t,x,u)‖ ≤ 2 := by
  change ‖WithLp.toLp 2 ((0 : ℝ), x + penalty u)‖ ≤ 2
  rw [WithLp.norm_toLp_snd]
  have hx' : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  calc
    ‖x + penalty u‖ ≤ ‖x‖ + ‖penalty u‖ := norm_add_le _ _
    _ = ‖x‖ + penalty u := by rw [Real.norm_of_nonneg (penalty_nonneg u)]
    _ ≤ 2 := (add_le_add hx'.le (penalty_le_one u)).trans (by norm_num)

set_option maxHeartbeats 800000 in
-- The test instantiates the fixed-horizon theorem from all original atomic inputs.
/-- A zero trajectory and zero control minimize an actual problem with
unbounded real controls. The local cutoff theorem yields a physical PMP
with strictly negative cost multiplier and terminal covector zero. -/
theorem unboundedMinimum_has_normal_physicalPMP :
    ∃ (c : ℝ) (costate : ℝ → Dual), c < 0 ∧ costate 1 = 0 ∧
      IsFiniteRelaxedBolzaMaximumPrinciple reference (fun _ ↦ univ) (fun _ ↦ 0)
        (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 0 (fst ℝ ℝ ℝ) c costate := by
  have hf : Measurable problem.dynamics := measurable_const
  have hc : Measurable problem.runningCost :=
    (continuous_snd.fst.add (penalty_continuous.comp continuous_snd.snd)).measurable
  let r (n : ℕ) := (n : ℝ) + 1
  let K := Metric.ball (0 : ℝ) 1
  have hM : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hD (t x u : ℝ) : HasFDerivAt (fun y ↦ problem.bolzaStateField (t,y,u)) derivative x := by
    simp_rw [field_eq]
    exact derivative.hasFDerivAt.add_const _
  obtain ⟨q, _, _, _, _, hPMP⟩ :=
    exists_integratedBolzaPMP_of_bolzaMinimum_localAtomicBounds reference
      (Ω := fun _ ↦ univ) (fun _ _ _ ↦ Iff.rfl) (fun z _ _ ↦ reference_global_minimum z)
      (K := K) Metric.isOpen_ball Metric.isBounded_ball 1 zero_lt_one
      (fun _ _ _ hx ↦ ⟨mem_univ _, hx⟩) hf hc
      (fun _ ↦ derivative) measurable_const
      (Eventually.of_forall fun t u _ ↦ ⟨continuousOn_const, fun x _ ↦ hD t x u⟩)
      (r := r) (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      (fallback := fun _ _ ↦ 0) (fun _ ↦ measurable_const)
      (fun n ↦ Eventually.of_forall fun _ ↦ ⟨mem_univ _, by simp [r]; positivity⟩)
      (fun _ ↦ ⟨fun _ ↦ 2 + ‖derivative‖, integrableOn_const isCompact_Icc.measure_ne_top,
        Eventually.of_forall fun _ ↦ by positivity,
        Eventually.of_forall fun t x hx u _ _ ↦
          ⟨(field_bound t x u hx).trans (le_add_of_nonneg_right (norm_nonneg _)),
            le_add_of_nonneg_left (by norm_num)⟩⟩)
      hM (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall fun _ u _ ↦ by
        change ‖WithLp.toLp 2 ((0 : ℝ), 0 + penalty u)‖ ≤ 1
        simpa [WithLp.norm_toLp_snd, Real.norm_of_nonneg (penalty_nonneg u)] using penalty_le_one u)
      (Λ := fun _ ↦ ‖derivative‖₊) (integrableOn_const isCompact_Icc.measure_ne_top)
      (Eventually.of_forall fun t i ↦
        LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
          let k := WithLp.toLp 2 ((0 : ℝ), penalty ((reference.control t).2 i))
          rw [field_eq, field_eq, dist_eq_norm, dist_eq_norm]
          change ‖derivative x + k - (derivative y + k)‖ ≤ ‖derivative‖₊ * ‖x - y‖
          rw [show derivative x + k - (derivative y + k) = derivative x - derivative y by abel,
            ← map_sub]
          exact derivative.le_opNorm _)
      (fun z ↦ z.1) 0 (fst ℝ ℝ ℝ) (fun _ _ h ↦ h)
      (fun y ↦ ⟨(y, 0), rfl⟩) contDiffAt_const contDiff_fst.contDiffAt
      (hasFDerivAt_const _ _) hasFDerivAt_fst
  have hDnom (t : ℝ) : ∑ i, (reference.control t).1 i • derivative = derivative := by
    change (∑ i, law.1 i • derivative) = derivative
    rw [← Finset.sum_smul, weight_sum, one_smul]
  let p (t : ℝ) := q (projIcc _ _ reference.time_lt.le t)
  let c := -(p reference.startTime).snd
  let costate (t : ℝ) := bolzaMaximizingStateCovector (p t)
  have hA : (WithLp.fstL (p := 2) ℝ ℝ ℝ).comp derivative = 0 := rfl
  have hL : (WithLp.sndL (p := 2) ℝ ℝ ℝ).comp derivative =
      ContinuousLinearMap.id ℝ ℝ := rfl
  have hPMP' : IsFiniteRelaxedBolzaMaximumPrinciple reference (fun _ ↦ univ) (fun _ ↦ 0)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 0 (fst ℝ ℝ ℝ) c costate := by
    simpa only [hDnom, hA, hL, c, costate, p] using hPMP
  have hterminal : costate 1 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have he := hPMP'.transversality ((0 : ℝ), v) rfl
    change costate 0 0 - costate 1 v = -c * (0 : ℝ →L[ℝ] ℝ) v at he
    have he' : -(costate 1 v) = 0 := by simpa only [map_zero, zero_sub, zero_apply, mul_zero] using he
    exact neg_eq_zero.mp he'
  have hcnz : c ≠ 0 := (hPMP'.nontrivial 1 (right_mem_Icc.mpr zero_le_one)).resolve_right
    (not_not_intro hterminal)
  exact ⟨c, costate, lt_of_le_of_ne hPMP'.cost_nonpos hcnz, hterminal, hPMP'⟩

#print axioms unboundedMinimum_has_normal_physicalPMP

end BookFrozenBolzaRegression

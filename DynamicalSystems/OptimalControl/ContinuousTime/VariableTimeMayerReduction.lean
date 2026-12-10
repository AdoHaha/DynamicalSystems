/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedBolzaMayerLift

/-! Exact Mayer reduction across varying endpoint times and active state domains. -/

open Set Filter MeasureTheory
open scoped Interval

namespace OptimalControl

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace U]

namespace FiniteRelaxedBolzaData

omit [CompleteSpace E] [MeasurableSpace U] in
/-- The accumulated-cost state starts at zero. All original comparisons keep
their endpoint times and use the original state and control restrictions. -/
noncomputable def asMayer (P : FiniteRelaxedBolzaData E U) :
    FiniteRelaxedBolzaData (BolzaMayerState E) U where
  a := P.a
  b := P.b
  time_order := P.time_order
  stateDomain := {z | (z.1, z.2.fst) ∈ P.stateDomain}
  controlGraph := {z | (z.1, z.2.1.fst, z.2.2) ∈ P.controlGraph}
  dynamics z := P.mayerField z.1 z.2.1 z.2.2
  runningCost := 0
  boundary := {z | (z.1, z.2.1.fst, z.2.2.1, z.2.2.2.fst) ∈ P.boundary ∧ z.2.1.snd = 0}
  terminalCost z := P.mayerObjective z.1 z.2.2.1 (z.2.1, z.2.2.2)

end FiniteRelaxedBolzaData

namespace FiniteRelaxedAdmissiblePair

variable {N : ℕ} {P : FiniteRelaxedBolzaData E U}

omit [CompleteSpace E] in
private theorem asMayer_objective
    (q : FiniteRelaxedAdmissiblePair N P.asMayer) :
    q.objective = P.mayerObjective q.startTime q.endTime
      (q.path q.startTime, q.path q.endTime) := by
  simp [objective, endpointData, FiniteRelaxedBolzaData.asMayer, cost,
    finiteRelaxedRunningCost]

/-- Every finite relaxed Bolza trajectory lifts to an actual admissible Mayer
trajectory, with the original control law and the same endpoint times. -/
noncomputable def asMayerLift (p : FiniteRelaxedAdmissiblePair N P) :
    FiniteRelaxedAdmissiblePair N P.asMayer := by
  let a : ℝ := p.startTime
  let b : ℝ := p.endTime
  let z := fun t ↦ p.mayerReference (projIcc a b p.time_lt.le t)
  have hz (t : ℝ) (ht : t ∈ Icc a b) : (z t).fst = p.path t := by
    change p.path (projIcc a b p.time_lt.le t) = p.path t
    rw [projIcc_of_mem p.time_lt.le ht]
  have hz₀ : (z a).snd = 0 := by
    change (p.mayerReference (projIcc a b p.time_lt.le a)).snd = 0
    rw [projIcc_of_mem p.time_lt.le (left_mem_Icc.mpr p.time_lt.le), p.mayerReference_snd]
    simp
  have hI := p.mayerReference_solution.1
  have hsol := p.mayerReference_solution.2
  refine {
    startTime := p.startTime
    endTime := p.endTime
    time_lt := p.time_lt
    path := z
    control := p.control
    measurable_control := p.measurable_control
    continuous_path := (p.mayerReference.continuous.comp continuous_projIcc).continuousOn
    state_mem := fun t ht ↦ by
      change (t, (z t).fst) ∈ P.stateDomain
      rw [hz t ht]
      exact p.state_mem _ ht
    graph_mem := by
      filter_upwards [p.graph_mem, ae_restrict_mem measurableSet_Icc] with t hp ht
      exact ⟨hp.1, hp.2.1, fun i ↦ by
        change (t, (z t).fst, (p.control t).2 i) ∈ P.controlGraph
        rw [hz t ht]
        exact hp.2.2 i⟩
    velocity_integrable := (intervalIntegrable_iff_integrableOn_Icc_of_le p.time_lt.le).1 hI
    cost_integrable := by simp [FiniteRelaxedBolzaData.asMayer, finiteRelaxedRunningCost]
    integral_law := ?_
    boundary_mem := ?_ }
  · intro s hs t ht hst
    change z t - z s = ∫ y in Ioc s t, P.mayerVelocity y (z y) (p.control y)
    rw [← intervalIntegral.integral_of_le hst]
    apply sub_eq_iff_eq_add'.mpr
    exact hsol.change_basePoint (left_mem_Icc.mpr p.time_lt.le) hs
      (fun l hl r hr ↦ hI.subinterval (uIcc_of_le p.time_lt.le ▸ hl)
        (uIcc_of_le p.time_lt.le ▸ hr)) t ht
  · change ((a, (z a).fst, b, (z b).fst) ∈ P.boundary ∧ (z a).snd = 0)
    rw [hz a (left_mem_Icc.mpr p.time_lt.le), hz b (right_mem_Icc.mpr p.time_lt.le)]
    exact ⟨p.boundary_mem, hz₀⟩

/-- The running cost becomes an endpoint increment with its exact original value. -/
theorem asMayerLift_objective (p : FiniteRelaxedAdmissiblePair N P) :
    p.asMayerLift.objective = p.objective := by
  rw [asMayer_objective]
  change P.mayerObjective p.startTime p.endTime
    (p.mayerReference (projIcc _ _ p.time_lt.le p.startTime),
     p.mayerReference (projIcc _ _ p.time_lt.le p.endTime)) = p.objective
  rw [projIcc_of_mem p.time_lt.le (left_mem_Icc.mpr p.time_lt.le),
    projIcc_of_mem p.time_lt.le (right_mem_Icc.mpr p.time_lt.le)]
  exact p.mayerReference_objective

/-- Every admissible lifted competitor projects to an admissible original
competitor at the same endpoint times and with the same objective. -/
theorem exists_asMayerProjection (q : FiniteRelaxedAdmissiblePair N P.asMayer) :
    ∃ r : FiniteRelaxedAdmissiblePair N P,
      (r.startTime : ℝ) = q.startTime ∧ (r.endTime : ℝ) = q.endTime ∧
      r.path = (fun t ↦ (q.path t).fst) ∧ r.control = q.control ∧ r.objective = q.objective := by
  have hi : IntervalIntegrable (fun t ↦ P.mayerVelocity t (q.path t) (q.control t))
      volume q.startTime q.endTime :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le q.time_lt.le).2 q.velocity_integrable
  have hsol : IsCaratheodorySolutionOn q.path (fun t x ↦ P.mayerVelocity t x (q.control t))
      q.startTime (q.path q.startTime) (Icc (q.startTime : ℝ) q.endTime) := by
    intro t ht
    have h := q.integral_law q.startTime (left_mem_Icc.mpr q.time_lt.le) t ht ht.1
    rw [intervalIntegral.integral_of_le ht.1]
    exact sub_eq_iff_eq_add'.mp h
  obtain ⟨r, ha, hb, hp, hu, hc⟩ := P.exists_competitor_of_mayerSolution
    q.startTime q.endTime q.time_lt q.continuous_path q.measurable_control q.state_mem
    q.graph_mem q.boundary_mem.1 hi hsol
  exact ⟨r, congrArg Subtype.val ha, congrArg Subtype.val hb, hp, hu,
    hc.trans (asMayer_objective q).symm⟩

/-- Lifted optimality covers all lifted comparisons, including those with
different physical endpoint times. -/
theorem asMayerLift_optimal (p : FiniteRelaxedAdmissiblePair N P)
    (hopt : ∀ r : FiniteRelaxedAdmissiblePair N P, p.objective ≤ r.objective)
    (q : FiniteRelaxedAdmissiblePair N P.asMayer) : p.asMayerLift.objective ≤ q.objective := by
  obtain ⟨r, _, _, _, _, hcost⟩ := q.exists_asMayerProjection
  rw [p.asMayerLift_objective, ← hcost]
  exact hopt r

end FiniteRelaxedAdmissiblePair

end OptimalControl

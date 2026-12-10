/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedAdmissible
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Localizing a finite relaxed Bolza problem in the state variable

A state neighborhood containing the reference can restrict the admissible
paths. Outside that neighborhood the fields are evaluated at a fixed state
in the neighborhood. This permits globally defined comparison fields
while preserving the actual reference and its optimality.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace OptimalControl

namespace FiniteRelaxedBolzaData

variable {E U : Type*}

/-- Replace a state outside the chosen neighborhood by a fixed interior state. -/
noncomputable def localizedState (K : Set E) (x₀ : E) (x : E) : E :=
  have := Classical.decPred (· ∈ K)
  K.piecewise id (fun _ ↦ x₀) x

theorem localizedState_eq_of_mem (K : Set E) (x₀ : E) {x : E} (hx : x ∈ K) :
    localizedState K x₀ x = x := by
  classical
  simpa only [localizedState, id_eq] using piecewise_eq_of_mem K id (fun _ ↦ x₀) hx

theorem localizedState_mem {K : Set E} {x₀ : E} (h₀ : x₀ ∈ K) (x : E) :
    localizedState K x₀ x ∈ K := by
  classical
  by_cases hx : x ∈ K
  · rwa [localizedState_eq_of_mem K x₀ hx]
  · simpa only [localizedState, piecewise_eq_of_notMem K _ _ hx] using h₀

theorem measurable_localizedState [MeasurableSpace E] {K : Set E} (hK : MeasurableSet K)
    (x₀ : E) : Measurable (localizedState K x₀) := by
  classical
  exact measurable_id.piecewise hK measurable_const

/-- Extend fields outside a state neighborhood by a constant state. The
new state restriction means that this extension never changes an
admissible velocity or running cost. -/
noncomputable def localizeState (P : FiniteRelaxedBolzaData E U) (K : Set E) (x₀ : E) :
    FiniteRelaxedBolzaData E U :=
  { P with
    stateDomain := {z | z ∈ P.stateDomain ∧ z.2 ∈ K}
    dynamics := fun z ↦ P.dynamics (z.1, localizedState K x₀ z.2.1, z.2.2)
    runningCost := fun z ↦ P.runningCost (z.1, localizedState K x₀ z.2.1, z.2.2) }

theorem localizeState_dynamics_of_mem (P : FiniteRelaxedBolzaData E U)
    (K : Set E) (x₀ : E) (t : ℝ) {x : E} (hx : x ∈ K) (u : U) :
    (P.localizeState K x₀).dynamics (t, x, u) = P.dynamics (t, x, u) := by
  classical
  simp only [localizeState, localizedState_eq_of_mem K x₀ hx]

theorem localizeState_runningCost_of_mem (P : FiniteRelaxedBolzaData E U)
    (K : Set E) (x₀ : E) (t : ℝ) {x : E} (hx : x ∈ K) (u : U) :
    (P.localizeState K x₀).runningCost (t, x, u) = P.runningCost (t, x, u) := by
  classical
  simp only [localizeState, localizedState_eq_of_mem K x₀ hx]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

theorem finiteRelaxedVelocity_localizeState_of_mem (P : FiniteRelaxedBolzaData E U)
    (K : Set E) (x₀ : E) (t : ℝ) {x : E} (hx : x ∈ K) (u : FiniteRelaxedControl N U) :
    finiteRelaxedVelocity N (P.localizeState K x₀).dynamics (t, x, u) =
      finiteRelaxedVelocity N P.dynamics (t, x, u) := by
  simp only [finiteRelaxedVelocity, P.localizeState_dynamics_of_mem K x₀ t hx]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem finiteRelaxedRunningCost_localizeState_of_mem (P : FiniteRelaxedBolzaData E U)
    (K : Set E) (x₀ : E) (t : ℝ) {x : E} (hx : x ∈ K) (u : FiniteRelaxedControl N U) :
    finiteRelaxedRunningCost N (P.localizeState K x₀).runningCost (t, x, u) =
      finiteRelaxedRunningCost N P.runningCost (t, x, u) := by
  simp only [finiteRelaxedRunningCost, P.localizeState_runningCost_of_mem K x₀ t hx]

end FiniteRelaxedBolzaData

namespace FiniteRelaxedAdmissiblePair

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U]
  {N : ℕ} {P : FiniteRelaxedBolzaData E U} {K : Set E} {x₀ : E}

/-- A reference lying in the chosen neighborhood is admissible for the
localized problem with the same control and trajectory. -/
noncomputable def localizeState (q : FiniteRelaxedAdmissiblePair N P)
    (hq : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime, q.path t ∈ K) :
    FiniteRelaxedAdmissiblePair N (P.localizeState K x₀) where
  startTime := q.startTime
  endTime := q.endTime
  time_lt := q.time_lt
  path := q.path
  control := q.control
  measurable_control := q.measurable_control
  continuous_path := q.continuous_path
  state_mem := fun t ht ↦ ⟨q.state_mem t ht, hq t ht⟩
  graph_mem := q.graph_mem
  velocity_integrable := q.velocity_integrable.congr_fun
    (fun t ht ↦ (P.finiteRelaxedVelocity_localizeState_of_mem K x₀ t
      (hq t ht) (q.control t)).symm) measurableSet_Icc
  cost_integrable := q.cost_integrable.congr_fun
    (fun t ht ↦ (P.finiteRelaxedRunningCost_localizeState_of_mem K x₀ t
      (hq t ht) (q.control t)).symm) measurableSet_Icc
  integral_law := by
    intro a ha b hb hab
    rw [q.integral_law a ha b hb hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      (P.finiteRelaxedVelocity_localizeState_of_mem K x₀ t
        (hq t ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩) (q.control t)).symm
  boundary_mem := q.boundary_mem

/-- An admissible localized path is admissible in the original problem.
The objective of this original competitor is exactly the localized cost. -/
noncomputable def of_localizeState
    (q : FiniteRelaxedAdmissiblePair N (P.localizeState K x₀)) :
    FiniteRelaxedAdmissiblePair N P where
  startTime := q.startTime
  endTime := q.endTime
  time_lt := q.time_lt
  path := q.path
  control := q.control
  measurable_control := q.measurable_control
  continuous_path := q.continuous_path
  state_mem := fun t ht ↦ (q.state_mem t ht).1
  graph_mem := q.graph_mem
  velocity_integrable := q.velocity_integrable.congr_fun
    (fun t ht ↦ P.finiteRelaxedVelocity_localizeState_of_mem K x₀ t
      (q.state_mem t ht).2 (q.control t)) measurableSet_Icc
  cost_integrable := q.cost_integrable.congr_fun
    (fun t ht ↦ P.finiteRelaxedRunningCost_localizeState_of_mem K x₀ t
      (q.state_mem t ht).2 (q.control t)) measurableSet_Icc
  integral_law := by
    intro a ha b hb hab
    rw [q.integral_law a ha b hb hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      P.finiteRelaxedVelocity_localizeState_of_mem K x₀ t
        (q.state_mem t ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩).2 (q.control t)
  boundary_mem := q.boundary_mem

@[simp] theorem localizeState_objective (q : FiniteRelaxedAdmissiblePair N P)
    (hq : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime, q.path t ∈ K) :
    (q.localizeState (x₀ := x₀) hq).objective = q.objective := by
  change P.terminalCost q.endpointData + _ = P.terminalCost q.endpointData + _
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦
    P.finiteRelaxedRunningCost_localizeState_of_mem K x₀ t (hq t ht) (q.control t)

@[simp] theorem of_localizeState_objective
    (q : FiniteRelaxedAdmissiblePair N (P.localizeState K x₀)) :
    q.of_localizeState.objective = q.objective := by
  change (P.localizeState K x₀).terminalCost q.endpointData + _ =
    (P.localizeState K x₀).terminalCost q.endpointData + _
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦
    (P.finiteRelaxedRunningCost_localizeState_of_mem K x₀ t
      (q.state_mem t ht).2 (q.control t)).symm

/-- Optimality over actual paths at the fixed reference times is retained
when the state domain is localized to the selected neighborhood. -/
theorem localizeState_optimal (q : FiniteRelaxedAdmissiblePair N P)
    (hq : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime, q.path t ∈ K)
    (hopt : ∀ w : FiniteRelaxedAdmissiblePair N P, w.startTime = q.startTime →
      w.endTime = q.endTime → q.objective ≤ w.objective)
    (w : FiniteRelaxedAdmissiblePair N (P.localizeState K x₀))
    (ha : w.startTime = q.startTime) (hb : w.endTime = q.endTime) :
    (q.localizeState (x₀ := x₀) hq).objective ≤ w.objective := by
  simpa only [localizeState_objective, of_localizeState_objective] using
    hopt w.of_localizeState ha hb


/-- A continuous trajectory in an open time-state domain and an open
state neighborhood has a uniform spatial tube inside both. -/
theorem exists_uniform_stateTube (q : FiniteRelaxedAdmissiblePair N P)
    (hP : IsOpen P.stateDomain) (hK : IsOpen K)
    (hq : ∀ t ∈ Icc (q.startTime : ℝ) q.endTime, q.path t ∈ K) :
    ∃ r > (0 : ℝ), ∀ t ∈ Icc (q.startTime : ℝ) q.endTime,
      ∀ x ∈ Metric.ball (q.path t) r, (t, x) ∈ P.stateDomain ∧ x ∈ K := by
  let I := Icc (q.startTime : ℝ) q.endTime
  let ψ := fun t : ℝ ↦ (t, q.path t)
  let V := P.stateDomain ∩ Prod.snd ⁻¹' K
  have hc : IsCompact (ψ '' I) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk q.continuous_path)
  have ho : IsOpen V := hP.inter (hK.preimage continuous_snd)
  have hv : ψ '' I ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨q.state_mem t ht, hq t ht⟩
  obtain ⟨r, hr, hR⟩ := hc.exists_cthickening_subset_open ho hv
  refine ⟨r, hr, fun t ht x hx ↦ hR ?_⟩
  apply Metric.closedBall_subset_cthickening (mem_image_of_mem ψ ht) r
  change dist (t, x) (t, q.path t) ≤ r
  simp only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist x (q.path t))]
  exact (Metric.mem_ball.mp hx).le

end FiniteRelaxedAdmissiblePair

end OptimalControl

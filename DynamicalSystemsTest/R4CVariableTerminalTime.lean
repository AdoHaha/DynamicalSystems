/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CesariRelaxedMinimizer
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MeasureTheory OptimalControl
open DynamicalSystems.ClassicalEquiAC DynamicalSystems.MeasurableLift
open scoped ENNReal Topology

namespace CesariVariableTerminalTime

private def rangeSet : Set (ℝ × ℝ) := Icc 0 2 ×ˢ {0}

private def fixture : FiniteRelaxedBolzaData ℝ ℝ where
  a := 0
  b := 2
  time_order := by norm_num
  stateDomain := rangeSet
  controlGraph := {z | z.2.2 = 0}
  dynamics := fun _ ↦ 0
  runningCost := fun _ ↦ -1
  boundary := {z | z.1 = 0 ∧ z.2.2.1 ∈ Icc 1 2}
  terminalCost := fun z ↦ 2 * z.2.2.1

private noncomputable def controls : FiniteRelaxedControl 3 ℝ :=
  (fun _ ↦ 1 / 3, fun _ ↦ 0)

private noncomputable def competitor (d : ℝ) (hd : d ∈ Icc (1 : ℝ) 2) :
    FiniteRelaxedAdmissiblePair 3 fixture where
  startTime := ⟨0, by norm_num [fixture]⟩
  endTime := ⟨d, le_trans (by norm_num [fixture]) hd.1, hd.2⟩
  time_lt := lt_of_lt_of_le zero_lt_one hd.1
  path := fun _ ↦ 0
  control := fun _ ↦ controls
  measurable_control := measurable_const
  continuous_path := continuousOn_const
  state_mem := fun t ht ↦ by
    exact ⟨⟨ht.1, ht.2.trans hd.2⟩, by simp⟩
  graph_mem := Eventually.of_forall fun _ ↦ by
    norm_num [finiteRelaxedControlGraph, fixture, controls]
  velocity_integrable := by simp [finiteRelaxedVelocity, fixture]
  cost_integrable := by
    simp [finiteRelaxedRunningCost, fixture, controls, IntegrableOn]
  integral_law := by simp [finiteRelaxedVelocity, fixture]
  boundary_mem := ⟨rfl, hd⟩

private theorem objective_eq_endTime (q : FiniteRelaxedAdmissiblePair 3 fixture) :
    q.objective = (q.endTime : ℝ) := by
  have hstart : (q.startTime : ℝ) = 0 := q.boundary_mem.1
  have hcost : q.cost =ᵐ[volume.restrict (Icc (q.startTime : ℝ) (q.endTime : ℝ))]
      fun _ ↦ (-1 : ℝ) := by
    filter_upwards [q.graph_mem] with t ht
    have hsum : ∑ i, (q.control t).1 i = 1 := ht.2.1
    change (∑ i, (q.control t).1 i * (-1)) = -1
    rw [← Finset.sum_mul, hsum, one_mul]
  have hnonneg : 0 ≤ (q.endTime : ℝ) := hstart ▸ q.time_lt.le
  unfold FiniteRelaxedAdmissiblePair.objective
  change (2 * (q.endTime : ℝ)) + (∫ t in Icc (q.startTime : ℝ) (q.endTime : ℝ), q.cost t)
    = (q.endTime : ℝ)
  rw [integral_congr_ae hcost]
  simp [measureReal_def, Real.volume_Icc, hstart, hnonneg]
  ring

private noncomputable def times (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

private theorem time_mem (n : ℕ) : times n ∈ Icc (1 : ℝ) 2 := by
  change _ ≤ 1 + 1 / ((n : ℝ) + 1) ∧ 1 + 1 / ((n : ℝ) + 1) ≤ _
  refine ⟨by linarith [show 0 ≤ 1 / ((n : ℝ) + 1) by positivity], ?_⟩
  have hb : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  linarith

private noncomputable def source (n : ℕ) := competitor (times n) (time_mem n)

private theorem source_minimizing : IsRelaxedMinimizingSequence 3 fixture source := by
  intro q ε hε
  have ht : Tendsto times atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
    simpa [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hq : (1 : ℝ) ≤ q.objective := objective_eq_endTime q ▸ q.boundary_mem.2.1
  filter_upwards [ht.eventually_lt_const (show (1 : ℝ) < q.objective + ε by linarith)]
    with n hn
  rw [objective_eq_endTime]
  exact hn.le

private def epigraph : Set (ℝ × ℝ) := {0} ×ˢ Ici (-1)

private theorem ordinary_epigraph (t x : ℝ) :
    constrainedVelocityCostSet fixture.controlGraph fixture.dynamics fixture.runningCost t x =
      epigraph := by
  ext q
  simp [constrainedVelocityCostSet, fixture, epigraph, eq_comm]

private theorem epigraph_closed : IsClosed epigraph :=
  isClosed_singleton.prod isClosed_Ici

private theorem epigraph_convex : Convex ℝ epigraph :=
  (convex_singleton 0).prod (convex_Ici (-1))

/-- The public moving-endpoint Cesari theorem produces a minimizer of the actual
admissible-pair problem. The competitors use terminal times in [1, 2], with
running cost -1 and terminal cost twice the final time. The nonconstant
minimizing sequence has terminal times 1 + 1 / (n + 1). -/
theorem exists_minimum_at_terminal_time_one :
    ∃ q : FiniteRelaxedAdmissiblePair 3 fixture,
      (q.endTime : ℝ) = 1 ∧ q.objective = 1 ∧
        ∀ z : FiniteRelaxedAdmissiblePair 3 fixture, q.objective ≤ z.objective := by
  have hN : Module.finrank ℝ ℝ + 2 ≤ 3 := by simp
  have hC : IsClosed fixture.controlGraph := isClosed_eq
    continuous_snd.snd continuous_const
  have hf : ContinuousOn fixture.dynamics fixture.controlGraph :=
    continuousOn_const
  have hc : LowerSemicontinuousOn fixture.runningCost fixture.controlGraph :=
    continuous_const.continuousOn.lowerSemicontinuousOn
  have hβ : IntegrableOn (fun _ ↦ (-1 : ℝ)) (Icc fixture.a fixture.b) := by
    exact integrableOn_const (by simp)
  have hb : IsClosed fixture.boundary :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_Icc.preimage continuous_snd.snd.fst)
  have hbt : ∀ z ∈ fixture.boundary, z.1 < z.2.2.1 := by
    intro z hz
    exact hz.1 ▸ lt_of_lt_of_le zero_lt_one hz.2.1
  have hg : LowerSemicontinuousOn fixture.terminalCost fixture.boundary :=
    (continuous_const.mul continuous_snd.snd.fst).continuousOn.lowerSemicontinuousOn
  have hR : IsCompact rangeSet := isCompact_Icc.prod isCompact_singleton
  have hstate (n : ℕ) (t : ℝ) (ht : t ∈ Icc ((source n).startTime : ℝ) ((source n).endTime : ℝ)) :
      (t, (source n).path t) ∈ rangeSet := (source n).state_mem t ht
  have hAC : EquiAbsolutelyContinuousOn (fun n ↦ (source n).path)
      (fun n ↦ ((source n).startTime : ℝ)) (fun n ↦ ((source n).endTime : ℝ)) := by
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro n κ _ s t _ _ _
    simpa [source, competitor] using hε
  have hcesari : ∀ z ∈ rangeSet, HasWeakCesariProperty
      (fun t x ↦ convexHull ℝ
        (constrainedVelocityCostSet fixture.controlGraph fixture.dynamics fixture.runningCost t x))
      z.1 z.2 := by
    intro z _
    simp only [ordinary_epigraph, epigraph_convex.convexHull_eq]
    exact hasWeakCesariProperty_const_of_isClosed_of_convex epigraph epigraph_closed
      epigraph_convex z.1 z.2
  obtain ⟨q, _, hopt⟩ := exists_relaxedMinimizer_of_weakCesariProperty_of_convexHull 3 hN
    fixture hC hf hc (fun _ ↦ -1) hβ (fun _ _ ↦ le_rfl) hb hbt hg source
    source_minimizing rangeSet hR Subset.rfl hstate hAC hcesari
  have hupper := hopt (competitor 1 ⟨le_rfl, by norm_num⟩)
  rw [objective_eq_endTime, objective_eq_endTime] at hupper
  have htime : (q.endTime : ℝ) = 1 := le_antisymm hupper q.boundary_mem.2.1
  exact ⟨q, htime, (objective_eq_endTime q).trans htime, hopt⟩

#print axioms exists_minimum_at_terminal_time_one

end CesariVariableTerminalTime

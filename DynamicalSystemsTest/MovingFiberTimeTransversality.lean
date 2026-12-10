/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedAdmissible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! A closed moving control graph can produce a corner in the terminal-time value. -/

open Set Filter MeasureTheory OptimalControl

namespace MovingFiberTimeTransversality

private def problem : FiniteRelaxedBolzaData ℝ ℝ where
  a := 0
  b := 2
  time_order := by norm_num
  stateDomain := univ
  controlGraph := {z | (z.1 ≤ 1 ∧ z.2.2 = 0) ∨ (1 ≤ z.1 ∧ z.2.2 = 1)}
  dynamics := fun _ ↦ 0
  runningCost := fun z ↦ 2 * z.2.2 - 1
  boundary := {z | z.1 = 0 ∧ z.2.1 = 0 ∧ z.2.2.1 ∈ Icc (1 / 2) (3 / 2)}
  terminalCost := 0

private theorem closed_graph : IsClosed problem.controlGraph := by
  change IsClosed ({z : ℝ × ℝ × ℝ | z.1 ≤ 1 ∧ z.2.2 = 0} ∪
    {z : ℝ × ℝ × ℝ | 1 ≤ z.1 ∧ z.2.2 = 1})
  exact ((isClosed_le continuous_fst continuous_const).inter
    (isClosed_eq continuous_snd.snd continuous_const)).union
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq continuous_snd.snd continuous_const))

private noncomputable def stepCost (t : ℝ) : ℝ := if t ≤ 1 then -1 else 1

private theorem cost_ae (q : FiniteRelaxedAdmissiblePair 1 problem) :
    q.cost =ᵐ[volume.restrict (Icc (q.startTime : ℝ) q.endTime)] stepCost := by
  have hne : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [q.graph_mem, ae_restrict_of_ae hne] with t ht ht'
  have hsum : (q.control t).1 0 = 1 := by simpa using ht.2.1
  have hu := ht.2.2 0
  change (t ≤ 1 ∧ (q.control t).2 0 = 0) ∨ (1 ≤ t ∧ (q.control t).2 0 = 1) at hu
  simp only [FiniteRelaxedAdmissiblePair.cost, finiteRelaxedRunningCost, Fin.sum_univ_one,
    hsum, one_mul, problem]
  obtain ⟨hl, hul⟩ | ⟨hr, hur⟩ := hu
  · simp [stepCost, hl, hul]
  · have hnot : ¬ t ≤ 1 := not_le.mpr (lt_of_le_of_ne hr (Ne.symm ht'))
    norm_num [stepCost, hnot, hur]

private theorem step_integral {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in Icc (0 : ℝ) b, stepCost t) = |b - 1| - 1 := by
  have hm : Measurable stepCost :=
    measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const
  have hi {l r : ℝ} (hlr : l ≤ r) : IntervalIntegrable stepCost volume l r := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).2
    refine (integrableOn_const (μ := volume) (C := (1 : ℝ))
      isCompact_Icc.measure_ne_top).mono' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun t ↦ by by_cases ht : t ≤ 1 <;> simp [stepCost, ht]
  by_cases h : b ≤ 1
  · have he : EqOn stepCost (fun _ ↦ (-1 : ℝ)) (Icc 0 b) :=
      fun t ht ↦ ite_eq_left (ht.2.trans h)
    rw [setIntegral_congr_fun measurableSet_Icc he, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const,
      abs_of_nonpos (sub_nonpos.mpr h)]
    simp
  · have h₁ : 1 ≤ b := (lt_of_not_ge h).le
    have hLeft : (∫ t in (0 : ℝ)..1, stepCost t) = -1 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have he : EqOn stepCost (fun _ ↦ (-1 : ℝ)) (Ioc 0 1) := fun t ht ↦ ite_eq_left ht.2
      rw [setIntegral_congr_fun measurableSet_Ioc he, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const]
      norm_num
    have hRight : (∫ t in (1 : ℝ)..b, stepCost t) = b - 1 := by
      rw [intervalIntegral.integral_of_le h₁]
      have he : EqOn stepCost (fun _ ↦ (1 : ℝ)) (Ioc 1 b) :=
        fun t ht ↦ ite_eq_right (not_le.mpr ht.1)
      rw [setIntegral_congr_fun measurableSet_Ioc he, ← intervalIntegral.integral_of_le h₁,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
      ← intervalIntegral.integral_add_adjacent_intervals (hi zero_le_one) (hi h₁),
      hLeft, hRight, abs_of_nonneg (sub_nonneg.mpr h₁)]
    ring

private theorem objective_formula (q : FiniteRelaxedAdmissiblePair 1 problem) :
    q.objective = |(q.endTime : ℝ) - 1| - 1 := by
  have ha : (q.startTime : ℝ) = 0 := q.boundary_mem.1
  have hb : 0 ≤ (q.endTime : ℝ) := ha ▸ q.time_lt.le
  change 0 + (∫ t in Icc (q.startTime : ℝ) q.endTime, q.cost t) = _
  rw [zero_add, integral_congr_ae (cost_ae q), ha, step_integral hb]

private noncomputable def nominal : FiniteRelaxedAdmissiblePair 1 problem where
  startTime := ⟨0, by norm_num [problem]⟩
  endTime := ⟨1, by norm_num [problem]⟩
  time_lt := zero_lt_one
  path := fun _ ↦ 0
  control := fun _ ↦ (fun _ ↦ 1, fun _ ↦ 0)
  measurable_control := measurable_const
  continuous_path := continuousOn_const
  state_mem := fun _ _ ↦ mem_univ _
  graph_mem := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ⟨fun _ ↦ zero_le_one, by simp, fun _ ↦ Or.inl ⟨ht.2, rfl⟩⟩
  velocity_integrable := by simp [finiteRelaxedVelocity, problem]
  cost_integrable := by
    simp only [finiteRelaxedRunningCost, Fin.sum_univ_one, problem, mul_zero, zero_sub, one_mul]
    exact integrableOn_const isCompact_Icc.measure_ne_top
  integral_law := by simp [finiteRelaxedVelocity, problem]
  boundary_mem := by norm_num [problem]

/-- At the interior terminal-time minimum, the pointwise minimal Hamiltonian
on the closed physical fiber is strictly negative for every normal multiplier.
The physical Hamiltonian can jump even with smooth atomic fields. -/
theorem movingFiber_minimum_has_no_pointwise_terminal_stationarity :
    IsClosed problem.controlGraph ∧ (nominal.endTime : ℝ) ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧
      (∀ q : FiniteRelaxedAdmissiblePair 1 problem, nominal.objective ≤ q.objective) ∧
      (∀ c > (0 : ℝ),
        sInf ((fun u ↦ c * problem.runningCost (1, 0, u)) ''
          {u | (1, (0 : ℝ), u) ∈ problem.controlGraph}) = -c) := by
  refine ⟨closed_graph, by change (1 : ℝ) ∈ Ioo (1 / 2) (3 / 2); norm_num, ?_, ?_⟩
  · intro q
    rw [objective_formula, objective_formula]
    change |(1 : ℝ) - 1| - 1 ≤ |(q.endTime : ℝ) - 1| - 1
    simp only [sub_self, abs_zero, zero_sub]
    linarith [abs_nonneg ((q.endTime : ℝ) - 1)]
  · intro c hc
    have hs : {u | (1, (0 : ℝ), u) ∈ problem.controlGraph} = ({0, 1} : Set ℝ) := by
      ext u
      simp [problem]
    rw [hs, image_insert_eq, image_singleton]
    have h₀ : c * problem.runningCost (1, 0, 0) = -c := by simp [problem]
    have h₁ : c * problem.runningCost (1, 0, 1) = c := by norm_num [problem]
    rw [h₀, h₁, csInf_pair]
    exact min_eq_left (by linarith)

#print axioms movingFiber_minimum_has_no_pointwise_terminal_stationarity

end MovingFiberTimeTransversality

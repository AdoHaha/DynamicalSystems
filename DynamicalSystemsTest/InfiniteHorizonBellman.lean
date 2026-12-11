/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.InfiniteHorizonBellman

/-! # A unit-speed integrator that stops at time one -/

open OptimalControl InfiniteHorizon MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace SpliceRegression

private def integrator : InfiniteHorizon ℝ ℝ where
  dynamics _ _ u := u
  stage _ _ u := Real.toNNReal |u|
  controls := Icc 0 1

private theorem ramp : integrator.Admissible 0 0 id (fun _ ↦ 1) := by
  refine ⟨le_rfl, rfl, measurable_const.aemeasurable, ?_, measurable_const.aemeasurable, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩
  · intros
    exact intervalIntegrable_const
  · intros
    simp [integrator]

private theorem stop : integrator.Admissible 1 (id 1) (fun _ ↦ 1) (fun _ ↦ 0) := by
  refine ⟨zero_le_one, rfl, measurable_const.aemeasurable, ?_,
    measurable_const.aemeasurable, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩
  · intros
    exact intervalIntegrable_const
  · intros
    simp [integrator]

/-- A unit of tolerance suffices for every continuation of the ramp-and-stop pair,
including joins before, at and after the velocity discontinuity. -/
theorem corner_tail (t : ℝ) (ht : 0 ≤ t) :
    let x := splice 1 id (fun _ ↦ (1 : ℝ))
    let u := splice 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)
    integrator.Admissible 0 0 x u ∧ integrator.cost 0 x u = 1 ∧
      integrator.cost t x u ≤ integrator.value t (x t) + 1 := by
  intro x u
  have ha := ramp.concat zero_le_one stop
  have hc : integrator.cost 0 x u = 1 := by
    unfold x u
    rw [cost_splice zero_le_one]
    simp [integrator, prefixCost, cost, Real.volume_Icc]
  refine ⟨ha, hc, ha.tail_tolerance ht ?_ ?_⟩
  · rw [hc]
    simp
  · rw [hc]
    exact le_add_self

#print axioms corner_tail

end SpliceRegression

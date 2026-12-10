/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Control.Geometric.ChowOneSidedReachability
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! Positive steering and a linear barrier for one-sided control sets. -/

open Set Filter ChowOrbit
open scoped Topology

namespace DynamicalSystems.Geometric.OneSidedRegression

private abbrev State := ℝ × ℝ

private def fields : Fin 3 → State → State :=
  ![fun _ ↦ (1, 0), fun _ ↦ (0, 1), fun z ↦ (-1, z.1 - 1)]

private theorem fields_positively_span : PositivelySpansAt fields 0 := by
  intro p
  let k := max 0 (max (-p.1) (-p.2))
  have hk : 0 ≤ k := le_max_left _ _
  have hx : -p.1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hy : -p.2 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  let a : Fin 3 → ℝ := ![p.1 + k, p.2 + k, k]
  refine ⟨a, ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 ≤ p.1 + k
      linarith
    · change 0 ≤ p.2 + k
      linarith
    · exact hk
  · rw [generatorFrameMap_apply, Fin.sum_univ_three]
    apply Prod.ext
    · simp [fields, a, Prod.smul_mk, smul_eq_mul]
    · simp [fields, a, Prod.smul_mk, smul_eq_mul]

/-- Three nonsymmetric axes steer nearby pairs in time 1/10 even when one
of the vector fields varies with state. The trajectory uses only actual allowed controls. -/
theorem oneSided_trajectory :
    ∃ s ∈ 𝓝 (0 : State), ∀ x ∈ s, ∀ y ∈ s,
      ∃ (u : ℝ → Fin 3 → ℝ) (γ : ℝ → State) (joins : Finset ℝ),
        Measurable u ∧ (∀ t, u t ∈ forwardAxisControls 3) ∧
        ContinuousOn γ (Icc 0 (1 / 10)) ∧ γ 0 = x ∧ γ (1 / 10) = y ∧
        ∀ t ∈ Ioo 0 (1 / 10), t ∉ joins →
          (∀ᶠ r in 𝓝 t, u r = u t) ∧ HasDerivAt γ (controlledField fields (u t) (γ t)) t := by
  have hs : ∀ i, ContDiffAt ℝ 1 (fields i) 0 := by
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact contDiffAt_const
    · change ContDiffAt ℝ 1 (fun z : State ↦ ((-1 : ℝ), z.1 - 1)) 0
      fun_prop
  obtain ⟨s, hs₀, h⟩ := locally_controllable_in_time_of_positivelySpansAt fields 0 hs
    fields_positively_span (show (0 : ℝ) < 1 / 10 by norm_num) Subset.rfl
  exact ⟨s, hs₀, fun x hx y hy ↦ (h x hx y hy).exists_trajectory ⟨0, Or.inl rfl⟩⟩

private def rightward : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1

/-- Full Lie rank for the constant scalar field does not ensure a reachable neighborhood when
only its forward direction is allowed. -/
theorem lieRank_does_not_remove_oneSided_barrier :
    lieAlgebraRankCondition (range rightward) 0 ∧
    ∀ T : ℝ, {y | ControlledPath rightward (forwardAxisControls 1) T 0 y} ∉ 𝓝 0 := by
  constructor
  · rw [lieAlgebraRankCondition, eq_top_iff]
    intro x _
    have h : (1 : ℝ) ∈ accessibilityDistribution (range rightward) 0 :=
      mem_accessibilityDistribution_of_mem (mem_range_self (0 : Fin 1)) 0
    simpa using (accessibilityDistribution (range rightward) 0).smul_mem x h
  · intro T h
    have H : Ici (0 : ℝ) ∈ 𝓝 0 := mem_of_superset h fun z hpath ↦ by
      apply hpath.le_linearFunctional (ContinuousLinearMap.id ℝ ℝ)
      rintro u (rfl | ⟨i, rfl⟩) q
      · simp [controlledField_zero]
      · simp [controlledField_single, rightward]
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp H
    have ht : -ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hh : 0 ≤ -ε / 2 := hb ht
    linarith

end DynamicalSystems.Geometric.OneSidedRegression

#print axioms ChowOrbit.locally_controllable_in_time_of_positivelySpansAt
#print axioms ChowOrbit.locally_controllable_in_time_of_positivelySpanningControls
#print axioms DynamicalSystems.Geometric.OneSidedRegression.oneSided_trajectory
#print axioms DynamicalSystems.Geometric.OneSidedRegression.lieRank_does_not_remove_oneSided_barrier

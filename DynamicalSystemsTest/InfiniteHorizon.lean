/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.InfiniteHorizon
import DynamicalSystems.OptimalControl.ContinuousTime.InverseOptimality

/-!
# Horizon boundaries and the three cost cases

A finite time shift past the terminal time loses all state dependence.
The half-line model distinguishes a finite optimum, divergence and infeasibility.
-/

open MeasureTheory Set OptimalControl InfiniteHorizon
open scoped ENNReal NNReal

namespace HorizonRegression

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem costs_subset_of_negative_horizon
    (p : ContinuousOCP X U) (h : p.T < 0) (a b : X) :
    continuousCostSet p a ⊆ continuousCostSet p b := by
  rintro c ⟨x, u, ⟨_, _, _, hi⟩, rfl⟩
  let y := fun t : ℝ ↦ if t = 0 then b else x t
  have he : (fun t ↦ p.L t (x t) (u t)) =ᵐ[volume] fun t ↦ p.L t (y t) (u t) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
    simp [y, ht]
  refine ⟨y, u, ⟨by simp [y], ?_, ?_, ?_⟩, ?_⟩
  · simp [Set.Icc_eq_empty_of_lt h]
  · simp [Set.Icc_eq_empty_of_lt h]
  · exact hi.congr_ae (ae_restrict_of_ae he)
  · unfold continuousTotalCost
    have ht : y p.T = x p.T := by simp [y, h.ne]
    rw [ht]
    exact congrArg (· + p.K (x p.T)) (intervalIntegral.integral_congr_ae
      (he.mono fun _ eq _ ↦ eq))

/-- After the terminal time the nominal value is independent of the starting state. -/
theorem valueFunctionFrom_after_terminal (p : ContinuousOCP X U) (a b : X)
    {t : ℝ} (ht : p.T < t) : valueFunctionFrom p t a = valueFunctionFrom p t b := by
  have h : (continuousTailProblem p t).T < 0 := sub_neg.mpr ht
  exact congrArg sInf (Set.Subset.antisymm (costs_subset_of_negative_horizon _ h a b)
    (costs_subset_of_negative_horizon _ h b a))

#print axioms valueFunctionFrom_after_terminal

private def plant (C : Set Unit) (g : ℝ → ℝ≥0) : InfiniteHorizon ℝ Unit where
  dynamics _ _ _ := 0
  stage t _ _ := g t
  controls := C

private theorem fixed_admissible {g : ℝ → ℝ≥0} (hg : Measurable g) :
    (plant univ g).Admissible 0 2 (fun _ ↦ 2) (fun _ ↦ ()) := by
  refine ⟨le_rfl, rfl, measurable_const.aemeasurable, ?_, hg.aemeasurable, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ ↦ mem_univ _
  · intros
    exact intervalIntegrable_const
  · intros
    simp [plant]

private noncomputable def pulse : ℝ → ℝ≥0 := (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)

/-- The unit pulse costs one, attained by the stationary state. -/
theorem finite_optimum :
    (plant univ pulse).Optimal 0 2 (fun _ ↦ 2) (fun _ ↦ ()) ∧
    (plant univ pulse).value 0 2 = 1 := by
  have hc (x : ℝ → ℝ) (u : ℝ → Unit) : (plant univ pulse).cost 0 x u = 1 := by
    simp only [cost, plant, pulse, ENNReal.coe_indicator, ENNReal.coe_one]
    rw [setLIntegral_indicator measurableSet_Icc,
      inter_eq_left.mpr Icc_subset_Ici_self, setLIntegral_const, Real.volume_Icc]
    simp
  have ha := fixed_admissible (g := pulse) (measurable_const.indicator measurableSet_Icc)
  have he : (plant univ pulse).value 0 2 = 1 :=
    le_antisymm (ha.value_le.trans (hc _ _).le) (le_value fun x u _ ↦ (hc x u).ge)
  exact ⟨⟨ha, by rw [hc]; simp, (hc _ _).trans he.symm⟩, he⟩

/-- A constant positive stage cost is feasible and diverges. -/
theorem divergent :
    (plant univ (fun _ ↦ 1)).Feasible 0 2 ∧ (plant univ (fun _ ↦ 1)).value 0 2 = ∞ := by
  refine ⟨⟨_, _, fixed_admissible measurable_const⟩, top_unique (le_value ?_)⟩
  intro x u _
  simp [cost, plant, Real.volume_Ici]

/-- With no allowed controls, even a zero stage cost cannot give a finite value. -/
theorem infeasible :
    ¬ (plant ∅ (fun _ ↦ 0)).Feasible 0 2 ∧ (plant ∅ (fun _ ↦ 0)).value 0 2 = ∞ := by
  suffices h : ¬ (plant ∅ (fun _ ↦ 0)).Feasible 0 2 from ⟨h, value_of_infeasible h⟩
  rintro ⟨x, u, ha⟩
  have h := ha.allowed
  rw [ae_iff] at h
  simp [plant, Real.volume_Ici] at h

#print axioms finite_optimum
#print axioms divergent
#print axioms infeasible

end HorizonRegression

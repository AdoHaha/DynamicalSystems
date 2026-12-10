/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.IntegrablePathConstraintAdjoint

/-! A constraint atom at the initial time pairs with a free initial response. -/

open Set MeasureTheory OptimalControl
open scoped Interval

namespace DynamicalSystemsTest.InitialPathConstraintAdjoint

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Dual := ℝ →L[ℝ] ℝ
private theorem hT : (0 : ℝ) ≤ 1 := zero_le_one
private def κ (_ : Unit) : Time := ⟨0, le_rfl, hT⟩
private def normal (_ : Unit) : Dual := ContinuousLinearMap.id ℝ ℝ
private def response (_ : Unit) : C(Time, ℝ) := ContinuousMap.const _ 1

/-- The state and forcing fields vanish and the initial response is one. The unit
constraint atom contributes to the left limit at zero, while the value at zero is zero. -/
theorem initial_atom_pairs_with_left_limit :
    ∃ p : ℝ → Dual,
      IsPathMeasureAdjoint Unit 1 hT κ normal (Measure.dirac ()) (fun _ ↦ 0) 0 p ∧
      p 0 = 0 ∧ Function.leftLim p 0 1 = 1 := by
  obtain ⟨p, hp, hpair⟩ :=
    exists_pathConstraintAdjoint_initialPairing_of_intervalIntegrable hT κ continuous_const
      normal continuous_const (Measure.dirac ()) (fun _ ↦ (0 : Dual)) (by simp)
      0 (fun (_ : Unit) _ ↦ (0 : ℝ)) response (by intro i; simp)
      (by intro i t; simp [response])
  have hp0 : p 0 = 0 := by
    have h := hp.increment 0 1 le_rfl hT le_rfl
    have hset : {q : Unit | 0 < (κ q : ℝ) ∧ (κ q : ℝ) ≤ 1} = ∅ := by
      ext q
      simp [κ]
    rw [hp.terminal_eq, hset] at h
    simpa using h
  have hleft : Function.leftLim p 0 1 = 1 := by
    simpa [response, normal] using (hpair ()).symm
  exact ⟨p, hp, hp0, hleft⟩

#print axioms initial_atom_pairs_with_left_limit

end DynamicalSystemsTest.InitialPathConstraintAdjoint

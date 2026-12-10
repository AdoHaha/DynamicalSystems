/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CAREExistence

open Matrix

/-- An unstable scalar plant with unit input and unit penalties admits a
positive stabilizing CARE solution. The feedback subtracted from the plant
is constructed by the general existence theorem. -/
theorem unstable_scalar_has_stabilizing_care :
    let N := Matrix (Fin 1) (Fin 1) ℝ
    ¬ (1 : N).IsHurwitz ∧
      ∃ P : N, P.PosDef ∧ care 1 (1 : N) 1 1 P ∧ (1 - P).IsHurwitz := by
  let N := Matrix (Fin 1) (Fin 1) ℝ
  constructor
  · intro h
    have hz : ((Matrix.toLin' (1 : N)).charpoly.map (algebraMap ℝ ℂ)).eval 1 = 0 := by
      rw [Matrix.charpoly_toLin', Matrix.charpoly_one]
      simp
    have hc := h (1 : ℂ) hz
    norm_num at hc
  · have hAB : (Matrix.toLin' (1 : N)).IsStabilizable (Matrix.toLin' (1 : N)) := by
      refine ⟨Matrix.toLin' (-2 : N), ?_⟩
      have hclosed : (1 : N) + (-2 : N) = -1 := by norm_num
      rw [← Matrix.toLin'_mul, ← map_add, Matrix.one_mul, hclosed]
      apply LinearMap.isHurwitz_of_charpoly_eq_pow_X_add_one _ 1
      rw [Matrix.charpoly_toLin', Matrix.charpoly, Matrix.det_fin_one]
      have hentry : (-1 : N) 0 0 = -1 := by
        rw [Matrix.neg_apply]
        change -((1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = -1
        rw [Matrix.one_apply_eq]
      simp [Matrix.charmatrix, hentry, sub_neg_eq_add]
    obtain ⟨P, hP, hC, hF⟩ := ContinuousRiccati.exists_stabilizing_care_of_stabilizable
      PosDef.one PosDef.one hAB
    exact ⟨P, hP, hC, by simpa using hF⟩

#print axioms ContinuousRiccati.exists_stabilizing_care_of_stabilizable
#print axioms unstable_scalar_has_stabilizing_care

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CAREDetectability

open Matrix Polynomial

private abbrev N := Matrix (Fin 2) (Fin 2) ℝ

private def plant : N := diagonal ![1, -1]
private def stateCost : N := diagonal ![1, 0]

private theorem negative_identity_isHurwitz : (-1 : N).IsHurwitz := by
  apply LinearMap.isHurwitz_of_charpoly_eq_pow_X_add_one _ 2
  have he : (-1 : N) = diagonal (fun _ ↦ (-1 : ℝ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  rw [Matrix.charpoly_toLin', he, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  simp [sub_neg_eq_add, pow_two]

/-- The state cost detects the unstable mode at `+1`, and the undetected mode
at `-1` is already stable. The singular weighting admits a stabilizing CARE solution. -/
theorem unstable_diagonal_has_stabilizing_care_with_singular_cost :
    ¬ plant.IsHurwitz ∧ stateCost.PosSemidef ∧ ¬ stateCost.PosDef ∧
      ∃ P : N, P.PosSemidef ∧ ¬ P.PosDef ∧ care plant (1 : N) stateCost 1 P ∧
        (plant - P).IsHurwitz := by
  have hUnstable : ¬ plant.IsHurwitz := by
    intro h
    have hz : ((Matrix.toLin' plant).charpoly.map (algebraMap ℝ ℂ)).eval 1 = 0 := by
      rw [Matrix.charpoly_toLin', plant, Matrix.charpoly_diagonal, Fin.prod_univ_two]
      simp
    have hbad := h 1 hz
    norm_num at hbad
  have hQ : stateCost.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num
  have hQsingular : ¬ stateCost.PosDef := by
    intro h
    have hn := (Matrix.posDef_diagonal_iff.mp h) (1 : Fin 2)
    norm_num at hn
  have hAB : (Matrix.toLin' plant).IsStabilizable (Matrix.toLin' (1 : N)) := by
    refine ⟨Matrix.toLin' ((-1 : N) - plant), ?_⟩
    rw [← Matrix.toLin'_mul, ← map_add, Matrix.one_mul,
      show plant + ((-1 : N) - plant) = -1 by abel]
    exact negative_identity_isHurwitz
  have hdet : (Matrix.toLin' stateCost).IsDetectable (Matrix.toLin' plant) := by
    refine ⟨Matrix.toLin' ((2 : ℝ) • (1 : N)), ?_⟩
    rw [← Matrix.toLin'_mul, ← map_sub, smul_mul_assoc, Matrix.one_mul]
    have he : plant - (2 : ℝ) • stateCost = (-1 : N) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [plant, stateCost, Matrix.diagonal_apply,
        Matrix.one_apply]
    rw [he]
    exact negative_identity_isHurwitz
  obtain ⟨P, hP, hCare, hClosed⟩ :=
    ContinuousRiccati.exists_stabilizing_care_of_stabilizable_detectable hQ PosDef.one hAB hdet
  have hp11 : P 1 1 = 0 := by
    have hs : P 0 1 = P 1 0 := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrArg (fun M : N ↦ M 1 0) hP.isHermitian.eq
    have hc := congrArg (fun M : N ↦ M 1 1) hCare
    simp only [Matrix.transpose_one, inv_one, Matrix.mul_one] at hc
    simp [plant, stateCost, Matrix.mul_apply,
      Fin.sum_univ_two, hs] at hc
    have hnon : 0 ≤ P 1 1 := hP.diag_nonneg
    nlinarith [sq_nonneg (P 1 0), sq_nonneg (P 1 1)]
  have hPsingular : ¬ P.PosDef := fun hpos ↦ (ne_of_gt hpos.diag_pos) hp11
  exact ⟨hUnstable, hQ, hQsingular, P, hP, hPsingular, hCare, by simpa using hClosed⟩

#print axioms ContinuousRiccati.exists_stabilizing_care_of_stabilizable_detectable
#print axioms unstable_diagonal_has_stabilizing_care_with_singular_cost

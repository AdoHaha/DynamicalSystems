/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.NonlinearPathConstraintNormality
import Mathlib.Analysis.Calculus.FDeriv.Mul

open Set MeasureTheory ContinuousLinearMap

private abbrev Horizon := Icc (0 : ℝ) 1

private def start : Horizon := ⟨0, by simp⟩

private def endpoint (z : ℝ × ℝ) : ℝ := z.2 - z.1 * z.1

private def objective : (ℝ × ℝ) →L[ℝ] ℝ := snd ℝ ℝ ℝ - fst ℝ ℝ ℝ

private def pathDerivative : (ℝ × ℝ) →L[ℝ] C(Horizon, ℝ) :=
  (ContinuousLinearMap.const ℝ Horizon).comp (fst ℝ ℝ ℝ)

private def pathConstraint (z : ℝ × ℝ) : C(Horizon, ℝ) :=
  pathDerivative z - ⟨Subtype.val, continuous_subtype_val⟩

/-- At the true minimum on the curved equality (y=x^2), the constraint
(x-tle0) is active only at the initial time. The theorem forces its
multiplier to have positive mass and to be supported at that time. -/
theorem curved_endpoint_forces_nonzero_path_measure :
    ∃ (α : ℝ) (μ : Measure Horizon), 0 < α ∧ IsFiniteMeasure μ ∧
      μ {t | t ≠ start} = 0 ∧ μ.real univ = α := by
  let dH := snd ℝ ℝ ℝ
  have hH : HasStrictFDerivAt endpoint dH (0 : ℝ × ℝ) := by
    have h₁ := (fst ℝ ℝ ℝ).hasStrictFDerivAt (x := (0 : ℝ × ℝ))
    have h₂ := dH.hasStrictFDerivAt (x := (0 : ℝ × ℝ))
    change HasStrictFDerivAt (fun z : ℝ × ℝ ↦ z.2 - z.1 * z.1) dH 0
    simpa [dH, Pi.sub_def, Pi.mul_def] using h₂.sub (h₁.mul h₁)
  have hS : Function.Surjective dH := fun y ↦ ⟨(0, y), rfl⟩
  have hG : HasFDerivAt pathConstraint pathDerivative (0 : ℝ × ℝ) :=
    pathDerivative.hasFDerivAt.sub_const _
  have hg : pathConstraint 0 ≤ 0 := by
    intro t
    simpa [pathConstraint, pathDerivative] using neg_nonpos.mpr t.property.1
  have hmin : IsMinOn objective {z | endpoint z = endpoint 0 ∧ pathConstraint z ≤ 0} 0 := by
    rw [isMinOn_iff]
    intro z hz
    have h1 : z.1 ≤ 0 := by
      have h := hz.2 start
      simpa [pathConstraint, pathDerivative, start] using h
    have h2 : z.2 = z.1 ^ 2 := by
      have h := hz.1
      have h' : z.2 - z.1 * z.1 = 0 := by simpa [endpoint] using h
      rw [pow_two]
      exact sub_eq_zero.mp h'
    change objective 0 ≤ z.2 - z.1
    rw [map_zero, h2]
    nlinarith
  obtain ⟨α, l, μ, hα, hμ, _, hinactive, hstationary⟩ :=
    OptimalControl.exists_normal_pathConstraint_multipliers_of_activeInward hH hS
      objective.hasFDerivAt hG hg hmin.isLocalMinOn ⟨(-1, 0), rfl, fun t _ ↦ by
        simp [pathDerivative]⟩
  refine ⟨α, μ, hα, hμ, ?_, ?_⟩
  · have hs : {t : Horizon | t ≠ start} = {t : Horizon | pathConstraint 0 t ≠ 0} := by
      ext t
      change t ≠ start ↔ pathConstraint 0 t ≠ 0
      have heq : pathConstraint 0 t = -(t : ℝ) := by simp [pathConstraint, pathDerivative]
      rw [heq, neg_ne_zero]
      exact not_congr Subtype.ext_iff
    rwa [hs]
  · have h := hstationary (1, 0)
    simp [objective, dH, pathDerivative, integral_const, smul_eq_mul] at h
    linarith

#print axioms OptimalControl.exists_normal_pathConstraint_multipliers_of_activeInward
#print axioms curved_endpoint_forces_nonzero_path_measure

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryFiniteDwellFamiliesLocal

open Set MeasureTheory DynamicalSystems OptimalControl
open scoped Interval

namespace OrdinaryFiniteDwellFamiliesRegression

private instance : MeasurableSpace Bool := ⊤
private instance : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩

private abbrev P := Icc (-1 : ℝ) 1
private abbrev Time := Icc (0 : ℝ) 1

private def velocity : Bool → ℝ
  | false => -1
  | true => 1

private noncomputable def F (i : Bool) (p : ℝ × ℝ) : ℝ := p.2 + velocity i
private noncomputable def w (p : P) (_ : ℝ) (i : Bool) : ℝ :=
  if i then (1 + (p : ℝ)) / 2 else (1 - (p : ℝ)) / 2
private noncomputable def pathBasis : C(Time, ℝ) :=
  ⟨fun t ↦ Real.exp (t : ℝ) - 1, (Real.continuous_exp.comp continuous_subtype_val).sub continuous_const⟩
private noncomputable def γ (p : P) : C(Time, ℝ) := (p : ℝ) • pathBasis

/-- The state-dependent family `x' = x ± 1` approximates the entire relaxed
family `x(p,t) = p (exp(t) - 1)` continuously and uniformly in the bias `p`. -/
theorem exists_continuous_chattering_biasFamily {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : P → ℝ → Bool) (z : P → C(Time, ℝ)), Continuous z ∧ ∀ p,
      Measurable (u p) ∧
      IsCaratheodorySolutionOn (fun s ↦ z p (projIcc 0 1 zero_le_one s))
        (fun s x ↦ F (u p s) (s, x)) 0 0 (Icc 0 1) ∧ ‖z p - γ p‖ < ε := by
  have hw (p : P) (s : ℝ) : w p s ∈ finiteActionSimplex Bool := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hlow : (-1 : ℝ) ≤ p := p.2.1
      have hhigh : (p : ℝ) ≤ 1 := p.2.2
      cases i <;> simp only [w, Bool.false_eq_true, ite_false, ite_true] <;> linarith
    · simp [w]
      ring
  have hwi (a b : ℝ) (i : Bool) : Continuous (fun p ↦ ∫ s in a..b, w p s i) := by
    simp only [w, intervalIntegral.integral_const, smul_eq_mul]
    apply continuous_const.mul
    cases i <;> simp <;> fun_prop
  have hγc : Continuous γ := continuous_subtype_val.smul continuous_const
  have hγ (p : P) (t : Time) : γ p t = 0 + ∫ s in 0..(t : ℝ),
      ∑ i, w p s i • F i (s, γ p (projIcc 0 1 zero_le_one s)) := by
    have he : (∫ s in 0..(t : ℝ), ∑ i, w p s i • F i (s, γ p (projIcc 0 1 zero_le_one s))) =
        ∫ s in 0..(t : ℝ), (p : ℝ) * Real.exp s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.2.1] at hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans t.2.2⟩
      simp [F, γ, pathBasis, velocity, w, projIcc_of_mem zero_le_one hs']
      ring
    rw [he, intervalIntegral.integral_const_mul, integral_exp]
    simp [γ, pathBasis]
  exact exists_continuous_chattering_approximation_of_continuousDerivative zero_le_one F
    (fun _ ↦ continuous_snd.add continuous_const) (fun _ _ ↦ (1 : ℝ →L[ℝ] ℝ))
    (fun _ ↦ continuous_const) (fun i _ _ ↦ (1 : ℝ →L[ℝ] ℝ).hasFDerivAt.add_const (velocity i))
    0 w hw (fun p i ↦ stronglyMeasurable_const) hwi γ hγc hγ false hε

#print axioms exists_continuous_chattering_biasFamily
#print axioms exists_continuous_chattering_approximation_of_continuousDerivative
#print axioms exists_continuous_chattering_approximation
#print axioms exists_continuous_chattering_on_cells
#print axioms exists_continuous_dwellTrajectories

end OrdinaryFiniteDwellFamiliesRegression

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryFiniteActionChatteringLocal

open Set MeasureTheory DynamicalSystems OptimalControl
open scoped Interval

namespace OrdinaryFiniteActionChatteringRegression

private instance : MeasurableSpace Bool := ⊤
private instance : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩

private def velocity : Bool → ℝ
  | false => -1
  | true => 1

private noncomputable def F (i : Bool) (p : ℝ × ℝ) : ℝ := p.2 ^ 2 + velocity i
private noncomputable def DF (_ : Bool) (p : ℝ × ℝ) : ℝ →L[ℝ] ℝ :=
  (2 * p.2) • (1 : ℝ →L[ℝ] ℝ)

/-- The equilibrium of the half-and-half mixture for `x' = x² ± 1` is
uniformly approximated by actual ordinary trajectories on `[0,1]`. -/
theorem exists_nonlinear_chattering_trajectory {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → Bool) (z : C(Icc (0 : ℝ) 1, ℝ)), Measurable u ∧
      IsCaratheodorySolutionOn (fun s ↦ z (projIcc 0 1 zero_le_one s))
        (fun s x ↦ F (u s) (s, x)) 0 0 (Icc 0 1) ∧ ‖z‖ < ε := by
  let w (_ : ℝ) (_ : Bool) : ℝ := 1 / 2
  have hw (s : ℝ) : w s ∈ finiteActionSimplex Bool :=
    ⟨fun _ ↦ by norm_num [w], by norm_num [w, Fintype.sum_bool]⟩
  have hF (i : Bool) : Continuous (F i) := (continuous_snd.pow 2).add continuous_const
  have hDF (i : Bool) : Continuous (DF i) :=
    (continuous_const.mul continuous_snd).smul continuous_const
  have hd (i : Bool) (t x : ℝ) : HasFDerivAt (fun y ↦ F i (t, y)) (DF i (t, x)) x := by
    have he := ((hasDerivAt_id x).pow 2).add_const (velocity i)
    have eq (a : ℝ) : ContinuousLinearMap.toSpanSingleton ℝ a = a • (1 : ℝ →L[ℝ] ℝ) := by
      ext
      simp [smul_eq_mul, mul_comm]
    simpa [F, DF, eq] using he.hasFDerivAt
  have hγ (t : Icc (0 : ℝ) 1) : (0 : C(Icc (0 : ℝ) 1, ℝ)) t = 0 +
      ∫ s in 0..(t : ℝ), ∑ i, w s i • F i (s, (0 : C(Icc (0 : ℝ) 1, ℝ))
        (projIcc 0 1 zero_le_one s)) := by
    simp [F, w, velocity]
  obtain ⟨u, z, hu, hz, he⟩ := exists_switchedTrajectory_approximation_of_continuousDerivative
    zero_le_one F hF DF hDF hd 0 w hw (fun _ ↦ stronglyMeasurable_const)
    (0 : C(Icc (0 : ℝ) 1, ℝ)) hγ hε
  exact ⟨u, z, hu, hz, by simpa only [sub_zero] using he⟩

#print axioms exists_nonlinear_chattering_trajectory
#print axioms exists_switchedTrajectory_approximation_of_continuousDerivative
#print axioms exists_switchedTrajectory_approximation
#print axioms exists_ordinarySwitch_primitiveDefect_on_cells

end OrdinaryFiniteActionChatteringRegression

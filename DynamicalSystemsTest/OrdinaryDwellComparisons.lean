/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryDwellPathOptimality
import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryDwellRelaxation

open Set Filter MeasureTheory OptimalControl
open scoped Interval Topology

namespace OrdinaryDwellRegression

private instance : MeasurableSpace Bool := ⊤
private instance : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩

private def velocity : Bool → ℝ
  | false => -1
  | true => 1

/-- The zero relaxed trajectory for velocities `±1` is approximated by
ordinary controls that return exactly to zero and stay in any open tube. -/
theorem exists_ordinary_closed_dwell_in_tube {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → Bool) (x : C(Icc (0 : ℝ) 1, ℝ)), Measurable u ∧
      (∀ t : Icc (0 : ℝ) 1, x t = ∫ s in 0..(t : ℝ), velocity (u s)) ∧
      x ⟨1, zero_le_one, le_rfl⟩ = 0 ∧ ‖x‖ < ε := by
  let w (_ : ℝ) (_ : Bool) : ℝ := 1 / 2
  have hw (s : ℝ) : w s ∈ finiteActionSimplex Bool := by
    exact ⟨fun _ ↦ by norm_num [w], by norm_num [w, Fintype.sum_bool]⟩
  have hγ (t : Icc (0 : ℝ) 1) : (0 : C(Icc (0 : ℝ) 1, ℝ)) t =
      0 + ∫ s in 0..(t : ℝ), ∑ i, w s i • velocity i := by
    simp [w, velocity]
  obtain ⟨u, z, hu, hz, hzT, hbound⟩ :=
    exists_ordinary_dwell_trajectory velocity zero_le_one 0 w hw (fun _ ↦ stronglyMeasurable_const)
      (0 : C(Icc (0 : ℝ) 1, ℝ)) hγ hε
  exact ⟨u, z, hu, fun t ↦ by simpa only [zero_add] using hz t, hzT,
    by simpa only [sub_zero] using hbound⟩

#print axioms exists_ordinary_closed_dwell_in_tube
#print axioms exists_measurable_ordinary_dwell_approximation_on_cells
#print axioms exists_feasible_ordinary_dwell_trajectory
#print axioms terminalCostDerivative_nonneg_of_activeInward_dwell_curve

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Ω := PUnit.{1}
private def finish : Time := ⟨1, zero_le_one, le_rfl⟩

private noncomputable def pureLaw (i : Bool) : MeasurableControl 1 (Bool → ℝ) := by
  let w : Bool → ℝ := Pi.single i 1
  exact MeasurableControl.ofFunction (fun _ ↦ w) stronglyMeasurable_const ⟨‖w‖, fun _ ↦ le_rfl⟩

private noncomputable def purePath (i : Bool) : C(Time, ℝ) :=
  ⟨fun t ↦ (t : ℝ) * velocity i, continuous_subtype_val.mul continuous_const⟩

private theorem actual_purePath (i : Bool) :
    (constantActionDynamics 1 velocity).IsMeasurableTrajectory zero_le_one 0 (pureLaw i)
      (purePath i) := by
  intro t ht
  change (purePath i) (projIcc 0 1 zero_le_one t) = 0 +
    ∫ s in 0..t, ∑ j, pureLaw i (projIcc 0 1 zero_le_one s) j • velocity j
  cases i <;> simp [purePath, pureLaw, projIcc_of_mem zero_le_one ht, Pi.single_apply, velocity]

/-- The pure positive-velocity optimum with an active terminal readout has the
ordinary normal PMP. The pure negative-velocity path provides strict feasibility. -/
theorem optimum_has_ordinary_actionPMP :
    ∃ (α : ℝ) (μ : Measure Ω) (p : ℝ → ℝ →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), p t 1 ≤ p t (-1) := by
  let κ : C(Ω, Time) := ⟨fun _ ↦ finish, continuous_const⟩
  let g (z : Ω × ℝ) := z.2 - 1
  let Dg (_ : Ω × ℝ) : ℝ →L[ℝ] ℝ := 1
  let γ := purePath true
  let η := purePath false
  let H : ℝ →L[ℝ] PUnit.{1} := 0
  let J (x : ℝ) := -x
  let R : PUnit.{1} →L[ℝ] MeasurableControl 1 (Bool → ℝ) := 0
  have hcv (q : Ω) : ConvexOn ℝ univ (fun x ↦ g (q, x)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hsum ↦ ?_⟩
    change a * x + b * y - 1 ≤ a * (x - 1) + b * (y - 1)
    linarith
  have hg (q : Ω) : g (q, γ (κ q)) ≤ 0 := by
    norm_num [g, γ, κ, purePath, finish, velocity]
  have hηG (q : Ω) : g (q, η (κ q)) < 0 := by
    norm_num [g, η, κ, purePath, finish, velocity]
  have hopt : ∀ᶠ z : C(Time, ℝ) in 𝓝 γ, (∀ q, g (q, z (κ q)) ≤ 0) →
      H (z finish) = H (γ finish) →
      (∃ (v : ℝ → Bool), Measurable v ∧
        ∀ t : Time, z t = 0 + ∫ s in 0..(t : ℝ), velocity (v s)) → J (γ finish) ≤ J (z finish) := by
    refine Eventually.of_forall fun z hz _ _ ↦ ?_
    have he : z finish - 1 ≤ 0 := hz PUnit.unit
    change -(1 * 1) ≤ -z finish
    linarith
  have hRmem : ∀ᶠ y in 𝓝 (0 : PUnit.{1}), ∀ t,
      (pureLaw true + R y) t ∈ finiteActionSimplex Bool :=
    Eventually.of_forall fun y t ↦ by simpa [R, pureLaw] using finiteActionSimplex_single true
  have hR (y : PUnit.{1}) : ∃ v, (constantActionDynamics 1 velocity).IsMeasurableVariation
      zero_le_one (pureLaw true) γ (R y) v ∧ H (v finish) = y := by
    refine ⟨0, ?_, Subsingleton.elim _ _⟩
    intro t
    simp [R]
  obtain ⟨α, _, μ, p, hα, hμ, _, _, _, hmin⟩ :=
    exists_normal_ordinaryConstantActionPathConstraintPMP velocity zero_le_one 0
      (fun _ ↦ true) (pureLaw true) (fun _ ↦ by simp [pureLaw]) γ (actual_purePath true) κ g
      (continuous_snd.sub continuous_const) hcv Dg continuous_const
      (fun _ _ ↦ (1 : ℝ →L[ℝ] ℝ).hasFDerivAt.sub_const 1)
      J continuous_neg H (-1) (1 : ℝ →L[ℝ] ℝ).hasFDerivAt.neg hg hopt η (pureLaw false)
      (fun _ ↦ by simpa [pureLaw] using finiteActionSimplex_single false) (actual_purePath false) (by simp [H]) hηG
      R hRmem hR
  refine ⟨α, μ, p, hα, hμ, ?_⟩
  filter_upwards [hmin] with t ht
  exact ht false

#print axioms optimum_has_ordinary_actionPMP
#print axioms exists_normal_ordinaryConstantActionPathConstraintPMP

end OrdinaryDwellRegression

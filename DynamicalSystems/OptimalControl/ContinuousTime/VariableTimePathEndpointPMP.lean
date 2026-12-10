/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CompactRelaxedPathJointEndpointPMP
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeActiveStatePMP

/-! Joint endpoint equality and active path constraints for free-time Bolza minima. -/

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction Topology

namespace OptimalControl

variable {E U Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

local notation "Clock" => BolzaClockState (BolzaMayerState E)
local notation "N" => (Module.finrank ℝ (Clock × ℝ) + 1)

/-- An actual free-time Bolza minimum with a path inequality and a joint endpoint
 equality satisfies the clock measure-adjoint PMP. The endpoint chart and
 two-sided correction enforce feasibility of the compared physical endpoints.
 The covectors are the initial and terminal parts of the same endpoint
 Lagrangian, including the mass of the path multiplier at the endpoints. -/
theorem exists_variableTimeActiveStatePMP_of_bolzaMinimum_with_jointEndpointEquality
    (P : FiniteRelaxedBolzaData E U) (p : FiniteRelaxedAdmissiblePair N P)
    (hopt : ∀ w : FiniteRelaxedAdmissiblePair N P, p.objective ≤ w.objective)
    (hC : P.controlGraph = univ) (S₀ : Submodule ℝ Clock)
    (W : Set (ℝ × ℝ)) (hW : IsOpen W)
    (hWtimes : ((p.startTime : ℝ), (p.endTime : ℝ)) ∈ W)
    (ha : P.a < (p.startTime : ℝ)) (hb : (p.endTime : ℝ) < P.b)
    (g : Clock → ℝ) (hg : Continuous g) (Dg : Clock → Clock →L[ℝ] ℝ)
    (hDg : Continuous Dg) (hgd : ∀ z, HasFDerivAt g (Dg z) z)
    (hstate : ∀ z : Clock, (z.fst.fst, z.fst.snd.fst) ∈ P.stateDomain ↔ g z ≤ 0)
    (H : Clock × Clock → Y) (DH : Clock × Clock →L[ℝ] Y) (DJ : Clock × Clock →L[ℝ] ℝ)
    (DF : Clock → U → Clock →L[ℝ] Clock) (hDF : Continuous (Function.uncurry DF)) :
    let m := p.asMayerLift
    let Q := P.asMayer.clockAugment
    let q := m.clockLift
    let F (z : Clock) (u : U) := Q.dynamics (0, z, u)
    let T := q.duration
    let γ := q.occupationPath.toContinuousMap
    let start := timeZero T q.duration_pos.le
    let finish := timeEnd T q.duration_pos.le
    let J (z : Clock × Clock) := Q.terminalCost (0, z.1, 1, z.2)
    Continuous (Function.uncurry F) →
    HasFDerivAt J DJ (γ start, γ finish) →
    HasStrictFDerivAt H DH (γ start, γ finish) →
    (∀ x y : Clock, x - γ start ∈ S₀ → (x.fst.fst, y.fst.fst) ∈ W →
      H (x, y) = H (γ start, γ finish) →
      (x.fst.fst, x.fst.snd, y.fst.fst, y.fst.snd) ∈ P.asMayer.boundary) →
    ∀ R : Y →L[ℝ] C(ControlTime T, Clock), (∀ y, DH (R y start, R y finish) = y) →
    (∀ᶠ y in 𝓝 (0 : Y),
      ∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T q.duration_pos))
        (w : S₀) (v : C(ControlTime T, Clock)),
      IsRelaxedPathResponseWithInitial q.duration_pos F DF γ q.occupation σ w v ∧
      DH (v start, v finish) = y) →
    (∀ (σ : RelaxedControl (ControlTime T) U (horizonProbability T q.duration_pos))
        (w : S₀) (v : C(ControlTime T, Clock)),
      IsRelaxedPathResponseWithInitial q.duration_pos F DF γ q.occupation σ w v →
      DH (v start, v finish) = 0 →
      (∃ ε > 0, ∀ s, g (γ s) + Dg (γ s) (v s) ≤ -ε) →
      HasTwoSidedPathCorrection
        (relaxedComparisonPathsWithInitialSubspace q.duration_pos F (γ start) S₀) γ v R) →
    (∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T q.duration_pos))
      (w : S₀) (v : C(ControlTime T, Clock)),
      IsRelaxedPathResponseWithInitial q.duration_pos F DF γ q.occupation σ w v ∧
      DH (v start, v finish) = 0 ∧ ∀ s, g (γ s) = 0 → Dg (γ s) (v s) < 0) →
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure (ControlTime T)) (r : ℝ → Clock →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ s, g (γ s) ∂μ) = 0 ∧ μ {s | g (γ s) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint (ControlTime T) T q.duration_pos.le id (fun s ↦ Dg (γ s)) μ
        (fun s ↦ relaxedPathField q.duration_pos DF q.occupation s
          (γ (projIcc 0 T q.duration_pos.le s)))
        ((α • DJ + l.comp DH).comp (inr ℝ Clock Clock)) r ∧
      (∀ w ∈ S₀, Function.leftLim r 0 w + α * DJ (w, 0) + l (DH (w, 0)) = 0) ∧
      ∀ᵐ s : ControlTime T ∂(horizonProbability T q.duration_pos).toMeasure, ∀ u,
        (∫ v, r s (F (γ s) v) ∂q.occupation.kernel s) ≤ r s (F (γ s) u) := by
  intro m Q q F T γ start finish J hF hJ hH hChart R hR hRange hslice hinward
  have hQF : Q.dynamics = fun z ↦ F z.2.1 z.2.2 := rfl
  have hQC : Q.controlGraph = univ := by
    ext
    simp [Q, FiniteRelaxedBolzaData.clockAugment, FiniteRelaxedBolzaData.asMayer, hC]
  have hQL : Q.runningCost = 0 := by
    ext
    simp [Q, FiniteRelaxedBolzaData.clockAugment, FiniteRelaxedBolzaData.asMayer]
  have hf : Continuous Q.dynamics := hQF.symm ▸ hF.comp continuous_snd
  have hl : Continuous Q.runningCost := hQL.symm ▸ continuous_const
  have hnear := m.eventually_clockLift_timeWindow W hW hWtimes ha hb
  let κ : C(ControlTime T, ControlTime T) := ContinuousMap.id _
  let readout (z : ControlTime T × Clock) := g z.2
  let Dreadout (z : ControlTime T × Clock) := Dg z.2
  have hfeas (s : ControlTime T) : readout (s, γ (κ s)) ≤ 0 := by
    have ht : (q.startTime : ℝ) + (s : ℝ) ∈ Icc (q.startTime : ℝ) q.endTime :=
      ⟨le_add_of_nonneg_right s.2.1,
        (add_le_add_right s.2.2 _).trans_eq q.start_add_duration⟩
    exact (hstate _).mp (q.state_mem _ ht).2.1
  have hobj : q.objective = J (γ start, γ finish) := by
    have hγ₀ : γ start = q.path q.startTime := by simp [γ, start, timeZero]
    have hγ₁ : γ finish = q.path q.endTime := by simp [γ, finish, timeEnd, T]
    have hcost (s : ℝ) : q.cost s = 0 := by
      change (∑ i, (q.control s).1 i * Q.runningCost (s, q.path s, (q.control s).2 i)) = 0
      rw [hQL]
      simp
    simp only [FiniteRelaxedAdmissiblePair.objective, hcost, integral_zero, add_zero, hγ₀, hγ₁]
    rfl
  have hcomparison : ∀ᶠ z : C(ControlTime T, Clock) in 𝓝 γ, (∀ s, readout (s, z (κ s)) ≤ 0) →
      z ∈ relaxedComparisonPathsWithInitialSubspace q.duration_pos F (γ start) S₀ →
      H (z start, z finish) = H (γ start, γ finish) →
      J (γ start, γ finish) ≤ J (z start, z finish) := by
    filter_upwards [hnear] with z hz hFeas ⟨σ, hσ, hAffine⟩ hHlevel
    let zB := BoundedContinuousFunction.mkOfCompact z
    have hzAd : IsVariableTimeRelaxedAdmissible (fun t x u ↦ Q.dynamics (t, x, u))
        {e | (e.1.1, e.1.2, e.2.1, e.2.2) ∈ Q.boundary}
        q.startTime T q.duration_pos zB σ := by
      refine ⟨?_, ?_⟩
      · change IsRelaxedTrajectory q.duration_pos (fun _ ↦ F) (z start) zB σ
        exact hσ
      · exact hChart (z start) (z finish) hAffine hz.2 hHlevel
    have h := m.clockLift_optimal_amongOccupations (p.asMayerLift_optimal hopt) hQC hf hl
      zB σ (fun s ↦ ⟨(hz.1 s).1, (hstate _).mpr (hFeas s), (hz.1 s).2⟩) hzAd
    rw [hobj, variableTimeCost, hQL] at h
    change J (γ start, γ finish) ≤ J (z start, z finish) +
      T * ∫ _ : ControlTime T × U, (0 : ℝ) ∂σ.measure at h
    rwa [integral_zero, mul_zero, add_zero] at h
  exact exists_normal_compactRelaxedPathConstraintPMP_with_jointEndpointEquality
    q.duration_pos S₀ hF hDF γ q.occupation κ readout (hg.comp continuous_snd) Dreadout
    (hDg.comp continuous_snd) (fun _ z ↦ hgd z) J H DJ DH hJ hH hfeas hcomparison
    R hR hRange hslice hinward

end OptimalControl

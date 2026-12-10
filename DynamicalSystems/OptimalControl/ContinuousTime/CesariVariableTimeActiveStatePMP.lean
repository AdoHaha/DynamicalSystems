/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CesariRelaxedMinimizer
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeActiveStatePMP

/-! Weak Cesari existence and a joint free-time path adjoint for the same minimizer. -/

open Set Filter MeasureTheory ContinuousLinearMap
open DynamicalSystems.ClassicalEquiAC

namespace OptimalControl

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

local notation "S" => BolzaClockState (BolzaMayerState E)
local notation "N" => (Module.finrank ℝ (S × ℝ) + 1)

/-- The clock state-constraint conditions for a Bolza minimizer. The original
finite-atomic controls are used in its normalized occupation measure. -/
structure IsVariableTimeActiveStateBolzaPMP
    {P : FiniteRelaxedBolzaData E U} (p : FiniteRelaxedAdmissiblePair N P)
    (g : S → ℝ) (Dg : S → S →L[ℝ] ℝ)
    (DJ : S × S →L[ℝ] ℝ) (DF : S → U → S →L[ℝ] S) (α : ℝ)
    (μ : Measure (ControlTime p.asMayerLift.clockLift.duration)) (r : ℝ → S →L[ℝ] ℝ) :
    Prop where
  cost_pos : 0 < α
  finite_measure : IsFiniteMeasure μ
  complementarity : ∫ s, g (p.asMayerLift.clockLift.occupationPath s) ∂μ = 0
  support_active : μ {s | g (p.asMayerLift.clockLift.occupationPath s) ≠ 0} = 0
  adjoint :
    let q := p.asMayerLift.clockLift
    let T := q.duration
    let γ := q.occupationPath
    IsPathMeasureAdjoint (ControlTime T) T q.duration_pos.le id (fun s ↦ Dg (γ s)) μ
      (fun s ↦ relaxedPathField q.duration_pos DF q.occupation s
        (γ (projIcc 0 T q.duration_pos.le s))) (α • DJ.comp (inr ℝ S S)) r
  initial_clock : Function.leftLim r 0 (bolzaClockPhysicalLift (1, 0)) +
    α * DJ (bolzaClockPhysicalLift (1, 0), 0) = 0
  initial_duration : Function.leftLim r 0 (bolzaClockDurationLift 1) +
    α * DJ (bolzaClockDurationLift 1, 0) = 0
  minimum :
    let q := p.asMayerLift.clockLift
    let F (z : S) (u : U) := P.asMayer.clockAugment.dynamics (0, z, u)
    ∀ᵐ s ∂(horizonProbability q.duration q.duration_pos).toMeasure, ∀ u,
      (∫ v, r s (F (q.occupationPath s) v) ∂q.occupation.kernel s) ≤
        r s (F (q.occupationPath s) u)

/-- Weak Cesari compactness produces an actual relaxed Bolza minimum
with an active-state PMP allowing both physical endpoint times to vary.
The admissible initial physical state is held fixed in its endpoint chart. -/
theorem exists_relaxedMinimizer_variableTimeActiveStatePMP_of_weakCesariProperty
    (P : FiniteRelaxedBolzaData E U) (hC : P.controlGraph = univ)
    (hf : Continuous P.dynamics) (hl : Continuous P.runningCost)
    (β : ℝ → ℝ) (hβ : IntegrableOn β (Icc P.a P.b))
    (hlower : ∀ z ∈ P.controlGraph, β z.1 ≤ P.runningCost z)
    (hB : IsClosed P.boundary) (hBtime : ∀ z ∈ P.boundary, z.1 < z.2.2.1)
    (hTerminal : LowerSemicontinuousOn P.terminalCost P.boundary)
    (source : ℕ → FiniteRelaxedAdmissiblePair N P)
    (hmin : IsRelaxedMinimizingSequence N P source)
    (R : Set (ℝ × E)) (hR : IsCompact R) (hRD : R ⊆ P.stateDomain)
    (hstate : ∀ n t, t ∈ Icc ((source n).startTime : ℝ) (source n).endTime →
      (t, (source n).path t) ∈ R)
    (hAC : EquiAbsolutelyContinuousOn (fun n ↦ (source n).path)
      (fun n ↦ ((source n).startTime : ℝ)) (fun n ↦ ((source n).endTime : ℝ)))
    (hcesari : ∀ z ∈ R, HasWeakCesariProperty (P.relaxedEpigraph N) z.1 z.2)
    (W : Set (ℝ × ℝ)) (hW : IsOpen W)
    (g : S → ℝ) (hg : Continuous g) (Dg : S → S →L[ℝ] ℝ)
    (hDg : Continuous Dg) (hgd : ∀ z, HasFDerivAt g (Dg z) z)
    (hstateDomain : ∀ z : S, (z.fst.fst, z.fst.snd.fst) ∈ P.stateDomain ↔ g z ≤ 0)
    (DJ : S × S → (S × S) →L[ℝ] ℝ) (DF : S → U → S →L[ℝ] S)
    (hDF : Continuous (Function.uncurry DF)) :
    let Q := P.asMayer.clockAugment
    let F (z : S) (u : U) := Q.dynamics (0, z, u)
    let J (z : S × S) := Q.terminalCost (0, z.1, 1, z.2)
    Continuous (Function.uncurry F) →
    (∀ z u, HasFDerivAt (F · u) (DF z u) z) →
    (∀ e, HasFDerivAt J (DJ e) e) →
    (∀ p : FiniteRelaxedAdmissiblePair N P,
      (∀ t ∈ Icc (p.startTime : ℝ) p.endTime, (t, p.path t) ∈ R) →
      (∀ z : FiniteRelaxedAdmissiblePair N P, p.objective ≤ z.objective) →
      ((p.startTime : ℝ), (p.endTime : ℝ)) ∈ W ∧
      P.a < (p.startTime : ℝ) ∧ (p.endTime : ℝ) < P.b ∧
      (∀ a b y, (a, b) ∈ W → (a, p.path p.startTime, b, y) ∈ P.boundary) ∧
      let q := p.asMayerLift.clockLift
      let T := q.duration
      let γ := q.occupationPath
      let cl := projIcc 0 T q.duration_pos.le
      ∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T q.duration_pos))
        (w : (bolzaClockPhysicalState (E := BolzaMayerState E)).ker)
        (v : C(ControlTime T, S)),
        (∀ t : ControlTime T, v t = (w : S) + ∫ s in 0..(t : ℝ),
          relaxedPathField q.duration_pos DF q.occupation s (γ (cl s)) (v (cl s)) +
            (relaxedPathField q.duration_pos F σ s (γ (cl s)) -
              relaxedPathField q.duration_pos F q.occupation s (γ (cl s)))) ∧
        ∀ s : ControlTime T, g (γ s) = 0 → Dg (γ s) (v s) < 0) →
    ∃ p : FiniteRelaxedAdmissiblePair N P,
      (∀ t ∈ Icc (p.startTime : ℝ) p.endTime, (t, p.path t) ∈ R) ∧
      (∀ z : FiniteRelaxedAdmissiblePair N P, p.objective ≤ z.objective) ∧
      let q := p.asMayerLift.clockLift
      let γ := q.occupationPath
      let e := (γ (timeZero q.duration q.duration_pos.le), γ (timeEnd q.duration q.duration_pos.le))
      ∃ α μ r, IsVariableTimeActiveStateBolzaPMP p g Dg (DJ e) DF α μ r := by
  intro Q F J hF hF' hJ hqual
  have hClosed : IsClosed P.controlGraph := hC ▸ isClosed_univ
  obtain ⟨p, hpR, hpmin⟩ := exists_relaxedMinimizer_of_weakCesariProperty N P hClosed
    hf.continuousOn hl.continuousOn.lowerSemicontinuousOn β hβ hlower hB hBtime hTerminal
    source hmin R hR hRD hstate hAC hcesari
  refine ⟨p, hpR, hpmin, ?_⟩
  intro q γ e
  obtain ⟨hWtimes, ha, hb, hfree, hinward⟩ := hqual p hpR hpmin
  obtain ⟨α, μ, r, hα, hμ, hcomp, hsupp, hp, hclock, hdur, hmin⟩ :=
    exists_variableTimeActiveStatePMP_of_bolzaMinimum P p hpmin hC W hfree
      g hg Dg hDg hgd hstateDomain (DJ e) DF hDF hF hF' (hJ e) hW hWtimes ha hb hinward
  exact ⟨α, μ, r, ⟨hα, hμ, hcomp, hsupp, hp, hclock, hdur, hmin⟩⟩

end OptimalControl

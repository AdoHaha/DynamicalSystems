/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.VariableFiberReparametrization

/-! Weak Cesari existence and joint variable-time necessity on parametrized fibers. -/

open Set Filter MeasureTheory
open DynamicalSystems.ClassicalEquiAC
open scoped ContDiff

namespace OptimalControl

variable {E M U V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [SigmaCompactSpace U]
  [MetricSpace V] [MeasurableSpace V] [BorelSpace V] [CompactSpace V] [Nonempty V]

local notation "N" => (Module.finrank ℝ (E × ℝ) + 1)
local notation "Z" => ((ℝ × E) × (ℝ × E))

/-- Weak Cesari existence on the original moving graph yields the same minimizer
and its joint variable-time PMP in fixed compact control coordinates. The
Hamiltonian comparison ranges over the original physical fibers. -/
theorem exists_relaxedMinimizer_parametrizedFibersPMP_of_weakCesariProperty
    (P : FiniteRelaxedBolzaData E U) {φ : ℝ × V → U} {ψ : ℝ × U → V}
    (hφ : Measurable φ) (hmem : ∀ t x v, (t, x, φ (t, v)) ∈ P.controlGraph)
    (hψ : Measurable ψ)
    (hinv : ∀ t x u, (t, x, u) ∈ P.controlGraph → φ (t, ψ (t, u)) = u)
    (hstate : P.stateDomain = univ) (hC : IsClosed P.controlGraph)
    (hf : ContinuousOn P.dynamics P.controlGraph)
    (hl : LowerSemicontinuousOn P.runningCost P.controlGraph)
    (β : ℝ → ℝ) (hβ : IntegrableOn β (Icc P.a P.b))
    (hlower : ∀ z ∈ P.controlGraph, β z.1 ≤ P.runningCost z)
    (hB : IsClosed P.boundary) (hBtime : ∀ z ∈ P.boundary, z.1 < z.2.2.1)
    (hg : LowerSemicontinuousOn P.terminalCost P.boundary)
    (source : ℕ → FiniteRelaxedAdmissiblePair N P)
    (hmin : IsRelaxedMinimizingSequence N P source)
    (R : Set (ℝ × E)) (hR : IsCompact R)
    (hRstate : ∀ n t, t ∈ Icc ((source n).startTime : ℝ) (source n).endTime →
      (t, (source n).path t) ∈ R)
    (hAC : EquiAbsolutelyContinuousOn (fun n ↦ (source n).path)
      (fun n ↦ ((source n).startTime : ℝ)) (fun n ↦ ((source n).endTime : ℝ)))
    (hcesari : ∀ z ∈ R, HasWeakCesariProperty (P.relaxedEpigraph N) z.1 z.2)
    (DF : (ℝ × E) → V → (ℝ × E) →L[ℝ] E)
    (DL : (ℝ × E) → V → (ℝ × E) →L[ℝ] ℝ)
    (hDF : Continuous (Function.uncurry DF)) (hDL : Continuous (Function.uncurry DL))
    (W : Set (ℝ × ℝ)) (hW : IsOpen W) (hWtime : W ⊆ Icc P.a P.b ×ˢ Icc P.a P.b)
    (G : Z → M) (level : M)
    (hchart : ∀ z : Z, (z.1.1, z.2.1) ∈ W →
      ((z.1.1, z.1.2, z.2.1, z.2.2) ∈ P.boundary ↔ G z = level))
    (dg : Z → Z →L[ℝ] ℝ) (DG : Z → Z →L[ℝ] M) :
    let Q := P.parametrizeControls φ
    let g (z : Z) := P.terminalCost (z.1.1, z.1.2, z.2.1, z.2.2)
    Continuous Q.dynamics → Continuous Q.runningCost →
    (∀ z v, HasFDerivAt (fun w : ℝ × E ↦ Q.dynamics (w.1, w.2, v)) (DF z v) z) →
    (∀ z v, HasFDerivAt (fun w : ℝ × E ↦ Q.runningCost (w.1, w.2, v)) (DL z v) z) →
    (∀ p : FiniteRelaxedAdmissiblePair N P,
      (∀ t ∈ Icc (p.startTime : ℝ) p.endTime, (t, p.path t) ∈ R) →
      (∀ w : FiniteRelaxedAdmissiblePair N P, p.objective ≤ w.objective) →
      let e : Z := ((p.startTime, p.path p.startTime), (p.endTime, p.path p.endTime))
      ((p.startTime : ℝ), (p.endTime : ℝ)) ∈ W ∧ Function.Surjective (DG e) ∧
      ContDiffAt ℝ 1 g e ∧ ContDiffAt ℝ 1 G e ∧
      HasFDerivAt g (dg e) e ∧ HasFDerivAt G (DG e) e) →
    ∃ p : FiniteRelaxedAdmissiblePair N P,
      (∀ t ∈ Icc (p.startTime : ℝ) p.endTime, (t, p.path t) ∈ R) ∧
      (∀ w : FiniteRelaxedAdmissiblePair N P, p.objective ≤ w.objective) ∧
      let a : ℝ := p.startTime
      let b : ℝ := p.endTime
      let e : Z := ((a, p.path a), (b, p.path b))
      let q := p.reparametrizeControls hψ hinv
      ∃ (c : ℝ) (r : ℝ → E →L[ℝ] ℝ),
        IsVariableTimeFiniteRelaxedPMP Q q DF DL (DG e) (dg e) c r ∧
        ∀ᵐ t : ℝ, t ∈ Icc a b → ∀ u, (t, p.path t, u) ∈ P.controlGraph →
          let μ := q.occupation.kernel (projIcc 0 q.duration q.duration_pos.le (t - a))
          (∫ v, c * P.runningCost (t, p.path t, φ (t, v)) -
            r t (P.dynamics (t, p.path t, φ (t, v))) ∂μ) ≤
            c * P.runningCost (t, p.path t, u) - r t (P.dynamics (t, p.path t, u)) := by
  intro Q g hfQ hlQ hf' hl' hqual
  obtain ⟨p, hpR, hpmin⟩ := exists_relaxedMinimizer_of_weakCesariProperty N P hC hf hl β hβ
    hlower hB hBtime hg source hmin R hR (hstate ▸ subset_univ _) hRstate hAC hcesari
  refine ⟨p, hpR, hpmin, ?_⟩
  intro a b e q
  obtain ⟨hwin, hreg, hgc, hGc, hgd, hGd⟩ := hqual p hpR hpmin
  exact exists_variableTimePMP_of_parametrizedFibers P hφ hmem hψ hinv hstate p hpmin
    DF DL hDF hDL hfQ hlQ hf' hl' W hW hWtime G level hchart hwin
    (dg e) (DG e) hreg hgc hGc hgd hGd

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CesariRelaxedMinimizer
import DynamicalSystems.OptimalControl.ContinuousTime.CompactRelaxedPathConstraintPMP
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeFiniteRelaxed
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeOccupationToAtoms

/-! A Cesari minimizer with an active state constraint and its measure adjoint. -/

open Set Filter MeasureTheory
open DynamicalSystems.ClassicalEquiAC
open scoped Topology

namespace OptimalControl

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

local notation "N" => (Module.finrank ℝ (E × ℝ) + 1)

/-- Weak Cesari compactness followed by path-constrained necessity for an
autonomous Mayer problem with compact controls, time-dependent state
inequalities, and a free terminal state at each feasible time pair. The source
sequence can vary its horizon. The measure adjoint, final-state transversality,
and Hamiltonian minimum are evaluated on the horizon chosen by the minimizer. -/
theorem exists_relaxedMinimizer_activeStatePMP_of_weakCesariProperty
    (P : FiniteRelaxedBolzaData E U)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (hdyn : P.dynamics = fun z ↦ F z.2.1 z.2.2)
    (hcontrol : P.controlGraph = univ) (hL : P.runningCost = 0)
    (g : ℝ × E → ℝ) (hg : Continuous g)
    (Dg : ℝ × E → E →L[ℝ] ℝ) (hDg : Continuous Dg)
    (hgd : ∀ t x, HasFDerivAt (fun y ↦ g (t, y)) (Dg (t, x)) x)
    (hstateDomain : ∀ t x, (t, x) ∈ P.stateDomain ↔ g (t, x) ≤ 0)
    (hB : IsClosed P.boundary) (hBtime : ∀ z ∈ P.boundary, z.1 < z.2.2.1)
    (hfree : ∀ a x b y, (a, x, b, y) ∈ P.boundary → ∀ z, (a, x, b, z) ∈ P.boundary)
    (hTerminal : LowerSemicontinuousOn P.terminalCost P.boundary)
    (DJ : ℝ → E → ℝ → E → E →L[ℝ] ℝ)
    (hJ : ∀ a x b y, (a, x, b, y) ∈ P.boundary →
      HasFDerivAt (fun z ↦ P.terminalCost (a, x, b, z)) (DJ a x b y) y)
    (source : ℕ → FiniteRelaxedAdmissiblePair N P)
    (hmin : IsRelaxedMinimizingSequence N P source)
    (R : Set (ℝ × E)) (hR : IsCompact R) (hRD : R ⊆ P.stateDomain)
    (hstate : ∀ n t, t ∈ Icc ((source n).startTime : ℝ) (source n).endTime →
      (t, (source n).path t) ∈ R)
    (hAC : EquiAbsolutelyContinuousOn (fun n ↦ (source n).path)
      (fun n ↦ ((source n).startTime : ℝ)) (fun n ↦ ((source n).endTime : ℝ)))
    (hcesari : ∀ z ∈ R, HasWeakCesariProperty (P.relaxedEpigraph N) z.1 z.2)
    (hinward : ∀ q : FiniteRelaxedAdmissiblePair N P,
      (∀ t ∈ Icc (q.startTime : ℝ) q.endTime, (t, q.path t) ∈ R) →
      (∀ z : FiniteRelaxedAdmissiblePair N P, q.objective ≤ z.objective) →
      let a : ℝ := q.startTime
      let T := q.duration
      let γ := q.occupationPath
      let cl := projIcc 0 T q.duration_pos.le
      ∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T q.duration_pos))
        (v : C(Icc 0 T, E)),
        (∀ t : ControlTime T, v t = ∫ s in 0..(t : ℝ),
          relaxedPathField q.duration_pos DF q.occupation s (γ (cl s)) (v (cl s)) +
            (relaxedPathField q.duration_pos F σ s (γ (cl s)) -
              relaxedPathField q.duration_pos F q.occupation s (γ (cl s)))) ∧
        ∀ s : ControlTime T, g (a + s, γ s) = 0 → Dg (a + s, γ s) (v s) < 0) :
    ∃ q : FiniteRelaxedAdmissiblePair N P,
      (∀ t ∈ Icc (q.startTime : ℝ) q.endTime, (t, q.path t) ∈ R) ∧
      (∀ z : FiniteRelaxedAdmissiblePair N P, q.objective ≤ z.objective) ∧
      let a : ℝ := q.startTime
      let b : ℝ := q.endTime
      let T := q.duration
      let γ := q.occupationPath
      ∃ (α : ℝ) (μ : Measure (ControlTime T)) (p : ℝ → E →L[ℝ] ℝ),
        0 < α ∧ IsFiniteMeasure μ ∧ (∫ s, g (a + s, γ s) ∂μ) = 0 ∧
        μ {s | g (a + s, γ s) ≠ 0} = 0 ∧
        IsPathMeasureAdjoint (ControlTime T) T q.duration_pos.le id
          (fun s : ControlTime T ↦ Dg (a + s, γ s)) μ
          (fun s ↦ relaxedPathField q.duration_pos DF q.occupation s
            (γ (projIcc 0 T q.duration_pos.le s)))
          (α • DJ a (q.path a) b (q.path b)) p ∧
        ∀ᵐ s ∂(horizonProbability T q.duration_pos).toMeasure, ∀ u,
          (∫ v, p s (F (γ s) v) ∂q.occupation.kernel s) ≤ p s (F (γ s) u) := by
  have hf : Continuous P.dynamics := by rw [hdyn]; exact hF.comp continuous_snd
  have hl : Continuous P.runningCost := by rw [hL]; exact continuous_const
  obtain ⟨q, hqR, hqmin⟩ := exists_relaxedMinimizer_of_weakCesariProperty N P
    (hcontrol ▸ isClosed_univ) hf.continuousOn hl.continuousOn.lowerSemicontinuousOn
    0 (integrable_zero _ _ _).integrableOn (by simp [hL]) hB hBtime hTerminal
    source hmin R hR hRD hstate hAC hcesari
  refine ⟨q, hqR, hqmin, ?_⟩
  intro a b T γ
  let κ : C(ControlTime T, ControlTime T) := ContinuousMap.id _
  let c (z : ControlTime T × E) := g (a + z.1, z.2)
  let Dc (z : ControlTime T × E) := Dg (a + z.1, z.2)
  let Φ (z : E) := P.terminalCost (a, q.path a, b, z)
  have hcMap : Continuous (fun z : ControlTime T × E ↦ (a + (z.1 : ℝ), z.2)) :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hleft : γ (timeZero T q.duration_pos.le) = q.path a := by
    simp [γ, timeZero, a]
  have hright : γ (timeEnd T q.duration_pos.le) = q.path b := by
    simp [γ, timeEnd, b, T]
  have hJ' : HasFDerivAt Φ (DJ a (q.path a) b (q.path b))
      (γ (timeEnd T q.duration_pos.le)) :=
    hright ▸ hJ a (q.path a) b (q.path b) q.boundary_mem
  have href : IsRelaxedTrajectory q.duration_pos (fun _ ↦ F)
      (γ (timeZero T q.duration_pos.le)) γ q.occupation := by
    simpa only [hdyn] using (q.occupation_admissible hf).1
  have hfeas (s : ControlTime T) : c (s, γ (κ s)) ≤ 0 := by
    have ht : a + (s : ℝ) ∈ Icc a b :=
      ⟨le_add_of_nonneg_right s.2.1,
        (add_le_add_right s.2.2 a).trans_eq q.start_add_duration⟩
    exact (hstateDomain _ _).mp (q.state_mem _ ht)
  have hobj (w : FiniteRelaxedAdmissiblePair N P) :
      w.objective = P.terminalCost w.endpointData := by
    simp [FiniteRelaxedAdmissiblePair.objective, FiniteRelaxedAdmissiblePair.cost,
      finiteRelaxedRunningCost, hL]
  have hopt (z : C(Icc 0 T, E)) (hz : ∀ s, c (s, z (κ s)) ≤ 0)
      (htraj : ∃ σ, IsRelaxedTrajectory q.duration_pos (fun _ ↦ F)
        (γ (timeZero T q.duration_pos.le)) (BoundedContinuousFunction.mkOfCompact z) σ) :
      Φ (γ (timeEnd T q.duration_pos.le)) ≤ Φ (z (timeEnd T q.duration_pos.le)) := by
    obtain ⟨σ, hσ⟩ := htraj
    let zB := BoundedContinuousFunction.mkOfCompact z
    have hz₀ : z (timeZero T q.duration_pos.le) = q.path a := by
      have h := hσ (timeZero T q.duration_pos.le)
      change z (timeZero T q.duration_pos.le) = γ (timeZero T q.duration_pos.le) +
        T • ∫ w in Ioc (timeZero T q.duration_pos.le) (timeZero T q.duration_pos.le) ×ˢ univ,
          F (z w.1) w.2 ∂σ.measure at h
      simpa only [hleft, Ioc_self, empty_prod, setIntegral_empty, smul_zero, add_zero] using h
    have hzAd : IsVariableTimeRelaxedAdmissible (fun t x u ↦ P.dynamics (t, x, u))
        {e | (e.1.1, e.1.2, e.2.1, e.2.2) ∈ P.boundary} a T q.duration_pos zB σ := by
      constructor
      · rw [hdyn]
        change IsRelaxedTrajectory q.duration_pos (fun _ ↦ F)
          (z (timeZero T q.duration_pos.le)) zB σ
        rw [hz₀, ← hleft]
        exact hσ
      · change (a, z (timeZero T q.duration_pos.le), a + T,
          z (timeEnd T q.duration_pos.le)) ∈ P.boundary
        rw [hz₀, q.start_add_duration]
        exact hfree a (q.path a) b (q.path b) q.boundary_mem _
    have hb : a + T ∈ Icc P.a P.b := q.start_add_duration ▸ q.endTime.2
    obtain ⟨w, _, _, _, hw⟩ :=
      exists_finiteRelaxedAdmissiblePair_of_variableTimeRelaxedAdmissible_of_state_mem
        P hcontrol hf hl q.duration_pos q.startTime.2 hb
        (fun s ↦ (hstateDomain _ _).mpr (hz s)) hzAd
    have h := hqmin w
    rw [hobj, hw, variableTimeCost, hL] at h
    change P.terminalCost q.endpointData ≤
      P.terminalCost (a, z (timeZero T q.duration_pos.le), a + T,
        z (timeEnd T q.duration_pos.le)) + T * ∫ _ : ControlTime T × U, 0 ∂σ.measure at h
    rw [hz₀, q.start_add_duration, integral_zero, mul_zero, add_zero] at h
    simpa only [FiniteRelaxedAdmissiblePair.endpointData, Φ, hright] using h
  exact exists_normal_compactRelaxedPathConstraintPMP q.duration_pos hF hDF hder
    γ.toContinuousMap q.occupation href κ c (hg.comp hcMap) Dc (hDg.comp hcMap)
    (fun s x ↦ hgd (a + s) x) Φ _ hJ' hfeas (Eventually.of_forall hopt) (hinward q hqR hqmin)

end OptimalControl

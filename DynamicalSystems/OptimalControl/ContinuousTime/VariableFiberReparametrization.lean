/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CesariVariableTimePMP

/-! Time-dependent control coordinates preserve variable-horizon Bolza comparisons. -/

open Set Filter MeasureTheory
open scoped ContDiff

namespace OptimalControl

variable {E U V : Type*}

namespace FiniteRelaxedBolzaData

/-- Pull back the fields to a fixed parameter space for the moving controls. -/
def parametrizeControls (P : FiniteRelaxedBolzaData E U) (φ : ℝ × V → U) :
    FiniteRelaxedBolzaData E V where
  a := P.a
  b := P.b
  time_order := P.time_order
  stateDomain := P.stateDomain
  controlGraph := univ
  dynamics z := P.dynamics (z.1, z.2.1, φ (z.1, z.2.2))
  runningCost z := P.runningCost (z.1, z.2.1, φ (z.1, z.2.2))
  boundary := P.boundary
  terminalCost := P.terminalCost

end FiniteRelaxedBolzaData

namespace FiniteRelaxedAdmissiblePair

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U] [MeasurableSpace V]
variable {N : ℕ} {P : FiniteRelaxedBolzaData E U} {φ : ℝ × V → U}

private theorem measurable_atomMap {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ψ : ℝ × A → B} (hψ : Measurable ψ) {u : ℝ → FiniteRelaxedControl N A}
    (hu : Measurable u) : Measurable (fun t ↦ ((u t).1, fun i ↦ ψ (t, (u t).2 i))) :=
  hu.fst.prodMk (Measurable.of_eval fun i ↦
    hψ.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hu.snd)))

/-- Every parameterized comparison projects to the original graph, preserving the
path, times, velocity and cost. -/
def projectControls (q : FiniteRelaxedAdmissiblePair N (P.parametrizeControls φ))
    (hφ : Measurable φ) (hmem : ∀ t x v, (t, x, φ (t, v)) ∈ P.controlGraph) :
    FiniteRelaxedAdmissiblePair N P where
  startTime := q.startTime
  endTime := q.endTime
  time_lt := q.time_lt
  path := q.path
  control := fun t ↦ ((q.control t).1, fun i ↦ φ (t, (q.control t).2 i))
  measurable_control := measurable_atomMap hφ q.measurable_control
  continuous_path := q.continuous_path
  state_mem := q.state_mem
  graph_mem := q.graph_mem.mono fun t ht ↦ ⟨ht.1, ht.2.1, fun _ ↦ hmem t _ _⟩
  velocity_integrable := q.velocity_integrable
  cost_integrable := q.cost_integrable
  integral_law := q.integral_law
  boundary_mem := q.boundary_mem

/-- Projection preserves the complete Bolza cost. -/
theorem projectControls_objective (q : FiniteRelaxedAdmissiblePair N (P.parametrizeControls φ))
    (hφ : Measurable φ) (hmem : ∀ t x v, (t, x, φ (t, v)) ∈ P.controlGraph) :
    (q.projectControls hφ hmem).objective = q.objective := rfl

variable (p : FiniteRelaxedAdmissiblePair N P) {ψ : ℝ × U → V}

omit [MeasurableSpace V] in
private theorem reparametrize_rightInverse_ae
    (hinv : ∀ t x u, (t, x, u) ∈ P.controlGraph → φ (t, ψ (t, u)) = u) :
    ∀ᵐ t ∂volume.restrict (Icc (p.startTime : ℝ) p.endTime),
      ∀ i, φ (t, ψ (t, (p.control t).2 i)) = (p.control t).2 i :=
  p.graph_mem.mono fun t ht i ↦ hinv t _ _ (ht.2.2 i)

omit [MeasurableSpace V] in
private theorem reparametrize_velocity_ae
    (hinv : ∀ t x u, (t, x, u) ∈ P.controlGraph → φ (t, ψ (t, u)) = u) :
    (fun t ↦ finiteRelaxedVelocity N (P.parametrizeControls φ).dynamics
      (t, p.path t, ((p.control t).1, fun i ↦ ψ (t, (p.control t).2 i)))) =ᵐ[
        volume.restrict (Icc (p.startTime : ℝ) p.endTime)] p.velocity := by
  filter_upwards [p.reparametrize_rightInverse_ae hinv] with t ht
  simp only [FiniteRelaxedBolzaData.parametrizeControls, velocity, finiteRelaxedVelocity, ht]

omit [MeasurableSpace V] in
private theorem reparametrize_cost_ae
    (hinv : ∀ t x u, (t, x, u) ∈ P.controlGraph → φ (t, ψ (t, u)) = u) :
    (fun t ↦ finiteRelaxedRunningCost N (P.parametrizeControls φ).runningCost
      (t, p.path t, ((p.control t).1, fun i ↦ ψ (t, (p.control t).2 i)))) =ᵐ[
        volume.restrict (Icc (p.startTime : ℝ) p.endTime)] p.cost := by
  filter_upwards [p.reparametrize_rightInverse_ae hinv] with t ht
  simp only [FiniteRelaxedBolzaData.parametrizeControls, cost, finiteRelaxedRunningCost, ht]

/-- Encode each nominal atom by a measurable right inverse on the admissible graph.
The right inverse is used only almost everywhere on the reference horizon. -/
def reparametrizeControls (hψ : Measurable ψ)
    (hinv : ∀ t x u, (t, x, u) ∈ P.controlGraph → φ (t, ψ (t, u)) = u) :
    FiniteRelaxedAdmissiblePair N (P.parametrizeControls φ) where
  startTime := p.startTime
  endTime := p.endTime
  time_lt := p.time_lt
  path := p.path
  control := fun t ↦ ((p.control t).1, fun i ↦ ψ (t, (p.control t).2 i))
  measurable_control := measurable_atomMap hψ p.measurable_control
  continuous_path := p.continuous_path
  state_mem := p.state_mem
  graph_mem := p.graph_mem.mono fun _ ht ↦ ⟨ht.1, ht.2.1, fun _ ↦ mem_univ _⟩
  velocity_integrable := p.velocity_integrable.congr (p.reparametrize_velocity_ae hinv).symm
  cost_integrable := p.cost_integrable.congr (p.reparametrize_cost_ae hinv).symm
  integral_law s hs t ht hst := by
    rw [p.integral_law s hs t ht hst]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono_set volume
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)))
      (p.reparametrize_velocity_ae hinv).symm)
  boundary_mem := p.boundary_mem

/-- Re-encoding atoms preserves the exact Bolza objective. -/
theorem reparametrizeControls_objective (hψ : Measurable ψ)
    (hinv : ∀ t x u, (t, x, u) ∈ P.controlGraph → φ (t, ψ (t, u)) = u) :
    (p.reparametrizeControls hψ hinv).objective = p.objective := by
  change P.terminalCost p.endpointData + (∫ t in Icc (p.startTime : ℝ) p.endTime,
    finiteRelaxedRunningCost N (P.parametrizeControls φ).runningCost
      (t, p.path t, ((p.control t).1, fun i ↦ ψ (t, (p.control t).2 i)))) =
        P.terminalCost p.endpointData + ∫ t in Icc (p.startTime : ℝ) p.endTime, p.cost t
  rw [integral_congr_ae (p.reparametrize_cost_ae hinv)]

/-- The re-encoded minimizer is optimal among all parameterized comparisons,
including comparisons at different physical endpoint times. -/
theorem reparametrizeControls_optimal (hφ : Measurable φ)
    (hmem : ∀ t x v, (t, x, φ (t, v)) ∈ P.controlGraph) (hψ : Measurable ψ)
    (hinv : ∀ t x u, (t, x, u) ∈ P.controlGraph → φ (t, ψ (t, u)) = u)
    (hopt : ∀ z : FiniteRelaxedAdmissiblePair N P, p.objective ≤ z.objective)
    (z : FiniteRelaxedAdmissiblePair N (P.parametrizeControls φ)) :
    (p.reparametrizeControls hψ hinv).objective ≤ z.objective := by
  rw [p.reparametrizeControls_objective hψ hinv, ← z.projectControls_objective hφ hmem]
  exact hopt (z.projectControls hφ hmem)

end FiniteRelaxedAdmissiblePair

/-- The parameterized Hamiltonian has exactly the values of the original
Hamiltonian on the physical fiber. In particular their infima coincide, including
at the endpoints used in free-time transversality. -/
theorem FiniteRelaxedBolzaData.parametrizeControls_hamiltonian_range
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FiniteRelaxedBolzaData E U) {φ : ℝ × V → U} {ψ : ℝ × U → V}
    (hmem : ∀ t x v, (t, x, φ (t, v)) ∈ P.controlGraph)
    (hinv : ∀ t x u, (t, x, u) ∈ P.controlGraph → φ (t, ψ (t, u)) = u)
    (c t : ℝ) (x : E) (p : E →L[ℝ] ℝ) :
    range (fun v ↦ c * (P.parametrizeControls φ).runningCost (t, x, v) -
      p ((P.parametrizeControls φ).dynamics (t, x, v))) =
      (fun u ↦ c * P.runningCost (t, x, u) - p (P.dynamics (t, x, u))) ''
        {u | (t, x, u) ∈ P.controlGraph} := by
  ext r
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨φ (t, v), hmem t x v, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨ψ (t, u), ?_⟩
    simp only [FiniteRelaxedBolzaData.parametrizeControls, hinv t x u hu]

section VariableTime

variable {M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MeasurableSpace U] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
  [CompactSpace V] [Nonempty V]

local notation "N" => (Module.finrank ℝ (E × ℝ) + 1)
local notation "Z" => ((ℝ × E) × (ℝ × E))

/-- An actual free-time Bolza optimum on a moving control graph has the joint
endpoint PMP if a fixed compact parameter space covers the fibers and the
pulled-back fields satisfy the continuous-derivative hypotheses. The comparison
in the conclusion ranges over the original controls at physical time. -/
theorem exists_variableTimePMP_of_parametrizedFibers
    (P : FiniteRelaxedBolzaData E U) {φ : ℝ × V → U} {ψ : ℝ × U → V}
    (hφ : Measurable φ) (hmem : ∀ t x v, (t, x, φ (t, v)) ∈ P.controlGraph)
    (hψ : Measurable ψ)
    (hinv : ∀ t x u, (t, x, u) ∈ P.controlGraph → φ (t, ψ (t, u)) = u)
    (hstate : P.stateDomain = univ) (p : FiniteRelaxedAdmissiblePair N P)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair N P, p.objective ≤ q.objective)
    (DF : (ℝ × E) → V → (ℝ × E) →L[ℝ] E)
    (DL : (ℝ × E) → V → (ℝ × E) →L[ℝ] ℝ)
    (hDF : Continuous (Function.uncurry DF)) (hDL : Continuous (Function.uncurry DL)) :
    let Q := P.parametrizeControls φ
    Continuous Q.dynamics → Continuous Q.runningCost →
    (∀ z v, HasFDerivAt (fun w : ℝ × E ↦ Q.dynamics (w.1, w.2, v)) (DF z v) z) →
    (∀ z v, HasFDerivAt (fun w : ℝ × E ↦ Q.runningCost (w.1, w.2, v)) (DL z v) z) →
    ∀ (W : Set (ℝ × ℝ)), IsOpen W → W ⊆ Icc P.a P.b ×ˢ Icc P.a P.b →
    ∀ (G : Z → M) (level : M),
    (∀ z : Z, (z.1.1, z.2.1) ∈ W →
      ((z.1.1, z.1.2, z.2.1, z.2.2) ∈ P.boundary ↔ G z = level)) →
    ((p.startTime : ℝ), (p.endTime : ℝ)) ∈ W →
    ∀ (dg : Z →L[ℝ] ℝ) (DG : Z →L[ℝ] M), Function.Surjective DG →
    let a : ℝ := p.startTime
    let b : ℝ := p.endTime
    let e : Z := ((a, p.path a), (b, p.path b))
    let g (z : Z) := P.terminalCost (z.1.1, z.1.2, z.2.1, z.2.2)
    ContDiffAt ℝ 1 g e → ContDiffAt ℝ 1 G e →
    HasFDerivAt g dg e → HasFDerivAt G DG e →
    let q := p.reparametrizeControls hψ hinv
    ∃ (c : ℝ) (costate : ℝ → E →L[ℝ] ℝ),
      IsVariableTimeFiniteRelaxedPMP Q q DF DL DG dg c costate ∧
      ∀ᵐ t : ℝ, t ∈ Icc a b → ∀ u, (t, p.path t, u) ∈ P.controlGraph →
        let μ := q.occupation.kernel (projIcc 0 q.duration q.duration_pos.le (t - a))
        (∫ v, c * P.runningCost (t, p.path t, φ (t, v)) -
          costate t (P.dynamics (t, p.path t, φ (t, v))) ∂μ) ≤
          c * P.runningCost (t, p.path t, u) - costate t (P.dynamics (t, p.path t, u)) := by
  intro Q hf hl hf' hl' W hW hWtime G level hchart hwin dg DG hreg a b e g hg hG hdg hDG q
  obtain ⟨c, costate, hp⟩ := exists_variableTimePMP_of_finiteRelaxedMinimum Q hstate rfl hf hl
    DF DL hDF hDL hf' hl' W hW hWtime G level hchart q
    (p.reparametrizeControls_optimal hφ hmem hψ hinv hopt) hwin dg DG hreg hg hG hdg hDG
  refine ⟨c, costate, hp, ?_⟩
  filter_upwards [hp.minimum] with t ht htI u hu
  have h := ht htI (ψ (t, u))
  let μ := q.occupation.kernel (projIcc 0 q.duration q.duration_pos.le (t - a))
  change (∫ v, c * P.runningCost (t, p.path t, φ (t, v)) -
      costate t (P.dynamics (t, p.path t, φ (t, v))) ∂μ) ≤
      c * P.runningCost (t, p.path t, φ (t, ψ (t, u))) -
        costate t (P.dynamics (t, p.path t, φ (t, ψ (t, u)))) at h
  simpa only [hinv t (p.path t) u hu] using h

end VariableTime

end OptimalControl

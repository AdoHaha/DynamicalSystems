/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CesariRelaxedMinimizer
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeFiniteRelaxed
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeOccupationToAtoms
import DynamicalSystems.OptimalControl.ContinuousTime.EndpointInequalityPMP

/-! Cesari Bolza minimizers and Pontryagin necessity with finitely many endpoint inequalities. -/

open Set Filter MeasureTheory
open DynamicalSystems.ClassicalEquiAC DynamicalSystems.MeasurableLift
open scoped BoundedContinuousFunction ContDiff Interval Topology

namespace OptimalControl

variable {E M U I : Type*} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

local notation "Slack" => (I → ℝ)
local notation "AtomCount" => (Module.finrank ℝ (E × ℝ) + 1)
local notation "Endpoints" => (ℝ × E) × (ℝ × E)
local notation "Dual" => E →L[ℝ] ℝ

variable (P : FiniteRelaxedBolzaData E U)

private abbrev occupationDynamics (z : ℝ × E) (u : U) : E :=
  P.dynamics (z.1, z.2, u)

private abbrev occupationRunningCost (z : ℝ × E) (u : U) : ℝ :=
  P.runningCost (z.1, z.2, u)

private abbrev occupationTerminalCost (z : Endpoints) : ℝ :=
  P.terminalCost (z.1.1, z.1.2, z.2.1, z.2.2)

local notation "F" => (occupationDynamics P)
local notation "L" => (occupationRunningCost P)
local notation "g" => (occupationTerminalCost P)

/-- The finite-atomic minimum retains its original path and occupation kernel
in the physical PMP with finitely many endpoint inequalities. -/
theorem exists_endpointInequalityPMP_of_finiteRelaxedMinimum
    (hstate : P.stateDomain = univ) (hcontrol : P.controlGraph = univ)
    (hf : Continuous P.dynamics) (hl : Continuous P.runningCost)
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (hDF : Continuous (Function.uncurry DF)) (hDL : Continuous (Function.uncurry DL))
    (hf' : ∀ z u, HasFDerivAt (F · u) (DF z u) z)
    (hl' : ∀ z u, HasFDerivAt (L · u) (DL z u) z)
    (W : Set (ℝ × ℝ)) (hW : IsOpen W)
    (G : Endpoints → M) (level : M) (B : Endpoints → Slack)
    (hWtime : ∀ z : Endpoints, (z.1.1, z.2.1) ∈ W →
      G z = level ∧ (∀ i, B z i ≤ 0) → (z.1.1, z.2.1) ∈ Icc P.a P.b ×ˢ Icc P.a P.b)
    (hchart : ∀ z : Endpoints, (z.1.1, z.2.1) ∈ W →
      ((z.1.1, z.1.2, z.2.1, z.2.2) ∈ P.boundary ↔ G z = level ∧ ∀ i, B z i ≤ 0))
    (q : FiniteRelaxedAdmissiblePair AtomCount P)
    (hmin : ∀ z : FiniteRelaxedAdmissiblePair AtomCount P, q.objective ≤ z.objective)
    (hwindow : ((q.startTime : ℝ), (q.endTime : ℝ)) ∈ W)
    (dg : Endpoints →L[ℝ] ℝ) (DG : Endpoints →L[ℝ] M) (DB : Endpoints →L[ℝ] Slack)
    (hregular : Function.Surjective DG) :
    let e : Endpoints := ((q.startTime, q.path q.startTime), (q.endTime, q.path q.endTime))
    ContDiffAt ℝ 1 g e → ContDiffAt ℝ 1 G e → ContDiffAt ℝ 1 B e →
    HasFDerivAt g dg e → HasFDerivAt G DG e → HasFDerivAt B DB e →
    let ν := fun t ↦ q.occupation.kernel (projIcc 0 q.duration q.duration_pos.le (t - q.startTime))
    ∃ (c : ℝ) (β : Slack) (p : ℝ → Dual),
      IsEndpointInequalityPMP q.startTime q.endTime (B e) q.path ν F DF L DL DG dg DB c β p := by
  intro e hgc hGc hBc hg' hG' hB' ν
  let a : ℝ := q.startTime
  let d := q.duration
  let hd := q.duration_pos
  let x := q.occupationPath
  have hb : a + d = (q.endTime : ℝ) := q.start_add_duration
  have hx := q.occupation_admissible hf
  have he : ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))) = e := by
    simp [e, a, d, x, timeZero, timeEnd]
  have hw : (a, a + d) ∈ W := hb.symm ▸ hwindow
  have hx' : IsVariableTimeRelaxedAdmissible (fun t x u ↦ P.dynamics (t, x, u))
      {z | G z = level ∧ ∀ i, B z i ≤ 0} a d hd x q.occupation :=
    ⟨hx.1, (hchart _ hw).mp hx.2⟩
  have hf_c : Continuous (Function.uncurry F) :=
    hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hl_c : Continuous (Function.uncurry L) :=
    hl.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hopt (a' d' : ℝ) (hd' : 0 < d') (y : ControlTime d' →ᵇ E)
      (σ : RelaxedControl (ControlTime d') U (horizonProbability d' hd'))
      (hw' : (a', a' + d') ∈ W)
      (hy : IsVariableTimeRelaxedAdmissible (fun t x u ↦ P.dynamics (t, x, u))
        {z | G z = level ∧ ∀ i, B z i ≤ 0} a' d' hd' y σ) :
      variableTimeCost (fun t x u ↦ P.runningCost (t, x, u)) (fun v w ↦ g (v, w))
          a d hd x q.occupation ≤
        variableTimeCost (fun t x u ↦ P.runningCost (t, x, u)) (fun v w ↦ g (v, w))
          a' d' hd' y σ := by
    obtain ⟨ha', hb'⟩ := hWtime _ hw' hy.2
    obtain ⟨r, _, _, _, hr⟩ := exists_finiteRelaxedAdmissiblePair_of_variableTimeRelaxedAdmissible
      P hstate hcontrol hf hl hd' ha' hb' ⟨hy.1, (hchart _ hw').mpr hy.2⟩
    rw [q.occupation_cost hl, ← hr]
    exact hmin r
  obtain ⟨c, β, p, hp⟩ :=
    exists_variableTimeRelaxedPMP_with_endpointInequalities a d hd x q.occupation
      hf_c hDF hl_c hDL hf' hl' g G level B dg DG DB
      (he.symm ▸ hgc) (he.symm ▸ hGc) (he.symm ▸ hBc)
      (he.symm ▸ hg') (he.symm ▸ hG') (he.symm ▸ hB') hregular hx' W hW hw hopt
  have hX (t : ℝ) (ht : t ∈ Icc a (a + d)) :
      x (projIcc 0 d hd.le (t - a)) = q.path t := by
    have ht' : t - a ∈ Icc 0 d :=
      ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add.mpr (by simpa [add_comm] using ht.2)⟩
    rw [projIcc_of_mem hd.le ht', q.occupationPath_apply]
    congr 1
    change a + (t - a) = t
    ring
  refine ⟨c, β, p, hp.cost_nonneg, hp.inequality_nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [he] using hp.complementary_slackness
  · simpa only [hb] using hp.adjoint_ac
  · filter_upwards [hp.adjoint_equation] with t ht htI
    have htI' : t ∈ Icc a (a + d) := hb.symm ▸ htI
    simpa only [hX _ htI'] using ht htI'
  · filter_upwards [hp.minimum] with t ht htI
    have htI' : t ∈ Icc a (a + d) := hb.symm ▸ htI
    simpa only [hX _ htI'] using ht htI'
  · have hXa := hX a (left_mem_Icc.mpr (le_add_of_nonneg_right hd.le))
    have hXb := hX (a + d) (right_mem_Icc.mpr (le_add_of_nonneg_right hd.le))
    have htan := hp.transversality
    simp only [hXa, hXb] at htan
    simpa only [hb] using htan
  · simpa only [hb] using hp.nontrivial

/-- The compact-control Cesari construction supplies a Bolza minimizer and
its physical PMP with simultaneous endpoint complementarity. -/
theorem exists_relaxedMinimizer_endpointInequalityPMP_of_weakCesariProperty
    (hstate : P.stateDomain = univ) (hcontrol : P.controlGraph = univ)
    (hf : Continuous P.dynamics) (hl : Continuous P.runningCost)
    (β : ℝ → ℝ) (hβ : IntegrableOn β (Icc P.a P.b))
    (hlower : ∀ z, β z.1 ≤ P.runningCost z)
    (hB : IsClosed P.boundary) (hBtime : ∀ z ∈ P.boundary, z.1 < z.2.2.1)
    (hg : LowerSemicontinuousOn P.terminalCost P.boundary)
    (q : ℕ → FiniteRelaxedAdmissiblePair AtomCount P)
    (hmin : IsRelaxedMinimizingSequence AtomCount P q)
    (R : Set (ℝ × E)) (hR : IsCompact R)
    (hRstate : ∀ n t, t ∈ Icc ((q n).startTime : ℝ) ((q n).endTime : ℝ) →
      (t, (q n).path t) ∈ R)
    (hAC : EquiAbsolutelyContinuousOn (fun n ↦ (q n).path)
      (fun n ↦ ((q n).startTime : ℝ)) (fun n ↦ ((q n).endTime : ℝ)))
    (hcesari : ∀ z ∈ R, HasWeakCesariProperty
      (fun t x ↦ convexHull ℝ
        (constrainedVelocityCostSet P.controlGraph P.dynamics P.runningCost t x)) z.1 z.2)
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (hDF : Continuous (Function.uncurry DF)) (hDL : Continuous (Function.uncurry DL))
    (hf' : ∀ z u, HasFDerivAt (F · u) (DF z u) z)
    (hl' : ∀ z u, HasFDerivAt (L · u) (DL z u) z)
    (W : Set (ℝ × ℝ)) (hW : IsOpen W)
    (G : Endpoints → M) (level : M) (B : Endpoints → Slack)
    (hWtime : ∀ z : Endpoints, (z.1.1, z.2.1) ∈ W →
      G z = level ∧ (∀ i, B z i ≤ 0) → (z.1.1, z.2.1) ∈ Icc P.a P.b ×ˢ Icc P.a P.b)
    (hchart : ∀ z : Endpoints, (z.1.1, z.2.1) ∈ W →
      ((z.1.1, z.1.2, z.2.1, z.2.2) ∈ P.boundary ↔ G z = level ∧ ∀ i, B z i ≤ 0))
    (dg : Endpoints → Endpoints →L[ℝ] ℝ) (DG : Endpoints → Endpoints →L[ℝ] M)
    (DB : Endpoints → Endpoints →L[ℝ] Slack)
    (hqualification : ∀ z : FiniteRelaxedAdmissiblePair AtomCount P,
      (∀ t ∈ Icc (z.startTime : ℝ) z.endTime, (t, z.path t) ∈ R) →
      (∀ w : FiniteRelaxedAdmissiblePair AtomCount P, z.objective ≤ w.objective) →
      let e : Endpoints := ((z.startTime, z.path z.startTime), (z.endTime, z.path z.endTime))
      ((z.startTime : ℝ), (z.endTime : ℝ)) ∈ W ∧ Function.Surjective (DG e) ∧
        ContDiffAt ℝ 1 g e ∧ ContDiffAt ℝ 1 G e ∧ ContDiffAt ℝ 1 B e ∧
        HasFDerivAt g (dg e) e ∧ HasFDerivAt G (DG e) e ∧ HasFDerivAt B (DB e) e) :
    ∃ z : FiniteRelaxedAdmissiblePair AtomCount P,
      (∀ t ∈ Icc (z.startTime : ℝ) z.endTime, (t, z.path t) ∈ R) ∧
      (∀ w : FiniteRelaxedAdmissiblePair AtomCount P, z.objective ≤ w.objective) ∧
      let e : Endpoints := ((z.startTime, z.path z.startTime), (z.endTime, z.path z.endTime))
      let ν := fun t ↦
        z.occupation.kernel (projIcc 0 z.duration z.duration_pos.le (t - z.startTime))
      ∃ (c : ℝ) (β : Slack) (p : ℝ → Dual),
        IsEndpointInequalityPMP z.startTime z.endTime (B e) z.path ν F DF L DL
          (DG e) (dg e) (DB e) c β p := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hN : Module.finrank ℝ E + 2 ≤ AtomCount := by
    rw [Module.finrank_prod, Module.finrank_self]
  obtain ⟨z, hzR, hzmin⟩ :=
    exists_relaxedMinimizer_of_weakCesariProperty_of_convexHull AtomCount hN P
      (by rw [hcontrol]; exact isClosed_univ) hf.continuousOn hl.continuousOn.lowerSemicontinuousOn
      β hβ (fun v _ ↦ hlower v) hB hBtime hg q hmin R hR (by rw [hstate]; exact subset_univ _)
      hRstate hAC hcesari
  obtain ⟨hwin, hreg, hgc, hGc, hBc, hgd, hGd, hBd⟩ := hqualification z hzR hzmin
  exact ⟨z, hzR, hzmin, exists_endpointInequalityPMP_of_finiteRelaxedMinimum P hstate hcontrol hf hl
    DF DL hDF hDL hf' hl' W hW G level B hWtime hchart z hzmin hwin _ _ _ hreg hgc hGc hBc
      hgd hGd hBd⟩

end OptimalControl

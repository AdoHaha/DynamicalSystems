/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CesariRelaxedMinimizer
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeFiniteRelaxed
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeOccupationToAtoms
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeRelaxedPMP
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimePMPReindex

/-! Compact-control Cesari existence and variable-time necessity for the same relaxed minimizer. -/

open Set Filter MeasureTheory
open DynamicalSystems.ClassicalEquiAC DynamicalSystems.MeasurableLift
open scoped BoundedContinuousFunction ContDiff Interval Topology

namespace OptimalControl

variable {E M U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

local notation "AtomCount" => (Module.finrank ℝ (E × ℝ) + 1)
local notation "Endpoints" => (ℝ × E) × (ℝ × E)
local notation "Dual" => E →L[ℝ] ℝ

variable (P : FiniteRelaxedBolzaData E U)

private def occupationDynamics (z : ℝ × E) (u : U) : E :=
  P.dynamics (z.1, z.2, u)

private def occupationRunningCost (z : ℝ × E) (u : U) : ℝ :=
  P.runningCost (z.1, z.2, u)

private def occupationTerminalCost (z : Endpoints) : ℝ :=
  P.terminalCost (z.1.1, z.1.2, z.2.1, z.2.2)

local notation "F" => (occupationDynamics P)
local notation "L" => (occupationRunningCost P)
local notation "g" => (occupationTerminalCost P)

/-- The physical-time Pontryagin conditions for the finite minimum, evaluated
with the occupation measure of its original atoms. -/
structure IsVariableTimeFiniteRelaxedPMP
    (q : FiniteRelaxedAdmissiblePair AtomCount P)
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (DG : Endpoints →L[ℝ] M) (dg : Endpoints →L[ℝ] ℝ)
    (c : ℝ) (p : ℝ → Dual) : Prop where
  cost_nonneg : 0 ≤ c
  adjoint_ac : AbsolutelyContinuousOnInterval p q.startTime q.endTime
  adjoint_equation :
    let μ := fun t ↦ q.occupation.kernel (projIcc 0 q.duration q.duration_pos.le (t - q.startTime))
    ∀ᵐ t : ℝ, t ∈ Icc (q.startTime : ℝ) q.endTime → HasDerivAt p
      (∫ u, controlHamiltonianStateDerivative c DL DF (t, q.path t) (p t) u ∂μ t) t
  minimum :
    let μ := fun t ↦ q.occupation.kernel (projIcc 0 q.duration q.duration_pos.le (t - q.startTime))
    ∀ᵐ t : ℝ, t ∈ Icc (q.startTime : ℝ) q.endTime → ∀ u,
      (∫ v, controlHamiltonian c L F ((t, q.path t), p t) v ∂μ t) ≤
        controlHamiltonian c L F ((t, q.path t), p t) u
  transversality :
    let m := fun t ↦ sInf (range (controlHamiltonian c L F ((t, q.path t), p t)))
    ∀ η ∈ DG.ker, m q.startTime * η.1.1 + p q.startTime η.1.2 -
      m q.endTime * η.2.1 - p q.endTime η.2.2 - c * dg η = 0
  nontrivial : ¬ (c = 0 ∧ ∀ t ∈ Icc (q.startTime : ℝ) q.endTime, p t = 0)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MetricSpace U] [BorelSpace U]
  [CompactSpace U] [Nonempty U] in
private theorem occupationPath_clamp_eq (q : FiniteRelaxedAdmissiblePair AtomCount P)
    (t : ℝ) (ht : t ∈ Icc (q.startTime : ℝ) q.endTime) :
    q.occupationPath (projIcc 0 q.duration q.duration_pos.le (t - q.startTime)) = q.path t := by
  have ht' : t - (q.startTime : ℝ) ∈ Icc 0 q.duration :=
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 q.startTime⟩
  rw [projIcc_of_mem q.duration_pos.le ht', q.occupationPath_apply]
  congr 1
  change (q.startTime : ℝ) + (t - q.startTime) = t
  ring

/-- An actual finite-atomic minimum satisfies the occupation PMP when the
regular endpoint chart lies in the permitted time window. A finite-atomic
representative for every occupation competitor preserves the cost comparison. -/
theorem exists_variableTimePMP_of_finiteRelaxedMinimum
    (hstate : P.stateDomain = univ) (hcontrol : P.controlGraph = univ)
    (hf : Continuous P.dynamics) (hl : Continuous P.runningCost)
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (hDF : Continuous (Function.uncurry DF)) (hDL : Continuous (Function.uncurry DL))
    (hf' : ∀ z u, HasFDerivAt (F · u) (DF z u) z)
    (hl' : ∀ z u, HasFDerivAt (L · u) (DL z u) z)
    (W : Set (ℝ × ℝ)) (hW : IsOpen W) (hWtime : W ⊆ Icc P.a P.b ×ˢ Icc P.a P.b)
    (G : Endpoints → M) (level : M)
    (hchart : ∀ z : Endpoints, (z.1.1, z.2.1) ∈ W →
      ((z.1.1, z.1.2, z.2.1, z.2.2) ∈ P.boundary ↔ G z = level))
    (q : FiniteRelaxedAdmissiblePair AtomCount P)
    (hmin : ∀ z : FiniteRelaxedAdmissiblePair AtomCount P, q.objective ≤ z.objective)
    (hwindow : ((q.startTime : ℝ), (q.endTime : ℝ)) ∈ W)
    (dg : Endpoints →L[ℝ] ℝ) (DG : Endpoints →L[ℝ] M)
    (hregular : Function.Surjective DG) :
    let e : Endpoints := ((q.startTime, q.path q.startTime), (q.endTime, q.path q.endTime))
    ContDiffAt ℝ 1 g e → ContDiffAt ℝ 1 G e →
    HasFDerivAt g dg e → HasFDerivAt G DG e →
    ∃ (c : ℝ) (p : ℝ → Dual), IsVariableTimeFiniteRelaxedPMP P q DF DL DG dg c p := by
  intro e hgc hGc hg' hG'
  let a : ℝ := q.startTime
  let d := q.duration
  let hd := q.duration_pos
  let x := q.occupationPath
  let ρ := (scaleRelaxedControl d hd).symm q.occupation
  have hρ : scaleRelaxedControl d hd ρ = q.occupation := Equiv.apply_symm_apply _ _
  have hx := q.occupation_admissible hf
  have he : ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))) = e := by
    simp [e, a, d, x, timeZero, timeEnd]
  have hw : (a, a + d) ∈ W := by simpa [a, d] using hwindow
  have hx' : IsVariableTimeRelaxedAdmissible (fun t x u ↦ P.dynamics (t, x, u))
      {z | G z = level} a d hd x (scaleRelaxedControl d hd ρ) := by
    rw [hρ]
    exact ⟨hx.1, (hchart _ hw).mp hx.2⟩
  have hf_c : Continuous (Function.uncurry F) :=
    hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hl_c : Continuous (Function.uncurry L) :=
    hl.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hopt (a' d' : ℝ) (hd' : 0 < d') (y : ControlTime d' →ᵇ E)
      (σ : RelaxedControl (ControlTime d') U (horizonProbability d' hd'))
      (hw' : (a', a' + d') ∈ W)
      (hy : IsVariableTimeRelaxedAdmissible (fun t x u ↦ P.dynamics (t, x, u))
        {z | G z = level} a' d' hd' y σ) :
      variableTimeCost (fun t x u ↦ P.runningCost (t, x, u)) (fun v w ↦ g (v, w))
          a d hd x (scaleRelaxedControl d hd ρ) ≤
        variableTimeCost (fun t x u ↦ P.runningCost (t, x, u)) (fun v w ↦ g (v, w))
          a' d' hd' y σ := by
    have ⟨ha', hb'⟩ := hWtime hw'
    obtain ⟨r, _, _, _, hr⟩ := exists_finiteRelaxedAdmissiblePair_of_variableTimeRelaxedAdmissible
      P hstate hcontrol hf hl hd' ha' hb' ⟨hy.1, (hchart _ hw').mpr hy.2⟩
    have hcostq : variableTimeCost (fun t x u ↦ P.runningCost (t, x, u))
        (fun v w ↦ g (v, w)) a d hd x q.occupation = q.objective := q.occupation_cost hl
    have hcostr : variableTimeCost (fun t x u ↦ P.runningCost (t, x, u))
        (fun v w ↦ g (v, w)) a' d' hd' y σ = r.objective := hr.symm
    rw [hρ, hcostq, hcostr]
    exact hmin r
  obtain ⟨c, p, hc, hp, hder, hcut, htan, hnt⟩ :=
    exists_variableTimeRelaxedPMP_on a d hd x ρ hf_c hDF hl_c hDL hf' hl' g G level dg DG
      (he.symm ▸ hgc) (he.symm ▸ hGc) (he.symm ▸ hg') (he.symm ▸ hG') hregular hx'
      W hW hw hopt
  obtain ⟨hp', hder', hcut', htan', hnt'⟩ :=
    variableTimeRelaxedPMP_reindex a d hd x ρ F DF L DL DG dg c p hp hder hcut htan hnt
  let p' (t : ℝ) := p ((t - a) / d)
  have hb : a + d = (q.endTime : ℝ) := q.start_add_duration
  have hX (t : ℝ) (ht : t ∈ Icc a (a + d)) :
      x (projIcc 0 d hd.le (t - a)) = q.path t := occupationPath_clamp_eq P q t (hb ▸ ht)
  refine ⟨c, p', hc, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [a, d, q.start_add_duration, p'] using hp'
  · filter_upwards [hder'] with t ht htI
    have htI' : t ∈ Icc a (a + d) := hb.symm ▸ htI
    simpa only [hρ, hX _ htI', p'] using ht htI'
  · filter_upwards [hcut'] with t ht htI
    have htI' : t ∈ Icc a (a + d) := hb.symm ▸ htI
    simpa only [hρ, hX _ htI', p'] using ht htI'
  · have hXa := hX a (left_mem_Icc.mpr (le_add_of_nonneg_right hd.le))
    have hXb := hX (a + d) (right_mem_Icc.mpr (le_add_of_nonneg_right hd.le))
    simp only [hXa, hXb] at htan'
    simpa only [p', hb] using htan'
  · simpa only [p', hb] using hnt'

/-- The compact-control Cesari construction supplies a variable-time Bolza
minimizer and its physical PMP. The regular endpoint chart and an interior
time window are required for minimizers in the compact state-time set. -/
theorem exists_relaxedMinimizer_variableTimePMP_of_weakCesariProperty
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
    (W : Set (ℝ × ℝ)) (hW : IsOpen W) (hWtime : W ⊆ Icc P.a P.b ×ˢ Icc P.a P.b)
    (G : Endpoints → M) (level : M)
    (hchart : ∀ z : Endpoints, (z.1.1, z.2.1) ∈ W →
      ((z.1.1, z.1.2, z.2.1, z.2.2) ∈ P.boundary ↔ G z = level))
    (dg : Endpoints → Endpoints →L[ℝ] ℝ) (DG : Endpoints → Endpoints →L[ℝ] M)
    (hqualification : ∀ z : FiniteRelaxedAdmissiblePair AtomCount P,
      (∀ t ∈ Icc (z.startTime : ℝ) z.endTime, (t, z.path t) ∈ R) →
      (∀ w : FiniteRelaxedAdmissiblePair AtomCount P, z.objective ≤ w.objective) →
      let e : Endpoints := ((z.startTime, z.path z.startTime), (z.endTime, z.path z.endTime))
      ((z.startTime : ℝ), (z.endTime : ℝ)) ∈ W ∧ Function.Surjective (DG e) ∧
        ContDiffAt ℝ 1 g e ∧ ContDiffAt ℝ 1 G e ∧
        HasFDerivAt g (dg e) e ∧ HasFDerivAt G (DG e) e) :
    ∃ z : FiniteRelaxedAdmissiblePair AtomCount P,
      (∀ t ∈ Icc (z.startTime : ℝ) z.endTime, (t, z.path t) ∈ R) ∧
      (∀ w : FiniteRelaxedAdmissiblePair AtomCount P, z.objective ≤ w.objective) ∧
      let e : Endpoints := ((z.startTime, z.path z.startTime), (z.endTime, z.path z.endTime))
      ∃ (c : ℝ) (p : ℝ → Dual), IsVariableTimeFiniteRelaxedPMP P z DF DL (DG e) (dg e) c p := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hN : Module.finrank ℝ E + 2 ≤ AtomCount := by
    rw [Module.finrank_prod, Module.finrank_self]
  obtain ⟨z, hzR, hzmin⟩ :=
    exists_relaxedMinimizer_of_weakCesariProperty_of_convexHull AtomCount hN P
      (by rw [hcontrol]; exact isClosed_univ) hf.continuousOn hl.continuousOn.lowerSemicontinuousOn
      β hβ (fun v _ ↦ hlower v) hB hBtime hg q hmin R hR (by rw [hstate]; exact subset_univ _)
      hRstate hAC hcesari
  obtain ⟨hwin, hreg, hgc, hGc, hgd, hGd⟩ := hqualification z hzR hzmin
  exact ⟨z, hzR, hzmin, exists_variableTimePMP_of_finiteRelaxedMinimum P hstate hcontrol hf hl
    DF DL hDF hDL hf' hl' W hW hWtime G level hchart z hzmin hwin _ _ hreg hgc hGc hgd hGd⟩

end OptimalControl

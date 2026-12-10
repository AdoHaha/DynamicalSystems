/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedClock
import DynamicalSystems.OptimalControl.ContinuousTime.CompactRelaxedPathConstraintPMP
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeFiniteRelaxed
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeMayerReduction
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeOccupationToAtoms

/-! Joint endpoint-time and path-constraint necessity in normalized clock coordinates. -/

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction Topology

namespace OptimalControl

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MeasurableSpace U] [MetricSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

local notation "Clock" => BolzaClockState E
local notation "N" => (Module.finrank ℝ (Clock × ℝ) + 1)

/-- Physical state projection, leaving both physical clock and duration free. -/
noncomputable def bolzaClockPhysicalState : Clock →L[ℝ] E :=
  (snd ℝ ℝ E).comp
    ((fst ℝ (ℝ × E) ℝ).comp (bolzaClockCoordinates (E := E)).toContinuousLinearMap)

/-- A physical Bolza minimizer also minimizes against arbitrary occupation
comparisons on its normalized clock interval. Realization by finite atoms
preserves the whole state-constrained path and the joint endpoint data. -/
theorem FiniteRelaxedAdmissiblePair.clockLift_optimal_amongOccupations
    {P : FiniteRelaxedBolzaData E U} (p : FiniteRelaxedAdmissiblePair N P)
    (hopt : ∀ z : FiniteRelaxedAdmissiblePair N P, p.objective ≤ z.objective)
    (hC : P.clockAugment.controlGraph = univ)
    (hf : Continuous P.clockAugment.dynamics) (hl : Continuous P.clockAugment.runningCost) :
    let Q := P.clockAugment
    let q := p.clockLift
    let T := q.duration
    ∀ (x : ControlTime T →ᵇ Clock)
      (σ : RelaxedControl (ControlTime T) U (horizonProbability T q.duration_pos)),
      (∀ s : ControlTime T, ((q.startTime : ℝ) + s, x s) ∈ Q.stateDomain) →
      IsVariableTimeRelaxedAdmissible (fun t z u ↦ Q.dynamics (t, z, u))
        {e | (e.1.1, e.1.2, e.2.1, e.2.2) ∈ Q.boundary} q.startTime T q.duration_pos x σ →
      q.objective ≤ variableTimeCost (fun t z u ↦ Q.runningCost (t, z, u))
        (fun v w ↦ Q.terminalCost (v.1, v.2, w.1, w.2)) q.startTime T q.duration_pos x σ := by
  intro Q q T x σ hstate hx
  obtain ⟨w, ha, hb, _, hcost⟩ :=
    exists_finiteRelaxedAdmissiblePair_of_variableTimeRelaxedAdmissible_of_state_mem
      Q hC hf hl q.duration_pos q.startTime.2 (q.start_add_duration ▸ q.endTime.2) hstate hx
  rw [← hcost]
  exact p.clockLift_optimal hopt w (Subtype.ext ha) (Subtype.ext (hb.trans q.start_add_duration))

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem eventually_clockTube {T a b : ℝ} (γ : C(ControlTime T, Clock))
    (start finish : ControlTime T) (W : Set (ℝ × ℝ)) (hW : IsOpen W)
    (hWγ : ((γ start).fst.fst, (γ finish).fst.fst) ∈ W)
    (hγ : ∀ s, 0 < (γ s).snd ∧ (γ s).fst.fst ∈ Ioo a b) :
    ∀ᶠ z : C(ControlTime T, Clock) in 𝓝 γ,
      (∀ s, 0 < (z s).snd ∧ (z s).fst.fst ∈ Icc a b) ∧
      ((z start).fst.fst, (z finish).fst.fst) ∈ W := by
  let e := (bolzaClockCoordinates (E := E)).toContinuousLinearMap
  let tm := (fst ℝ ℝ E).comp ((fst ℝ (ℝ × E) ℝ).comp e)
  let dur := (snd ℝ (ℝ × E) ℝ).comp e
  let K := {z : Clock | 0 < dur z} ∩ tm ⁻¹' Ioo a b
  have hK : IsOpen K :=
    (isOpen_lt continuous_const dur.continuous).inter (isOpen_Ioo.preimage tm.continuous)
  have hRange : range γ ⊆ K := by rintro x ⟨s, rfl⟩; exact hγ s
  obtain ⟨ε, hε, hεK⟩ := (isCompact_range γ.continuous).exists_cthickening_subset_open hK hRange
  have hPath : ∀ᶠ z : C(ControlTime T, Clock) in 𝓝 γ,
      ∀ s, 0 < (z s).snd ∧ (z s).fst.fst ∈ Icc a b := by
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨ε, hε, fun z hz s ↦ ?_⟩
    have hball : z s ∈ Metric.closedBall (γ s) ε :=
      Metric.mem_closedBall.mpr ((ContinuousMap.dist_apply_le_dist s).trans
        (Metric.mem_ball.mp hz).le)
    have h := hεK (Metric.closedBall_subset_cthickening (mem_range_self s) ε hball)
    exact ⟨h.1, Ioo_subset_Icc_self h.2⟩
  have hEnds : Continuous (fun z : C(ControlTime T, Clock) ↦ (tm (z start), tm (z finish))) :=
    (tm.continuous.comp (continuous_eval_const start)).prodMk
      (tm.continuous.comp (continuous_eval_const finish))
  exact hPath.and (hEnds.continuousAt.eventually (hW.mem_nhds hWγ))

omit [FiniteDimensional ℝ E] [MetricSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U] in
/-- Interior physical times and an open endpoint window yield a neighborhood of
normalized comparison paths with positive durations and clocks in the ambient
physical time interval. -/
theorem FiniteRelaxedAdmissiblePair.eventually_clockLift_timeWindow
    {P : FiniteRelaxedBolzaData E U} {m : ℕ} (p : FiniteRelaxedAdmissiblePair m P)
    (W : Set (ℝ × ℝ)) (hW : IsOpen W)
    (hWtimes : ((p.startTime : ℝ), (p.endTime : ℝ)) ∈ W)
    (haI : P.a < (p.startTime : ℝ)) (hbI : (p.endTime : ℝ) < P.b) :
    let q := p.clockLift
    let T := q.duration
    let γ := q.occupationPath.toContinuousMap
    let start := timeZero T q.duration_pos.le
    let finish := timeEnd T q.duration_pos.le
    ∀ᶠ z : C(ControlTime T, Clock) in 𝓝 γ,
      (∀ s, 0 < (z s).snd ∧ (z s).fst.fst ∈ Icc P.a P.b) ∧
      ((z start).fst.fst, (z finish).fst.fst) ∈ W := by
  intro q T γ start finish
  have hγclock (s : ControlTime T) :
      (γ s).fst.fst = (p.startTime : ℝ) + p.duration * s ∧ (γ s).snd = p.duration := by
    have h := p.clockLift_coordinates (s : ℝ)
    change (γ s).fst.fst = _ ∧ (γ s).snd = _
    have hh : γ s = p.clockLift.path s := by
      change q.path ((q.startTime : ℝ) + s) = _
      rw [show (q.startTime : ℝ) = 0 from rfl, zero_add]
    rw [hh]
    exact ⟨congrArg (fun z : ClockState E ↦ z.1.1) h, congrArg Prod.snd h⟩
  have hT : T = 1 := by
    unfold T
    rw [FiniteRelaxedAdmissiblePair.duration, show (q.endTime : ℝ) = 1 from rfl,
      show (q.startTime : ℝ) = 0 from rfl, sub_zero]
  have hWγ : ((γ start).fst.fst, (γ finish).fst.fst) ∈ W := by
    rw [(hγclock start).1, (hγclock finish).1]
    change ((p.startTime : ℝ) + p.duration * 0, (p.startTime : ℝ) + p.duration * T) ∈ W
    simpa only [hT, mul_zero, add_zero, mul_one, p.start_add_duration] using hWtimes
  have hnear := eventually_clockTube γ start finish W hW hWγ (a := P.a) (b := P.b) (by
    intro s
    rw [(hγclock s).1, (hγclock s).2]
    have hs : (s : ℝ) ≤ 1 := s.2.2.trans_eq hT
    refine ⟨p.duration_pos, haI.trans_le (le_add_of_nonneg_right ?_), ?_⟩
    · exact mul_nonneg p.duration_pos.le s.2.1
    · calc
        _ ≤ (p.startTime : ℝ) + p.duration * 1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hs p.duration_pos.le) _
        _ < P.b := by simpa only [mul_one, p.start_add_duration] using hbI)
  exact hnear

/-- The active-path clock PMP with a joint endpoint objective includes its initial
cost derivative in the initial clock and duration conditions. The terminal
costate and its endpoint jump encode terminal cost and path mass. -/
theorem exists_variableTimeActiveStatePMP_of_mayerMinimum_jointCost
    (P : FiniteRelaxedBolzaData E U) (p : FiniteRelaxedAdmissiblePair N P)
    (hopt : ∀ z : FiniteRelaxedAdmissiblePair N P, p.objective ≤ z.objective)
    (hC : P.controlGraph = univ) (hL : P.runningCost = 0)
    (W : Set (ℝ × ℝ))
    (hfree : ∀ a b y, (a, b) ∈ W → (a, p.path p.startTime, b, y) ∈ P.boundary)
    (g : Clock → ℝ) (hg : Continuous g) (Dg : Clock → Clock →L[ℝ] ℝ)
    (hDg : Continuous Dg) (hgd : ∀ z, HasFDerivAt g (Dg z) z)
    (hstate : ∀ z : Clock, (z.fst.fst, z.fst.snd) ∈ P.stateDomain ↔ g z ≤ 0)
    (J : Clock × Clock → ℝ) (J' : Clock × Clock →L[ℝ] ℝ)
    (hJval : ∀ (z₀ z₁ : Clock), z₀.fst.snd = p.path p.startTime → P.terminalCost
      (z₀.fst.fst, z₀.fst.snd, z₁.fst.fst, z₁.fst.snd) = J (z₀, z₁))
    (DF : Clock → U → Clock →L[ℝ] Clock)
    (hDF : Continuous (Function.uncurry DF)) :
    let Q := P.clockAugment
    let q := p.clockLift
    let F (z : Clock) (u : U) := Q.dynamics (0, z, u)
    let T := q.duration
    let γ := q.occupationPath.toContinuousMap
    let start := timeZero T q.duration_pos.le
    let finish := timeEnd T q.duration_pos.le
    Continuous (Function.uncurry F) →
    (∀ z u, HasFDerivAt (F · u) (DF z u) z) →
    HasFDerivAt J J' (γ start, γ finish) →
    IsOpen W → ((p.startTime : ℝ), (p.endTime : ℝ)) ∈ W →
    P.a < (p.startTime : ℝ) → (p.endTime : ℝ) < P.b →
    (let cl := projIcc 0 T q.duration_pos.le
     ∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T q.duration_pos))
       (w : (bolzaClockPhysicalState (E := E)).ker) (v : C(ControlTime T, Clock)),
       (∀ t : ControlTime T, v t = (w : Clock) + ∫ s in 0..(t : ℝ),
         relaxedPathField q.duration_pos DF q.occupation s (γ (cl s)) (v (cl s)) +
           (relaxedPathField q.duration_pos F σ s (γ (cl s)) -
             relaxedPathField q.duration_pos F q.occupation s (γ (cl s)))) ∧
       ∀ s : ControlTime T, g (γ s) = 0 → Dg (γ s) (v s) < 0) →
    ∃ (α : ℝ) (μ : Measure (ControlTime T)) (r : ℝ → Clock →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ s, g (γ s) ∂μ) = 0 ∧ μ {s | g (γ s) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint (ControlTime T) T q.duration_pos.le id (fun s ↦ Dg (γ s)) μ
        (fun s ↦ relaxedPathField q.duration_pos DF q.occupation s
          (γ (projIcc 0 T q.duration_pos.le s))) (α • J'.comp (inr ℝ Clock Clock)) r ∧
      Function.leftLim r 0 (bolzaClockPhysicalLift (1, 0)) +
        α * J' (bolzaClockPhysicalLift (1, 0), 0) = 0 ∧
      Function.leftLim r 0 (bolzaClockDurationLift 1) + α * J' (bolzaClockDurationLift 1, 0) = 0 ∧
      ∀ᵐ s ∂(horizonProbability T q.duration_pos).toMeasure, ∀ u,
        (∫ v, r s (F (γ s) v) ∂q.occupation.kernel s) ≤ r s (F (γ s) u) := by
  intro Q q F T γ start finish hF hDF' hJ hW hWtimes haI hbI hinward
  let project : Clock →L[ℝ] E := bolzaClockPhysicalState
  have hQF : Q.dynamics = fun z ↦ F z.2.1 z.2.2 := rfl
  have hQC : Q.controlGraph = univ := by ext; simp [Q, FiniteRelaxedBolzaData.clockAugment, hC]
  have hQL : Q.runningCost = 0 := by ext; simp [Q, FiniteRelaxedBolzaData.clockAugment, hL]
  have hf : Continuous Q.dynamics := hQF.symm ▸ hF.comp continuous_snd
  have hl : Continuous Q.runningCost := hQL.symm ▸ continuous_const
  have hγ₀ : γ start = q.path q.startTime := by simp [γ, start, timeZero]
  have hγ₁ : γ finish = q.path q.endTime := by simp [γ, finish, timeEnd, T]
  have hnear := p.eventually_clockLift_timeWindow W hW hWtimes haI hbI
  have hstart : project (γ start) = p.path p.startTime := by
    rw [hγ₀]
    change (bolzaClockCoordinates (p.clockLift.path 0)).1.2 = _
    rw [p.clockLift_coordinates]
    simp
  have href : IsRelaxedTrajectory q.duration_pos (fun _ ↦ F) (γ start)
      (BoundedContinuousFunction.mkOfCompact γ) q.occupation := by
    change IsRelaxedTrajectory q.duration_pos (fun _ ↦ F)
      (q.occupationPath start) q.occupationPath q.occupation
    exact (q.occupation_admissible hf).1
  let κ : C(ControlTime T, ControlTime T) := ContinuousMap.id _
  let readout (z : ControlTime T × Clock) := g z.2
  let Dreadout (z : ControlTime T × Clock) := Dg z.2
  have hfeas (s : ControlTime T) : readout (s, γ (κ s)) ≤ 0 := by
    have ht : (q.startTime : ℝ) + (s : ℝ) ∈ Icc (q.startTime : ℝ) q.endTime :=
      ⟨le_add_of_nonneg_right s.2.1,
        (add_le_add_right s.2.2 _).trans_eq q.start_add_duration⟩
    exact (hstate _).mp (q.state_mem _ ht).2.1
  have hobj (w : FiniteRelaxedAdmissiblePair N Q)
      (hw : project (w.path w.startTime) = p.path p.startTime) :
      w.objective = J (w.path w.startTime, w.path w.endTime) := by
    unfold FiniteRelaxedAdmissiblePair.objective
    have hcost (s : ℝ) : w.cost s = 0 := by
      simp [FiniteRelaxedAdmissiblePair.cost, finiteRelaxedRunningCost, hQL]
    simp only [hcost, integral_zero, add_zero]
    change P.terminalCost ((w.path w.startTime).fst.fst, project (w.path w.startTime),
      (w.path w.endTime).fst.fst, (w.path w.endTime).fst.snd) =
        J (w.path w.startTime, w.path w.endTime)
    exact hJval _ _ hw
  have hcomparison : ∀ᶠ z : C(ControlTime T, Clock) in 𝓝 γ, (∀ s, readout (s, z (κ s)) ≤ 0) →
      (∃ σ, IsRelaxedTrajectory q.duration_pos (fun _ ↦ F) (z start)
        (BoundedContinuousFunction.mkOfCompact z) σ ∧ z start - γ start ∈ project.ker) →
      J (γ start, γ finish) ≤ J (z start, z finish) := by
    filter_upwards [hnear] with z hz hFeas ⟨σ, hσ, hAffine⟩
    let zB := BoundedContinuousFunction.mkOfCompact z
    have hs : project (z start) = p.path p.startTime := by
      change project (z start - γ start) = 0 at hAffine
      rwa [map_sub, sub_eq_zero, hstart] at hAffine
    have hqAd : IsVariableTimeRelaxedAdmissible (fun t x u ↦ Q.dynamics (t, x, u))
        {e | (e.1.1, e.1.2, e.2.1, e.2.2) ∈ Q.boundary}
        q.startTime T q.duration_pos zB σ := by
      refine ⟨?_, ?_⟩
      · change IsRelaxedTrajectory q.duration_pos (fun _ ↦ F) (z start) zB σ
        exact hσ
      · change ((z start).fst.fst, project (z start), (z finish).fst.fst,
          (z finish).fst.snd) ∈ P.boundary
        rw [hs]
        exact hfree _ _ _ hz.2
    obtain ⟨w, hw₀, hw₁, hwpath, _⟩ :=
      exists_finiteRelaxedAdmissiblePair_of_variableTimeRelaxedAdmissible_of_state_mem
        Q hQC hf hl q.duration_pos q.startTime.2 (q.start_add_duration ▸ q.endTime.2)
        (fun s ↦ ⟨(hz.1 s).1, (hstate _).mpr (hFeas s), (hz.1 s).2⟩) hqAd
    have hws : w.startTime = q.startTime := Subtype.ext hw₀
    have hwe : w.endTime = q.endTime := Subtype.ext (hw₁.trans q.start_add_duration)
    have hpath₀ : w.path w.startTime = z start := by
      rw [hwpath, hw₀]
      change zB (projIcc 0 T q.duration_pos.le ((q.startTime : ℝ) - q.startTime)) = z start
      rw [sub_self, projIcc_of_mem q.duration_pos.le (left_mem_Icc.mpr q.duration_pos.le)]
      rfl
    have hpath₁ : w.path w.endTime = z finish := by
      rw [hwpath, hw₁]
      change zB (projIcc 0 T q.duration_pos.le ((q.startTime : ℝ) + T - q.startTime)) = z finish
      rw [add_sub_cancel_left, projIcc_of_mem q.duration_pos.le
        (right_mem_Icc.mpr q.duration_pos.le)]
      rfl
    have h := p.clockLift_optimal hopt w hws hwe
    rw [hobj q (hγ₀ ▸ hstart), hobj w (hpath₀.symm ▸ hs), hpath₀, hpath₁, ← hγ₀, ← hγ₁] at h
    exact h
  obtain ⟨α, μ, r, hα, hμ, hcomp, hsupp, hr, hinit, hmin⟩ :=
    exists_normal_compactRelaxedPathConstraintPMP_jointCost q.duration_pos project.ker
      hF hDF hDF' γ q.occupation href κ readout (hg.comp continuous_snd) Dreadout
      (hDg.comp continuous_snd) (fun _ z ↦ hgd z) J J' hJ hfeas hcomparison hinward
  exact ⟨α, μ, r, hα, hμ, hcomp, hsupp, hr, hinit _ rfl, hinit _ rfl, hmin⟩

/-- A compact-control Mayer minimum with free physical endpoint times, fixed initial
physical state, and an active path inequality has a normalized clock PMP. The
initial clock and duration directions have zero left-limit costate. The terminal
costate equals the derivative of the physical terminal cost, with endpoint path
mass accounted for by the adjoint jump. -/
theorem exists_variableTimeActiveStatePMP_of_mayerMinimum
    (P : FiniteRelaxedBolzaData E U) (p : FiniteRelaxedAdmissiblePair N P)
    (hopt : ∀ z : FiniteRelaxedAdmissiblePair N P, p.objective ≤ z.objective)
    (hC : P.controlGraph = univ) (hL : P.runningCost = 0)
    (W : Set (ℝ × ℝ))
    (hfree : ∀ a b y, (a, b) ∈ W → (a, p.path p.startTime, b, y) ∈ P.boundary)
    (g : Clock → ℝ) (hg : Continuous g) (Dg : Clock → Clock →L[ℝ] ℝ)
    (hDg : Continuous Dg) (hgd : ∀ z, HasFDerivAt g (Dg z) z)
    (hstate : ∀ z : Clock, (z.fst.fst, z.fst.snd) ∈ P.stateDomain ↔ g z ≤ 0)
    (J : Clock → ℝ) (J' : Clock →L[ℝ] ℝ)
    (hJval : ∀ a (z : Clock), P.terminalCost
      (a, p.path p.startTime, z.fst.fst, z.fst.snd) = J z)
    (DF : Clock → U → Clock →L[ℝ] Clock)
    (hDF : Continuous (Function.uncurry DF)) :
    let Q := P.clockAugment
    let q := p.clockLift
    let F (z : Clock) (u : U) := Q.dynamics (0, z, u)
    let T := q.duration
    let γ := q.occupationPath.toContinuousMap
    let finish := timeEnd T q.duration_pos.le
    Continuous (Function.uncurry F) →
    (∀ z u, HasFDerivAt (F · u) (DF z u) z) →
    HasFDerivAt J J' (γ finish) →
    IsOpen W → ((p.startTime : ℝ), (p.endTime : ℝ)) ∈ W →
    P.a < (p.startTime : ℝ) → (p.endTime : ℝ) < P.b →
    (let cl := projIcc 0 T q.duration_pos.le
     ∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T q.duration_pos))
       (w : (bolzaClockPhysicalState (E := E)).ker) (v : C(ControlTime T, Clock)),
       (∀ t : ControlTime T, v t = (w : Clock) + ∫ s in 0..(t : ℝ),
         relaxedPathField q.duration_pos DF q.occupation s (γ (cl s)) (v (cl s)) +
           (relaxedPathField q.duration_pos F σ s (γ (cl s)) -
             relaxedPathField q.duration_pos F q.occupation s (γ (cl s)))) ∧
       ∀ s : ControlTime T, g (γ s) = 0 → Dg (γ s) (v s) < 0) →
    ∃ (α : ℝ) (μ : Measure (ControlTime T)) (r : ℝ → Clock →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ s, g (γ s) ∂μ) = 0 ∧ μ {s | g (γ s) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint (ControlTime T) T q.duration_pos.le id (fun s ↦ Dg (γ s)) μ
        (fun s ↦ relaxedPathField q.duration_pos DF q.occupation s
          (γ (projIcc 0 T q.duration_pos.le s))) (α • J') r ∧
      Function.leftLim r 0 (bolzaClockPhysicalLift (1, 0)) = 0 ∧
      Function.leftLim r 0 (bolzaClockDurationLift 1) = 0 ∧
      ∀ᵐ s ∂(horizonProbability T q.duration_pos).toMeasure, ∀ u,
        (∫ v, r s (F (γ s) v) ∂q.occupation.kernel s) ≤ r s (F (γ s) u) := by
  intro Q q F T γ finish hF hDF' hJ hW hWtimes haI hbI hinward
  let start := timeZero T q.duration_pos.le
  let snd := ContinuousLinearMap.snd ℝ Clock Clock
  have hJD : HasFDerivAt (fun z : Clock × Clock ↦ J z.2) (J'.comp snd) (γ start, γ finish) :=
    hJ.comp (γ start, γ finish) snd.hasFDerivAt
  obtain ⟨α, μ, r, hα, hμ, hcomp, hsupp, hr, hclock, hdur, hmin⟩ :=
    exists_variableTimeActiveStatePMP_of_mayerMinimum_jointCost P p hopt hC hL W hfree
      g hg Dg hDg hgd hstate (fun z ↦ J z.2) (J'.comp snd)
      (fun z₀ z₁ hz ↦ by rw [hz]; exact hJval z₀.fst.fst z₁) DF hDF
      hF hDF' hJD hW hWtimes haI hbI hinward
  have hterm : (J'.comp snd).comp (inr ℝ Clock Clock) = J' := by ext x; rfl
  rw [hterm] at hr
  exact ⟨α, μ, r, hα, hμ, hcomp, hsupp, hr, by simpa [snd] using hclock,
    by simpa [snd] using hdur, hmin⟩

section Bolza

local notation "CostClock" => BolzaClockState (BolzaMayerState E)
local notation "Atoms" => (Module.finrank ℝ (CostClock × ℝ) + 1)

/-- Free-time active-state necessity for an actual Bolza minimum. Accumulating
the running cost preserves all feasible comparisons, including those with
different endpoint times, and the joint endpoint cost is kept in the adjoint
conditions. The costate here acts on the clock, the physical state, the
accumulated cost, and duration. -/
theorem exists_variableTimeActiveStatePMP_of_bolzaMinimum
    (P : FiniteRelaxedBolzaData E U) (p : FiniteRelaxedAdmissiblePair Atoms P)
    (hopt : ∀ z : FiniteRelaxedAdmissiblePair Atoms P, p.objective ≤ z.objective)
    (hC : P.controlGraph = univ) (W : Set (ℝ × ℝ))
    (hfree : ∀ a b y, (a, b) ∈ W → (a, p.path p.startTime, b, y) ∈ P.boundary)
    (g : CostClock → ℝ) (hg : Continuous g) (Dg : CostClock → CostClock →L[ℝ] ℝ)
    (hDg : Continuous Dg) (hgd : ∀ z, HasFDerivAt g (Dg z) z)
    (hstate : ∀ z : CostClock, (z.fst.fst, z.fst.snd.fst) ∈ P.stateDomain ↔ g z ≤ 0)
    (DJ : CostClock × CostClock →L[ℝ] ℝ)
    (DF : CostClock → U → CostClock →L[ℝ] CostClock)
    (hDF : Continuous (Function.uncurry DF)) :
    let Q := P.asMayer.clockAugment
    let q := p.asMayerLift.clockLift
    let F (z : CostClock) (u : U) := Q.dynamics (0, z, u)
    let T := q.duration
    let γ := q.occupationPath.toContinuousMap
    let start := timeZero T q.duration_pos.le
    let finish := timeEnd T q.duration_pos.le
    let J (z : CostClock × CostClock) := Q.terminalCost (0, z.1, 1, z.2)
    Continuous (Function.uncurry F) →
    (∀ z u, HasFDerivAt (F · u) (DF z u) z) →
    HasFDerivAt J DJ (γ start, γ finish) →
    IsOpen W → ((p.startTime : ℝ), (p.endTime : ℝ)) ∈ W →
    P.a < (p.startTime : ℝ) → (p.endTime : ℝ) < P.b →
    (let cl := projIcc 0 T q.duration_pos.le
     ∃ (σ : RelaxedControl (ControlTime T) U (horizonProbability T q.duration_pos))
       (w : (bolzaClockPhysicalState (E := BolzaMayerState E)).ker)
       (v : C(ControlTime T, CostClock)),
       (∀ t : ControlTime T, v t = (w : CostClock) + ∫ s in 0..(t : ℝ),
         relaxedPathField q.duration_pos DF q.occupation s (γ (cl s)) (v (cl s)) +
           (relaxedPathField q.duration_pos F σ s (γ (cl s)) -
             relaxedPathField q.duration_pos F q.occupation s (γ (cl s)))) ∧
       ∀ s : ControlTime T, g (γ s) = 0 → Dg (γ s) (v s) < 0) →
    ∃ (α : ℝ) (μ : Measure (ControlTime T)) (r : ℝ → CostClock →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ s, g (γ s) ∂μ) = 0 ∧ μ {s | g (γ s) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint (ControlTime T) T q.duration_pos.le id (fun s ↦ Dg (γ s)) μ
        (fun s ↦ relaxedPathField q.duration_pos DF q.occupation s
          (γ (projIcc 0 T q.duration_pos.le s))) (α • DJ.comp (inr ℝ CostClock CostClock)) r ∧
      Function.leftLim r 0 (bolzaClockPhysicalLift (1, 0)) +
        α * DJ (bolzaClockPhysicalLift (1, 0), 0) = 0 ∧
      Function.leftLim r 0 (bolzaClockDurationLift 1) + α * DJ (bolzaClockDurationLift 1, 0) = 0 ∧
      ∀ᵐ s ∂(horizonProbability T q.duration_pos).toMeasure, ∀ u,
        (∫ v, r s (F (γ s) v) ∂q.occupation.kernel s) ≤ r s (F (γ s) u) := by
  intro Q q F T γ start finish J hF hDF' hJ hW hWtimes haI hbI hinward
  let m := p.asMayerLift
  have hlo : m.path m.startTime = WithLp.toLp 2 (p.path p.startTime, (0 : ℝ)) := by
    change p.mayerReference (projIcc _ _ p.time_lt.le p.startTime) = _
    rw [projIcc_of_mem p.time_lt.le (left_mem_Icc.mpr p.time_lt.le)]
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).injective
    apply Prod.ext
    · rfl
    · change (p.mayerReference ⟨p.startTime, left_mem_Icc.mpr p.time_lt.le⟩).snd = 0
      simp
  have hfree' (a b : ℝ) (y : BolzaMayerState E) (hw : (a, b) ∈ W) :
      (a, m.path m.startTime, b, y) ∈ P.asMayer.boundary := by
    rw [hlo]
    exact ⟨hfree a b y.fst hw, rfl⟩
  have hC' : P.asMayer.controlGraph = univ := by ext; simp [FiniteRelaxedBolzaData.asMayer, hC]
  exact exists_variableTimeActiveStatePMP_of_mayerMinimum_jointCost
    P.asMayer m (p.asMayerLift_optimal hopt) hC' rfl W hfree' g hg Dg hDg hgd hstate
    J DJ (fun _ _ _ ↦ rfl) DF hDF hF hDF' hJ hW hWtimes haI hbI hinward

end Bolza

end OptimalControl

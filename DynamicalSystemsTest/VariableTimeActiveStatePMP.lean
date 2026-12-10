/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeActiveStatePMP
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! A genuinely moving free-time Mayer minimizer hits a state upper bound. -/

open Set Filter MeasureTheory OptimalControl ContinuousLinearMap
open scoped Topology Interval

namespace DynamicalSystemsTest.VariableTimeActiveStatePMP

private abbrev U := Icc (0 : ℝ) 0
private abbrev Clock := BolzaClockState ℝ
private noncomputable abbrev N := Module.finrank ℝ (Clock × ℝ) + 1

local instance : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
local instance : Nonempty U := ⟨⟨0, le_rfl, le_rfl⟩⟩

private def fixture : FiniteRelaxedBolzaData ℝ U where
  a := 0
  b := 4
  time_order := by norm_num
  stateDomain := {z | z.2 ≤ 2}
  controlGraph := univ
  dynamics := fun _ ↦ 1
  runningCost := fun _ ↦ 0
  boundary := {z | z.2.1 = 0}
  terminalCost := fun z ↦ (z.2.2.1 - 3) ^ 2 - z.2.2.2

private def first : Fin N := ⟨0, Nat.succ_pos _⟩
private noncomputable def controls : FiniteRelaxedControl N U :=
  (fun i ↦ if i = first then 1 else 0, fun _ ↦ ⟨0, le_rfl, le_rfl⟩)

private theorem controls_sum : ∑ i, controls.1 i = 1 := by
  classical
  simp [controls, Finset.sum_ite_eq']

private theorem velocity_one (t x : ℝ) :
    finiteRelaxedVelocity N fixture.dynamics (t, x, controls) = 1 := by
  simpa [finiteRelaxedVelocity, fixture] using controls_sum

private noncomputable def ref : FiniteRelaxedAdmissiblePair N fixture where
  startTime := ⟨1, by norm_num [fixture]⟩
  endTime := ⟨3, by norm_num [fixture]⟩
  time_lt := by norm_num
  path := fun t ↦ t - 1
  control := fun _ ↦ controls
  measurable_control := measurable_const
  continuous_path := (continuous_id.sub continuous_const).continuousOn
  state_mem := by
    intro t ht
    have hb : t ≤ 3 := ht.2
    change t - 1 ≤ 2
    linarith
  graph_mem := Eventually.of_forall fun _ ↦
    ⟨fun i ↦ by simp [controls, apply_ite], controls_sum, fun _ ↦ mem_univ _⟩
  velocity_integrable := by simp [velocity_one]
  cost_integrable := by simp [finiteRelaxedRunningCost, fixture]
  integral_law := by
    intro s _ t _ hst
    simp only [velocity_one, setIntegral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
    ring
  boundary_mem := by norm_num [fixture]

private theorem objective_formula (q : FiniteRelaxedAdmissiblePair N fixture) :
    q.objective = ((q.endTime : ℝ) - 3) ^ 2 - q.path q.endTime := by
  simp [FiniteRelaxedAdmissiblePair.objective, FiniteRelaxedAdmissiblePair.cost,
    FiniteRelaxedAdmissiblePair.endpointData, finiteRelaxedRunningCost, fixture]

private theorem ref_optimal (q : FiniteRelaxedAdmissiblePair N fixture) :
    ref.objective ≤ q.objective := by
  rw [objective_formula, objective_formula]
  have he : q.path q.endTime ≤ 2 := q.state_mem _ (right_mem_Icc.mpr q.time_lt.le)
  change ((3 : ℝ) - 3) ^ 2 - (3 - 1) ≤ _
  linarith [sq_nonneg ((q.endTime : ℝ) - 3)]

private noncomputable def q := ref.clockLift
private noncomputable def γ := q.occupationPath.toContinuousMap
private noncomputable def finish := timeEnd q.duration q.duration_pos.le
private def window : Set (ℝ × ℝ) := {z | z.1 < z.2}

private noncomputable def clockRead : Clock →L[ℝ] ℝ :=
  (fst ℝ ℝ ℝ).comp ((fst ℝ (ℝ × ℝ) ℝ).comp bolzaClockCoordinates.toContinuousLinearMap)
private noncomputable def durationRead : Clock →L[ℝ] ℝ :=
  (snd ℝ (ℝ × ℝ) ℝ).comp bolzaClockCoordinates.toContinuousLinearMap
private noncomputable def fieldDir : Clock := bolzaClockPhysicalLift (1, 1)
private noncomputable def F (z : Clock) (u : U) : Clock := fixture.clockAugment.dynamics (0, z, u)
private noncomputable def F' : Clock →L[ℝ] Clock := durationRead.smulRight fieldDir
private noncomputable def readout (z : Clock) : ℝ := bolzaClockPhysicalState z - 2
private noncomputable def terminal (z : Clock) : ℝ :=
  (clockRead z - 3) ^ 2 - bolzaClockPhysicalState z

private theorem fieldDir_coordinates : bolzaClockCoordinates fieldDir = ((1, 1), 0) := by
  unfold fieldDir bolzaClockPhysicalLift
  exact bolzaClockCoordinates.apply_symm_apply _

private theorem F_eq (z : Clock) (u : U) : F z u = F' z := by
  apply (bolzaClockCoordinates (E := ℝ)).injective
  change bolzaClockCoordinates (bolzaClockCoordinates.symm ((z.snd, z.snd * 1), 0)) =
    bolzaClockCoordinates (z.snd • fieldDir)
  rw [map_smul, fieldDir_coordinates, (bolzaClockCoordinates (E := ℝ)).apply_symm_apply]
  simp

private theorem γ_coordinates (s : ControlTime q.duration) :
    bolzaClockCoordinates (γ s) = ((1 + 2 * (s : ℝ), 2 * (s : ℝ)), 2) := by
  change bolzaClockCoordinates (q.occupationPath s) = _
  rw [q.occupationPath_apply]
  have hs : (q.startTime : ℝ) = 0 := rfl
  change bolzaClockCoordinates (ref.clockLift.path (q.startTime + s)) = _
  rw [hs, zero_add, ref.clockLift_coordinates]
  change ((1 + (3 - 1) * (s : ℝ), 1 + (3 - 1) * (s : ℝ) - 1), 3 - 1) = _
  norm_num

private theorem ref_duration : q.duration = 1 := by
  change (1 : ℝ) - 0 = 1
  norm_num

private theorem clock_finish : clockRead (γ finish) = 3 := by
  have h := congrArg (fun z : ClockState ℝ ↦ z.1.1) (γ_coordinates finish)
  change clockRead (γ finish) = 1 + 2 * (finish : ℝ) at h
  rw [h, show (finish : ℝ) = q.duration from rfl, ref_duration]
  norm_num

private theorem terminal_hasDeriv :
    HasFDerivAt terminal (-bolzaClockPhysicalState (E := ℝ)) (γ finish) := by
  have hh := ((clockRead.hasFDerivAt (x := γ finish)).sub_const (3 : ℝ)).pow 2
  have hd := hh.sub (bolzaClockPhysicalState.hasFDerivAt (x := γ finish))
  change HasFDerivAt ((fun x : Clock ↦ (clockRead x - 3) ^ 2) -
    (bolzaClockPhysicalState (E := ℝ) : Clock → ℝ)) (-bolzaClockPhysicalState) (γ finish)
  simpa [clock_finish] using hd

private noncomputable def inwardBase : Clock := bolzaClockDurationLift (-1)
private noncomputable def inward : C(ControlTime q.duration, Clock) :=
  ⟨fun s ↦ inwardBase - (s : ℝ) • fieldDir, continuous_const.sub
    (continuous_subtype_val.smul continuous_const)⟩

private theorem inwardBase_coordinates : bolzaClockCoordinates inwardBase = ((0, 0), -1) := by
  unfold inwardBase bolzaClockDurationLift
  exact bolzaClockCoordinates.apply_symm_apply _

private theorem inward_duration (s : ControlTime q.duration) : durationRead (inward s) = -1 := by
  change (bolzaClockCoordinates (inwardBase - (s : ℝ) • fieldDir)).2 = -1
  rw [map_sub, map_smul, inwardBase_coordinates, fieldDir_coordinates]
  simp

private theorem inward_state (s : ControlTime q.duration) :
    bolzaClockPhysicalState (inward s) = -(s : ℝ) := by
  change (bolzaClockCoordinates (inwardBase - (s : ℝ) • fieldDir)).1.2 = _
  rw [map_sub, map_smul, inwardBase_coordinates, fieldDir_coordinates]
  simp

private theorem path_mass_eq_cost {α : ℝ} {μ : Measure (ControlTime q.duration)}
    {r : ℝ → Clock →L[ℝ] ℝ} [_hFinite : IsFiniteMeasure μ]
    (hout : μ ({finish}ᶜ) = 0)
    (hr : IsPathMeasureAdjoint (ControlTime q.duration) q.duration q.duration_pos.le id
      (fun _ ↦ bolzaClockPhysicalState) μ (fun _ ↦ F')
      (α • (-bolzaClockPhysicalState)) r)
    (hdur : Function.leftLim r 0 (bolzaClockDurationLift 1) = 0) : μ.real univ = α := by
  let d : Clock := bolzaClockDurationLift 1
  let eval (v : Clock) : (Clock →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hd : bolzaClockCoordinates d = ((0, 0), 1) :=
    (bolzaClockCoordinates (E := ℝ)).apply_symm_apply _
  have hxD : bolzaClockPhysicalState d = 0 := congrArg (fun z : ClockState ℝ ↦ z.1.2) hd
  have hxF : bolzaClockPhysicalState fieldDir = 1 :=
    congrArg (fun z : ClockState ℝ ↦ z.1.2) fieldDir_coordinates
  have hFD : F' d = fieldDir := by
    change (bolzaClockCoordinates d).2 • fieldDir = fieldDir
    rw [hd]; exact one_smul _ _
  have hFF : F' fieldDir = 0 := by
    change (bolzaClockCoordinates fieldDir).2 • fieldDir = 0
    rw [fieldDir_coordinates]; exact zero_smul _ _
  have hq : ∀ᵐ s ∂μ, s = finish := ae_iff.mpr hout
  have hfinish : (finish : ℝ) = q.duration := rfl
  have hzero : (μ.restrict {s | ((id s : ControlTime q.duration) : ℝ) = 0}) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    refine measure_mono_null ?_ hout
    intro s hs he
    change s = finish at he
    change (s : ℝ) = 0 at hs
    exact q.duration_pos.ne' (by simpa only [he, hfinish] using hs)
  have hrInit : r 0 d = 0 := by
    have hj := hr.jump 0
    rw [hzero, integral_zero_measure, neg_zero, sub_eq_zero] at hj
    exact (congrArg (fun w : Clock →L[ℝ] ℝ ↦ w d) hj).trans hdur
  have hI : IntervalIntegrable (fun s ↦ (r s).comp F') volume 0 q.duration := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le q.duration_pos.le).2
    exact ((compL ℝ Clock Clock ℝ).flip F').integrable_comp hr.integrable
  have hEval {a : ℝ} (ha : a ∈ Icc 0 q.duration) (v : Clock) :
      (∫ s in a..q.duration, (r s).comp F') v = ∫ s in a..q.duration, r s (F' v) := by
    have hi := hI.mono_set (show uIcc a q.duration ⊆ uIcc 0 q.duration by
      rw [uIcc_of_le ha.2, uIcc_of_le q.duration_pos.le]
      exact Icc_subset_Icc_left ha.1)
    exact ((eval v).intervalIntegral_comp_comm hi).symm
  have hfield (t : ℝ) (ht : t ∈ Ico 0 q.duration) : r t fieldDir = μ.real univ - α := by
    have hm : μ.restrict {s | t < ((id s : ControlTime q.duration) : ℝ) ∧
        ((id s : ControlTime q.duration) : ℝ) ≤ q.duration} = μ := by
      exact Measure.restrict_eq_self_of_ae_mem (hq.mono fun s hs ↦
        by subst s; exact ⟨ht.2, le_rfl⟩)
    have he := hr.increment t q.duration ht.1 ht.2.le le_rfl
    rw [hr.terminal_eq, hm, integral_const] at he
    have hh := congrArg (fun w : Clock →L[ℝ] ℝ ↦ w fieldDir) he
    simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul, hxF, mul_one,
      hEval ⟨ht.1, ht.2.le⟩, hFF, map_zero, intervalIntegral.integral_zero, neg_zero,
      zero_sub] at hh
    linarith
  have he := hr.increment 0 q.duration le_rfl q.duration_pos.le le_rfl
  rw [hr.terminal_eq, integral_const] at he
  have hh := congrArg (fun w : Clock →L[ℝ] ℝ ↦ w d) he
  simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul, hxD, mul_zero, neg_zero,
    hrInit, hEval (left_mem_Icc.mpr q.duration_pos.le), hFD, sub_zero] at hh
  have hf : (∫ s in 0..q.duration, r s fieldDir) =
      ∫ _s in 0..q.duration, (μ.real univ - α) := by
    rw [intervalIntegral.integral_of_le q.duration_pos.le,
      intervalIntegral.integral_of_le q.duration_pos.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hfield s ⟨hs.1.le, hs.2⟩
  rw [hf, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
  have hz : q.duration * (μ.real univ - α) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left q.duration_pos.ne')

/-- The nonzero-start, non-unit-duration minimum gives a normal path adjoint, with
both free initial clock traces zero and mass equal to the cost multiplier at the terminal bound. -/
theorem free_time_active_state_has_clock_adjoint :
    ∃ (α : ℝ) (μ : Measure (ControlTime q.duration)) (r : ℝ → Clock →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ μ.real univ = α ∧ μ ({finish}ᶜ) = 0 ∧
      IsPathMeasureAdjoint (ControlTime q.duration) q.duration q.duration_pos.le id
        (fun _ ↦ bolzaClockPhysicalState) μ (fun _ ↦ F')
        (α • (-bolzaClockPhysicalState)) r ∧
      Function.leftLim r 0 (bolzaClockPhysicalLift (1, 0)) = 0 ∧
      Function.leftLim r 0 (bolzaClockDurationLift 1) = 0 ∧
      r q.duration (bolzaClockPhysicalLift (0, 1)) = -α := by
  let df (_ : Clock) (_ : U) := F'
  have hF : Continuous (Function.uncurry F) := by
    have h : Function.uncurry F = fun z : Clock × U ↦ F' z.1 :=
      funext fun z ↦ F_eq z.1 z.2
    rw [h]
    exact F'.continuous.comp continuous_fst
  have hFD (z : Clock) (u : U) : HasFDerivAt (F · u) (df z u) z := by
    simpa only [F_eq] using F'.hasFDerivAt (x := z)
  have hfree (a b y : ℝ) (_ : (a, b) ∈ window) :
      (a, ref.path ref.startTime, b, y) ∈ fixture.boundary := by
    change (1 : ℝ) - 1 = 0
    norm_num
  have hstate (z : Clock) : (z.fst.fst, z.fst.snd) ∈ fixture.stateDomain ↔ readout z ≤ 0 := by
    change z.fst.snd ≤ 2 ↔ z.fst.snd - 2 ≤ 0
    exact sub_nonpos.symm
  have hJval (a : ℝ) (z : Clock) :
      fixture.terminalCost (a, ref.path ref.startTime, z.fst.fst, z.fst.snd) = terminal z := rfl
  have hD (s : ℝ) (z : Clock) :
      relaxedPathField q.duration_pos df q.occupation s z = F' := by
    simp [relaxedPathField, df, Measure.real]
  have hw : inwardBase ∈ (bolzaClockPhysicalState (E := ℝ)).ker := by
    change (bolzaClockCoordinates inwardBase).1.2 = 0
    rw [inwardBase_coordinates]
  let w : (bolzaClockPhysicalState (E := ℝ)).ker := ⟨inwardBase, hw⟩
  have hlinear (t : ControlTime q.duration) : inward t = (w : Clock) + ∫ s in 0..(t : ℝ),
      relaxedPathField q.duration_pos df q.occupation s
          (γ (projIcc 0 q.duration q.duration_pos.le s))
          (inward (projIcc 0 q.duration q.duration_pos.le s)) +
        (relaxedPathField q.duration_pos F q.occupation s
          (γ (projIcc 0 q.duration q.duration_pos.le s)) -
          relaxedPathField q.duration_pos F q.occupation s
            (γ (projIcc 0 q.duration q.duration_pos.le s))) := by
    simp only [sub_self, add_zero, hD]
    have he (z : ControlTime q.duration) : F' (inward z) = -fieldDir := by
      change durationRead (inward z) • fieldDir = -fieldDir
      rw [inward_duration, neg_one_smul]
    simp_rw [he]
    rw [intervalIntegral.integral_const, sub_zero, smul_neg]
    rfl
  have hactive (s : ControlTime q.duration) (hs : readout (γ s) = 0) : s = finish := by
    change (bolzaClockCoordinates (γ s)).1.2 - 2 = 0 at hs
    rw [γ_coordinates] at hs
    apply Subtype.ext
    have hfinish : (finish : ℝ) = 1 := ref_duration
    rw [hfinish]
    change 2 * (s : ℝ) - 2 = 0 at hs
    linarith
  have hinward (s : ControlTime q.duration) (_ : readout (γ s) = 0) :
      bolzaClockPhysicalState (inward s) < 0 := by
    rw [inward_state, hactive s ‹readout (γ s) = 0›]
    change -(q.duration) < 0
    exact neg_neg_of_pos q.duration_pos
  obtain ⟨α, μ, r, hα, hμ, _, hsupp, hAdj, htime, hdur, _⟩ :=
    exists_variableTimeActiveStatePMP_of_mayerMinimum fixture ref ref_optimal rfl rfl window hfree
      readout ((bolzaClockPhysicalState (E := ℝ)).continuous.sub continuous_const)
      (fun _ ↦ bolzaClockPhysicalState) continuous_const
      (fun _ ↦ (bolzaClockPhysicalState (E := ℝ)).hasFDerivAt.sub_const 2) hstate
      terminal (-bolzaClockPhysicalState) hJval df continuous_const
      hF hFD terminal_hasDeriv (isOpen_lt continuous_fst continuous_snd)
      (by change (1 : ℝ) < 3; norm_num) (by norm_num [fixture, ref]) (by norm_num [fixture, ref])
      ⟨q.occupation, w, inward, hlinear, hinward⟩
  have hout : μ ({finish}ᶜ) = 0 := by
    refine le_antisymm ?_ bot_le
    rw [← hsupp]
    apply measure_mono
    intro s hs hp
    exact hs (hactive s hp)
  have hAdj' : IsPathMeasureAdjoint (ControlTime q.duration) q.duration q.duration_pos.le id
      (fun _ ↦ bolzaClockPhysicalState) μ (fun _ ↦ F')
      (α • (-bolzaClockPhysicalState)) r := by
    change IsPathMeasureAdjoint (ControlTime q.duration) q.duration q.duration_pos.le id
      (fun _ ↦ bolzaClockPhysicalState) μ (fun s ↦ relaxedPathField q.duration_pos df q.occupation s
        (γ (projIcc 0 q.duration q.duration_pos.le s))) (α • (-bolzaClockPhysicalState)) r at hAdj
    simpa only [hD] using hAdj
  have hend : r q.duration (bolzaClockPhysicalLift (0, 1)) = -α := by
    rw [hAdj'.terminal_eq]
    have hcoord : bolzaClockCoordinates (bolzaClockPhysicalLift ((0, 1) : ℝ × ℝ)) = ((0, 1), 0) :=
      bolzaClockCoordinates.apply_symm_apply _
    have hx : bolzaClockPhysicalState (bolzaClockPhysicalLift ((0, 1) : ℝ × ℝ)) = 1 :=
      congrArg (fun z : ClockState ℝ ↦ z.1.2) hcoord
    simp [hx]
  have hmass := path_mass_eq_cost (μ := μ) (_hFinite := hμ) hout hAdj' hdur
  exact ⟨α, μ, r, hα, hμ, hmass, hout, hAdj', htime, hdur, hend⟩

#print axioms free_time_active_state_has_clock_adjoint

end DynamicalSystemsTest.VariableTimeActiveStatePMP

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.AutonomousVariableTimePMP
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! A scalar relaxed minimum-time problem with free terminal time. -/

open OptimalControl MeasureTheory Set Filter
open scoped BoundedContinuousFunction

namespace DynamicalSystemsTest.AutonomousVariableTimePMP

private abbrev Control := Icc (0 : ℝ) 1
local instance : CompactSpace Control := isCompact_iff_compactSpace.mp isCompact_Icc
local instance : Nonempty Control := ⟨⟨0, le_rfl, zero_le_one⟩⟩

private def speed (u : Control) : ℝ := u
private def fullSpeed : Control := ⟨1, zero_le_one, le_rfl⟩
private noncomputable def halfSpeed : Control := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev Endpoints := (ℝ × ℝ) × (ℝ × ℝ)

private noncomputable def boundary : Endpoints →L[ℝ] (ℝ × ℝ) × ℝ :=
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))

private theorem boundary_apply (e : Endpoints) : boundary e = (e.1, e.2.2) := rfl

private noncomputable def constantControl (T : ℝ) (hT : 0 < T) (u : Control) :=
  RelaxedControl.ofControl (horizonProbability T hT) (fun _ ↦ u) measurable_const

private noncomputable def constantPath (T : ℝ) (u : Control) : ControlTime T →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ speed u * t, continuous_const.mul continuous_subtype_val⟩

private noncomputable def unitControl := constantControl 1 zero_lt_one fullSpeed
private noncomputable def unitPath := constantPath 1 fullSpeed

private theorem scaleControlTime_one (s : ControlTime 1) :
    scaleControlTime 1 zero_lt_one s = s :=
  Subtype.ext (one_mul _)

private theorem scale_unitControl : scaleRelaxedControl 1 zero_lt_one unitControl = unitControl := by
  apply Subtype.ext
  apply Subtype.ext
  change unitControl.measure.map ((scaleControlTime 1 zero_lt_one).toMeasurableEquiv.prodCongr
    (MeasurableEquiv.refl Control)) = unitControl.measure
  have hid : (scaleControlTime 1 zero_lt_one).toMeasurableEquiv.prodCongr
      (MeasurableEquiv.refl Control) = MeasurableEquiv.refl _ := by
    apply MeasurableEquiv.ext
    funext z
    change (scaleControlTime 1 zero_lt_one z.1, z.2) = z
    rw [scaleControlTime_one, Prod.eta]
  rw [hid]
  exact Measure.map_id

private theorem constant_admissible (T : ℝ) (hT : 0 < T) (u : Control)
    (hu : T * speed u = 1) :
    IsVariableTimeRelaxedAdmissible (fun _ _ ↦ speed) {e | boundary e = ((0,0),1)}
      0 T hT (constantPath T u) (constantControl T hT u) := by
  refine ⟨?_, ?_⟩
  · intro t
    change speed u * t = speed u * 0 + T •
      ∫ z in Ioc (timeZero T hT.le) t ×ˢ univ, speed z.2 ∂(constantControl T hT u).measure
    unfold constantControl
    rw [RelaxedControl.setIntegral_ofControl _ _ _ measurableSet_Ioc]
    · change speed u * t = speed u * 0 + T •
        ∫ _s in Ioc (timeZero T hT.le) t, speed u ∂(horizonProbability T hT).toMeasure
      rw [setIntegral_const]
      have h := scale_horizonProbability_real_Ioc T hT (timeZero T hT.le) t t.2.1
      change T * ((horizonProbability T hT).toMeasure.real _) = (t : ℝ) - 0 at h
      rw [sub_zero] at h
      simp only [mul_zero, zero_add, smul_eq_mul]
      rw [← mul_assoc, h, mul_comm]
    · exact (continuous_subtype_val.comp continuous_snd : Continuous
        (fun z : ControlTime T × Control ↦ speed z.2)).aestronglyMeasurable
  · change ((0, speed u * 0), speed u * T) = ((0,0),1)
    rw [mul_zero, mul_comm (speed u) T, hu]

private theorem unit_admissible :
    IsVariableTimeRelaxedAdmissible (fun _ _ ↦ speed) {e | boundary e = ((0,0),1)}
      0 1 zero_lt_one unitPath (scaleRelaxedControl 1 zero_lt_one unitControl) := by
  rw [scale_unitControl]
  exact constant_admissible 1 zero_lt_one fullSpeed (by norm_num [speed, fullSpeed])

/-- The same endpoints are feasible at duration two with a lower velocity. -/
theorem duration_two_admissible :
    ∃ (x : ControlTime 2 →ᵇ ℝ)
      (ρ : RelaxedControl (ControlTime 2) Control (horizonProbability 2 (by norm_num))),
      IsVariableTimeRelaxedAdmissible (fun _ _ ↦ speed) {e | boundary e = ((0,0),1)}
        0 2 (by norm_num) x ρ :=
  ⟨_, _, constant_admissible 2 (by norm_num) halfSpeed (by norm_num [speed, halfSpeed])⟩

private theorem physical_cost (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ ℝ)
    (ρ : RelaxedControl (ControlTime T) Control (horizonProbability T hT)) :
    variableTimeCost (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ ↦ 0) a T hT x ρ = T := by
  unfold variableTimeCost
  rw [integral_const]
  simp [Measure.real]

private theorem duration_ge_one (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ ℝ)
    (ρ : RelaxedControl (ControlTime T) Control (horizonProbability T hT))
    (h : IsVariableTimeRelaxedAdmissible (fun _ _ ↦ speed) {e | boundary e = ((0,0),1)}
      a T hT x ρ) : 1 ≤ T := by
  have he : boundary ((a, x (timeZero T hT.le)), (a + T, x (timeEnd T hT.le))) = ((0,0),1) :=
    h.2
  rw [boundary_apply] at he
  have hl : x (timeZero T hT.le) = 0 := congrArg (fun z : (ℝ × ℝ) × ℝ ↦ z.1.2) he
  have hr : x (timeEnd T hT.le) = 1 := congrArg Prod.snd he
  have hh := h.1 (timeEnd T hT.le)
  rw [hl, hr, zero_add, smul_eq_mul] at hh
  let A := Ioc (timeZero T hT.le) (timeEnd T hT.le) ×ˢ (univ : Set Control)
  have hf : Continuous (fun z : ControlTime T × Control ↦ speed z.2) :=
    continuous_subtype_val.comp continuous_snd
  have hi : IntegrableOn (fun z : ControlTime T × Control ↦ speed z.2) A ρ.measure :=
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hle : (∫ z in A, speed z.2 ∂ρ.measure) ≤ 1 := by
    calc
      _ ≤ ∫ _z in A, (1 : ℝ) ∂ρ.measure :=
        integral_mono hi (integrable_const _) (fun z ↦ z.2.2.2)
      _ = ρ.measure.real A := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ρ.measure.real univ := measureReal_mono (subset_univ _)
      _ = 1 := by simp [Measure.real]
  calc
    1 = T * (∫ z in A, speed z.2 ∂ρ.measure) := hh
    _ ≤ T * 1 := mul_le_mul_of_nonneg_left hle hT.le
    _ = T := mul_one _

/-- All feasible durations are at least one, duration one is attained, and
the PMP yields a strictly positive cost multiplier and terminal H = 0. -/
theorem scalar_freeTerminalTime_normal :
    ∃ (c : ℝ) (p : ℝ →L[ℝ] ℝ), 0 < c ∧ p 1 = c ∧
      (∀ u, 0 ≤ c - p (speed u)) ∧ sInf (range (fun u ↦ c - p (speed u))) = 0 := by
  have hB : Function.Surjective boundary := by
    intro w
    refine ⟨(w.1,(0,w.2)), ?_⟩
    rw [boundary_apply]
  obtain ⟨c, α, p, hc, hne, hmin, hker, hval, htan⟩ :=
    exists_autonomousVariableTimePMP speed (fun _ ↦ 1) continuous_subtype_val
      continuous_const (fun _ _ ↦ 0) boundary hB ((0,0),1) 0 1 zero_lt_one unitPath unitControl
      unit_admissible (by
        intro a T hT x μ h
        rw [physical_cost, physical_cost]
        exact duration_ge_one a T hT x μ h) 0 (hasFDerivAt_const _ _)
  have hdir : (((0,0),(1,0)) : Endpoints) ∈ boundary.ker := by
    change boundary ((0,0),(1,0)) = 0
    rw [boundary_apply]
    rfl
  have hα : α = 0 := by simpa using htan _ hdir
  rw [scale_unitControl] at hker
  have hd := RelaxedControl.kernel_ofControl_ae_dirac (ν := horizonProbability 1 zero_lt_one)
    (fun _ ↦ fullSpeed) measurable_const
  have he : ∀ᵐ _t ∂(horizonProbability 1 zero_lt_one).toMeasure, c - p 1 = 0 := by
    filter_upwards [hker, hd] with t ht ht'
    change unitControl.kernel t = Measure.dirac fullSpeed at ht'
    rw [ht', integral_dirac] at ht
    simpa [speed, fullSpeed, hα] using ht
  have hp : p 1 = c := sub_eq_zero.mp (eventually_const.mp he) |>.symm
  have hcp : 0 < c := by
    refine lt_of_le_of_ne hc ?_
    intro hzero
    apply hne
    refine ⟨hzero.symm, ?_⟩
    apply ContinuousLinearMap.ext
    intro s
    have hs : p s = s * p 1 := by
      nth_rw 1 [← mul_one s]
      exact p.map_smul s 1
    simp [hs, hp, hzero.symm]
  exact ⟨c, p, hcp, hp, by simpa [hα] using hmin, by simpa [hα] using hval.symm⟩

end DynamicalSystemsTest.AutonomousVariableTimePMP

#print axioms DynamicalSystemsTest.AutonomousVariableTimePMP.scalar_freeTerminalTime_normal

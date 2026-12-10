/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeRelaxedPMP
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimePMPReindex
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FunProp

/-! A genuinely time- and state-dependent optimal arc with free start time and
duration. The optimum is attained at a nonzero start and non-unit duration. -/

open OptimalControl MeasureTheory Set Filter ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff

namespace DynamicalSystemsTest.VariableTimeRelaxedPMP

private abbrev U := Icc (0 : ℝ) 1
local instance : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
local instance : Nonempty U := ⟨⟨0, le_rfl, zero_le_one⟩⟩

private abbrev Z := ℝ × ℝ
private abbrev End := Z × Z

private noncomputable def discrepancy : Z →L[ℝ] ℝ := snd ℝ ℝ ℝ - fst ℝ ℝ ℝ
private noncomputable def startTime : End →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (fst ℝ Z Z)
private noncomputable def endTime : End →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ Z Z)
private noncomputable def boundary : End →L[ℝ] ℝ := discrepancy.comp (fst ℝ Z Z)

private noncomputable def dynamics (z : Z) (u : U) : ℝ := 1 + discrepancy z * u
private noncomputable def dynamicsD (_ : Z) (u : U) : Z →L[ℝ] ℝ := (u : ℝ) • discrepancy
private noncomputable def runningCost (z : Z) (_ : U) : ℝ := 1 + (discrepancy z) ^ 2
private noncomputable def runningD (z : Z) (_ : U) : Z →L[ℝ] ℝ :=
  (2 * discrepancy z) • discrepancy
private noncomputable def terminalCost (z : End) : ℝ :=
  (startTime z - 2)^2 + (endTime z - 5)^2 - (endTime z - startTime z)
private noncomputable def terminalD : End →L[ℝ] ℝ := startTime - endTime

private noncomputable def reference (a T : ℝ) : ControlTime T →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ a + (t : ℝ), continuous_const.add continuous_subtype_val⟩

private theorem reference_apply (a T : ℝ) (s : ControlTime T) :
    reference a T s = a + (s : ℝ) := rfl

private theorem dynamics_continuous : Continuous (Function.uncurry dynamics) := by
  exact continuous_const.add ((discrepancy.continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd))

private theorem reference_feasible (a T : ℝ) (hT : 0 < T)
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) :
    IsVariableTimeRelaxedAdmissible (fun t x ↦ dynamics (t, x))
      {e | boundary e = 0} a T hT (reference a T) ρ := by
  refine ⟨?_, ?_⟩
  · intro s
    simp only [reference_apply, show (↑(timeZero T hT.le) : ℝ) = 0 from rfl, add_zero]
    have hF : ∀ z : ControlTime T × U, dynamics (a + z.1, a + z.1) z.2 = 1 := by
      intro z
      simp [dynamics, discrepancy]
    simp_rw [hF]
    rw [setIntegral_const]
    simp only [smul_eq_mul, mul_one]
    rw [measureReal_def, ρ.measure_prod_univ measurableSet_Ioc]
    have h := scale_horizonProbability_real_Ioc T hT (timeZero T hT.le) s s.2.1
    rw [show (↑(timeZero T hT.le) : ℝ) = 0 from rfl, sub_zero] at h
    change a + (s : ℝ) = a + T * (horizonProbability T hT).toMeasure.real
      (Ioc (timeZero T hT.le) s)
    rw [h]
  · change boundary ((a, reference a T (timeZero T hT.le)), _) = 0
    simp [boundary, discrepancy, reference_apply, timeZero]

private theorem optimal_reference (ρ : RelaxedControl (ControlTime 3) U
    (horizonProbability 3 (by norm_num))) :
    variableTimeCost (fun t x ↦ runningCost (t, x)) (fun v w ↦ terminalCost (v, w))
      2 3 (by norm_num) (reference 2 3) ρ = 0 := by
  unfold variableTimeCost
  have he : (fun z : ControlTime 3 × U ↦ runningCost (2 + z.1, reference 2 3 z.1) z.2) =
      fun _ ↦ 1 := by
    funext z
    simp [runningCost, discrepancy, reference_apply]
  rw [he, integral_const]
  norm_num [Measure.real, terminalCost, startTime, endTime, timeZero, timeEnd]

private theorem cost_nonneg (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ ℝ)
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) :
    0 ≤ variableTimeCost (fun t x ↦ runningCost (t, x)) (fun v w ↦ terminalCost (v, w))
      a T hT x ρ := by
  have hC : Continuous (fun z : ControlTime T × U ↦ runningCost (a + z.1, x z.1) z.2) :=
    continuous_const.add (((discrepancy.continuous.comp
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
        (x.continuous.comp continuous_fst)))).pow 2)
  have hi := hC.integrable_of_hasCompactSupport (μ := ρ.measure)
    (HasCompactSupport.of_compactSpace _)
  have hmono : (1 : ℝ) ≤ ∫ z, runningCost (a + z.1, x z.1) z.2 ∂ρ.measure := by
    have hh := integral_mono (integrable_const (1 : ℝ)) hi
      (fun z ↦ le_add_of_nonneg_right (sq_nonneg (discrepancy (a + z.1, x z.1))))
    simpa [Measure.real] using hh
  have hcost := mul_le_mul_of_nonneg_left hmono hT.le
  unfold variableTimeCost terminalCost
  change 0 ≤ (a - 2)^2 + (a + T - 5)^2 - (a + T - a) +
    T * ∫ z, runningCost (a + z.1, x z.1) z.2 ∂ρ.measure
  nlinarith [sq_nonneg (a - 2), sq_nonneg (a + T - 5)]

private theorem terminal_hasDeriv :
    HasFDerivAt terminalCost terminalD (((2, 2), (5, 5)) : End) := by
  have hx := (startTime.hasFDerivAt (x := (((2,2),(5,5)) : End)).sub_const 2).pow 2
  have hy := (endTime.hasFDerivAt (x := (((2,2),(5,5)) : End)).sub_const 5).pow 2
  have hd := hx.add hy |>.sub (endTime.hasFDerivAt.sub startTime.hasFDerivAt)
  convert hd using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro z
    norm_num [startTime, endTime, terminalD, sub_apply, add_apply, smul_apply]

/-- The state-dependent relaxed Bolza minimum gives physical-time adjoint and
minimum on `[2,5]`. The same endpoint equality permits every positive duration
and every initial time, as witnessed by the corresponding reference paths. -/
theorem time_state_dependent_bolza_physicalPMP :
    ∃ (c : ℝ) (p : ℝ → ℝ →L[ℝ] ℝ), 0 ≤ c ∧ AbsolutelyContinuousOnInterval p 2 5 ∧
      ¬ (c = 0 ∧ ∀ t ∈ Icc (2 : ℝ) 5, p t = 0) := by
  let ρ := RelaxedControl.ofControl (horizonProbability 1 zero_lt_one)
    (fun _ ↦ (⟨0, le_rfl, zero_le_one⟩ : U)) measurable_const
  have hd : (0 : ℝ) < 3 := by norm_num
  have hD : Continuous (Function.uncurry dynamicsD) :=
    (continuous_subtype_val.comp continuous_snd).smul continuous_const
  have hL : Continuous (Function.uncurry runningCost) :=
    continuous_const.add ((discrepancy.continuous.comp continuous_fst).pow 2)
  have hDL : Continuous (Function.uncurry runningD) :=
    (continuous_const.mul (discrepancy.continuous.comp continuous_fst)).smul continuous_const
  have hD' (z : Z) (u : U) : HasFDerivAt (dynamics · u) (dynamicsD z u) z :=
    (discrepancy.hasFDerivAt.mul_const (u : ℝ)).const_add 1
  have hL' (z : Z) (u : U) : HasFDerivAt (runningCost · u) (runningD z u) z := by
    change HasFDerivAt (fun x ↦ 1 + (discrepancy x) ^ 2) (runningD z u) z
    simpa [runningD] using ((discrepancy.hasFDerivAt (x := z)).pow 2).const_add (1 : ℝ)
  have hg (q : End) : ContDiffAt ℝ 1 terminalCost q :=
    (((startTime.contDiff.sub contDiff_const).pow 2).add
      ((endTime.contDiff.sub contDiff_const).pow 2) |>.sub
        (endTime.contDiff.sub startTime.contDiff)).contDiffAt
  have hB : Function.Surjective boundary := by
    intro b
    exact ⟨((0,b), (0,0)), by simp [boundary, discrepancy]⟩
  have hterm : HasFDerivAt terminalCost terminalD
      ((2, reference 2 3 (timeZero 3 hd.le)), (2 + 3, reference 2 3 (timeEnd 3 hd.le))) := by
    norm_num [reference_apply, timeZero, timeEnd]
    exact terminal_hasDeriv
  obtain ⟨c, p, hc, hp, hpd, hpm, hpt, hpn⟩ := exists_variableTimeRelaxedPMP
    2 3 hd (reference 2 3) ρ dynamics_continuous hD hL hDL hD' hL'
    terminalCost boundary 0 terminalD boundary (hg _) boundary.contDiff.contDiffAt hterm
    boundary.hasFDerivAt hB (reference_feasible 2 3 hd _)
    (fun a T hT x σ _ ↦ by
      rw [optimal_reference]
      exact cost_nonneg a T hT x σ)
  obtain ⟨hPac, _, _, _, hPn⟩ := variableTimeRelaxedPMP_reindex 2 3 hd (reference 2 3) ρ
    dynamics dynamicsD runningCost runningD boundary terminalD c p hp hpd hpm hpt hpn
  exact ⟨c, fun t ↦ p ((t - 2) / 3), hc, by norm_num at hPac ⊢; exact hPac,
    by norm_num at hPn ⊢; exact hPn⟩

end DynamicalSystemsTest.VariableTimeRelaxedPMP

#print axioms OptimalControl.exists_variableTimeRelaxedPMP
#print axioms OptimalControl.variableTimeRelaxedPMP_reindex
#print axioms DynamicalSystemsTest.VariableTimeRelaxedPMP.time_state_dependent_bolza_physicalPMP

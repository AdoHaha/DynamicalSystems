/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.ClockMayerLift
public import DynamicalSystems.OptimalControl.ContinuousTime.ClockPMPProjection
public import DynamicalSystems.OptimalControl.ContinuousTime.CompactOccupationCovectorPMP
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Variable-time relaxed Pontryagin necessity

For compact controls and continuously differentiable time/state data, actual
Bolza optimality with a regular endpoint equality yields the physical
Pontryagin adjoint, Hamiltonian minimum, and transversality at both variable
endpoints, via the fixed-unit-horizon clock and Mayer systems.
-/

public section

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ContDiff Interval Topology
open ContinuousLinearMap

namespace OptimalControl

variable {E M U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

local notation "Clock" => ClockState E
local notation "Mayer" => ClockMayerState E
local notation "ClockDual" => Clock →L[ℝ] ℝ
local notation "MayerDual" => Mayer →L[ℝ] ℝ
local notation "Dual" => E →L[ℝ] ℝ
local notation "PhysicalEndpoints" => (ℝ × E) × (ℝ × E)
local notation "Time" => ControlTime 1
local notation "zeroTime" => timeZero 1 zero_le_one
local notation "endTime" => timeEnd 1 zero_le_one

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace U] [BorelSpace U]
  [CompactSpace U] [Nonempty U] in
private theorem clockAugmented_field_continuous {F : (ℝ × E) → U → E}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (clockAugmentedDynamics (fun t x ↦ F (t, x)))) :=
  (continuous_fst.snd.prodMk
    (continuous_fst.snd.smul (hF.comp (continuous_fst.fst.prodMk continuous_snd)))).prodMk
    continuous_const

set_option maxHeartbeats 1300000 in
-- Compose the endpoint, cost, and covector projections through both augmented problems.
/-- Compact-control variable-endpoint necessity, under a regular physical
endpoint equality and an open window of competing endpoint times. The
adjoint and Hamiltonian minimum are written in normalized time. -/
theorem exists_variableTimeRelaxedPMP_on
    (a d : ℝ) (hd : 0 < d) (x : ControlTime d →ᵇ E)
    (ρ : RelaxedControl Time U (horizonProbability 1 zero_lt_one))
    {F : (ℝ × E) → U → E} {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E}
    {L : (ℝ × E) → U → ℝ} {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hL : Continuous (Function.uncurry L)) (hDL : Continuous (Function.uncurry DL))
    (hF' : ∀ z u, HasFDerivAt (F · u) (DF z u) z)
    (hL' : ∀ z u, HasFDerivAt (L · u) (DL z u) z)
    (g : PhysicalEndpoints → ℝ) (G : PhysicalEndpoints → M) (level : M)
    (dg : PhysicalEndpoints →L[ℝ] ℝ) (DG : PhysicalEndpoints →L[ℝ] M)
    (hg : ContDiffAt ℝ 1 g ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hG : ContDiffAt ℝ 1 G ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hg' : HasFDerivAt g dg ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hG' : HasFDerivAt G DG ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hregular : Function.Surjective DG)
    (hx : IsVariableTimeRelaxedAdmissible (fun t y ↦ F (t, y)) {z | G z = level} a d hd x
      (scaleRelaxedControl d hd ρ))
    (W : Set (ℝ × ℝ)) (hW : IsOpen W) (hwindow : (a, a + d) ∈ W)
    (hopt : ∀ a' d' (hd' : 0 < d') (y : ControlTime d' →ᵇ E)
      (σ : RelaxedControl (ControlTime d') U (horizonProbability d' hd')),
      (a', a' + d') ∈ W →
      IsVariableTimeRelaxedAdmissible (fun t y ↦ F (t, y)) {z | G z = level} a' d' hd' y σ →
        variableTimeCost (fun t y ↦ L (t, y)) (fun v w ↦ g (v, w)) a d hd x
          (scaleRelaxedControl d hd ρ) ≤
        variableTimeCost (fun t y ↦ L (t, y)) (fun v w ↦ g (v, w)) a' d' hd' y σ) :
    let proj := projIcc (0 : ℝ) 1 zero_le_one
    let xExt := fun s ↦ normalizeControlPath d hd x (proj s)
    let μ := fun s ↦ ρ.kernel (proj s)
    ∃ (c : ℝ) (p : ℝ → Dual), 0 ≤ c ∧ AbsolutelyContinuousOnInterval p 0 1 ∧
      (∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → HasDerivAt p
        (d • ∫ u, controlHamiltonianStateDerivative c DL DF
          (a + d * s, xExt s) (p s) u ∂μ s) s) ∧
      (∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ∀ u,
        (∫ v, controlHamiltonian c L F ((a + d * s, xExt s), p s) v ∂μ s) ≤
          controlHamiltonian c L F ((a + d * s, xExt s), p s) u) ∧
      (let m := fun s ↦ sInf (range (controlHamiltonian c L F ((a + d * s, xExt s), p s)))
       ∀ η ∈ DG.ker, m 0 * η.1.1 + p 0 η.1.2 - m 1 * η.2.1 - p 1 η.2.2 - c * dg η = 0) ∧
        ¬ (c = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, p s = 0) := by
  let f (t : ℝ) (y : E) := F (t, y)
  let l (t : ℝ) (y : E) := L (t, y)
  let g₂ (v w : ℝ × E) := g (v, w)
  let q := clockAugmentPath a d hd x
  let B : Set PhysicalEndpoints := {z | G z = level}
  have hqa := (isClockAugmentedRelaxedAdmissible_iff f B hF a d hd x ρ).mpr hx
  obtain ⟨ζ, hζq, hζ⟩ := exists_clockMayer_lift hF hL q ρ hqa.2.1
  let γ := ζ.toContinuousMap
  let π := clockMayerEndpointProjection (E := E)
  let Φ (z : Mayer × Mayer) := g (π z) + clockMayerCostIncrement z
  let Γ (z : Mayer × Mayer) := G (π z)
  let times (z : Mayer) : ℝ × ℝ := (z.1.1.1, z.1.1.1 + z.1.2)
  let S : Set Mayer := {z | 0 < z.1.2} ∩ times ⁻¹' W
  let v₀ := (γ zeroTime, γ endTime)
  have he (s : Time) : (γ s).1 = q s := by
    have hh := DFunLike.congr_fun hζq s
    rw [clockMayerProject_apply] at hh
    exact hh
  have hp₀ : π v₀ = ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))) := by
    change ((γ zeroTime).1.1, (γ endTime).1.1) = _
    rw [he, he, clockAugmentPath_apply, clockAugmentPath_apply, normalizeControlPath_apply,
      normalizeControlPath_apply, scaleControlTime_zero, scaleControlTime_end]
    simp [timeZero, timeEnd]
  have hcostc : ContDiffAt ℝ 1 (clockMayerCostIncrement (E := E)) v₀ :=
    (clockMayerCostIncrement (E := E)).contDiff.contDiffAt
  have hΦc : ContDiffAt ℝ 1 Φ v₀ :=
    ((hp₀ ▸ hg).comp v₀ π.contDiff.contDiffAt).add hcostc
  have hΓc : ContDiffAt ℝ 1 Γ v₀ := (hp₀ ▸ hG).comp v₀ π.contDiff.contDiffAt
  have hΦd : HasFDerivAt Φ (dg.comp π + clockMayerCostIncrement) v₀ :=
    ((hp₀ ▸ hg').comp v₀ π.hasFDerivAt).add (clockMayerCostIncrement (E := E)).hasFDerivAt
  have hΓd : HasFDerivAt Γ (DG.comp π) v₀ := (hp₀ ▸ hG').comp v₀ π.hasFDerivAt
  have hγ : IsRelaxedTrajectory zero_lt_one (fun _ ↦ clockMayerDynamics F L)
      (γ zeroTime) (BoundedContinuousFunction.mkOfCompact γ) ρ := by
    have hstart := hζ.initial
    change γ zeroTime = _ at hstart
    rw [hstart]
    exact hζ
  have htimes : Continuous times :=
    continuous_fst.fst.fst.prodMk (continuous_fst.fst.fst.add continuous_fst.snd)
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_fst.snd).inter
    (hW.preimage htimes)
  have hxS : γ zeroTime ∈ S := by
    change 0 < (γ zeroTime).1.2 ∧ times (γ zeroTime) ∈ W
    dsimp only [times]
    rw [he, clockAugmentPath_apply]
    simpa [timeZero] using And.intro hd hwindow
  have hMayerOpt (w : C(Icc 0 1, Mayer))
      (σ : RelaxedControl Time U (horizonProbability 1 zero_lt_one)) :
      w zeroTime ∈ S →
      IsRelaxedTrajectory zero_lt_one (fun _ ↦ clockMayerDynamics F L) (w zeroTime)
        (BoundedContinuousFunction.mkOfCompact w) σ →
      Γ (w zeroTime, w endTime) = Γ v₀ → Φ v₀ ≤ Φ (w zeroTime, w endTime) := by
    intro hs hw hΓ
    let wB := BoundedContinuousFunction.mkOfCompact w
    have hwp := (isRelaxedTrajectory_clockMayer_iff hF hL wB σ _).mp hw |>.1
    have hcon : Γ v₀ = level := by
      change G ((γ zeroTime).1.1, (γ endTime).1.1) = level
      rw [he, he]
      exact hqa.2.2
    have hwa : IsClockAugmentedRelaxedAdmissible f B (clockMayerProject wB) σ :=
      ⟨by
          rw [clockMayerProject_apply]
          exact hs.1,
        by
          change IsRelaxedTrajectory zero_lt_one (fun _ ↦ clockAugmentedDynamics f)
            (clockMayerProject wB zeroTime) (clockMayerProject wB) σ
          rw [clockMayerProject_apply]
          exact hwp,
        by
          change G ((clockMayerProject wB zeroTime).1, (clockMayerProject wB endTime).1) = level
          simp only [clockMayerProject_apply]
          exact hΓ.trans hcon⟩
    have hh₁ := clockMayerCost_eq_clockAugmentedCost hF hL g ζ ρ hγ
    have hh₂ := clockMayerCost_eq_clockAugmentedCost hF hL g wB σ hw
    change Φ v₀ = clockAugmentedCost l g₂ (clockMayerProject ζ) ρ at hh₁
    change Φ (w zeroTime, w endTime) = clockAugmentedCost l g₂ (clockMayerProject wB) σ at hh₂
    let q' := clockMayerProject wB
    let a' := (q' zeroTime).1.1
    let d' := (q' zeroTime).2
    have hd' : 0 < d' := hwa.1
    let y := clockPhysicalPath d' hd' q'
    have hq' : q' = clockAugmentPath a' d' hd' y :=
      eq_clockAugmentPath_of_relaxedTrajectory a' d' hd'
        (q' zeroTime).1.2 σ q' f hF hwa.2.1
    have haug : IsClockAugmentedRelaxedAdmissible f B (clockAugmentPath a' d' hd' y) σ :=
      hq' ▸ hwa
    have hwindow' : (a', a' + d') ∈ W := hs.2
    have hphys := (isClockAugmentedRelaxedAdmissible_iff f B hF a' d' hd' y σ).mp haug
    rw [hh₁, hh₂, hζq, show clockMayerProject wB = q' from rfl, hq',
      clockAugmentedCost_eq_variableTimeCost, clockAugmentedCost_eq_variableTimeCost]
    exact hopt a' d' hd' y _ hwindow' hphys
  obtain ⟨c, P, hc, hPn, hPac, hInt, hPrim, hPderiv, hPTan, hPmin⟩ :=
    exists_compactOccupationCovectorPMP zero_lt_one
      (continuous_clockMayerDynamics hF hL) (continuous_clockMayerDynamicsDerivative hF hL hDF hDL)
      (fun z u ↦ hasFDerivAt_clockMayerDynamics (hF' z.1.1 u) (hL' z.1.1 u))
      γ ρ S hS hxS Φ Γ (dg.comp π + clockMayerCostIncrement) (DG.comp π) hγ
      hΦc hΓc hΦd hΓd (hregular.comp clockMayerEndpointProjection_surjective) hMayerOpt
  let proj := projIcc (0 : ℝ) 1 zero_le_one
  let μ (s : ℝ) := ρ.kernel (proj s)
  let xExt (s : ℝ) := normalizeControlPath d hd x (proj s)
  let qExt (s : ℝ) := ((a + d * s, xExt s), d)
  let AD (s : ℝ) (u : U) := clockMayerDynamicsDerivative F L DF DL (γ (proj s)) u
  let A (s : ℝ) := ∫ u, AD s u ∂μ s
  have hAD (s : ℝ) : Integrable (AD s) (μ s) :=
    ((continuous_clockMayerDynamicsDerivative hF hL hDF hDL).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (γ (proj s)).1 = qExt s := by
    rw [he, clockAugmentPath_apply]
    have hproj : (proj s : ℝ) = s := by rw [show proj s = ⟨s, hs⟩ from projIcc_of_mem _ hs]
    rw [hproj]
  let i : Clock →L[ℝ] Mayer := (ContinuousLinearMap.id ℝ Clock).prod 0
  let J : MayerDual →L[ℝ] ClockDual := (compL ℝ Clock Mayer ℝ).flip i
  let Q (s : ℝ) : ClockDual := J (P s)
  have hQ (s : ℝ) (z : Clock) : Q s z = P s (z, 0) := rfl
  let v : Mayer := (0, 1)
  have hAv (s : ℝ) : A s v = 0 := by
    let ev := apply ℝ Mayer v
    change ev (∫ u, AD s u ∂μ s) = 0
    rw [← ev.integral_comp_comm (hAD s)]
    simp [ev, AD, v, clockMayerDynamicsDerivative]
  have hPc : ∀ s ∈ Icc (0 : ℝ) 1, P s v = -c := by
    intro s hs
    have hh := hPTan (0, v) (by change DG 0 = 0; exact map_zero DG)
    change P 0 0 - P 1 v = c * (dg 0 + (1 - 0)) at hh
    simp only [map_zero, zero_sub, sub_zero, zero_add, mul_one] at hh
    have hs' := congrArg (apply ℝ ℝ v) (hPrim s hs)
    have hzero : (∫ r in s..1, (P r).comp (A r)) v = 0 := by
      have hI : s ∈ uIcc (0 : ℝ) 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs
      have hh' : IntervalIntegrable (fun r ↦ (P r).comp (A r)) volume s 1 :=
        (hInt.mono_set (uIcc_subset_uIcc_left hI)).symm.trans hInt
      let ev := apply ℝ ℝ v
      change ev (∫ r in s..1, (P r).comp (A r)) = 0
      rw [← ev.intervalIntegral_comp_comm hh']
      simp [ev, hAv]
    change P s v = P 1 v + (∫ r in s..1, (P r).comp (A r)) v at hs'
    rw [hzero, add_zero] at hs'
    linarith
  have hsplit (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : Mayer) :
      P s w = Q s w.1 - c * w.2 := by
    have hw : w = (w.1, 0) + w.2 • v := by
      rcases w with ⟨z, y⟩
      simp [v, Prod.smul_mk]
    conv_lhs => rw [hw]
    simp only [map_add, map_smul, smul_eq_mul, ← hQ, hPc s hs]
    ring
  have hQac : AbsolutelyContinuousOnInterval Q 0 1 :=
    J.lipschitzWith.comp_absolutelyContinuousOnInterval hPac
  have hQder : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → HasDerivAt Q
      (∫ u, clockHamiltonianStateDerivative c L DL F DF (qExt s) (Q s) u ∂μ s) s := by
    filter_upwards [hPderiv] with s h hs
    have hh := J.hasFDerivAt.comp_hasDerivAt s (h hs)
    refine hh.congr_deriv ?_
    apply ContinuousLinearMap.ext
    intro w
    let ev := apply ℝ ℝ w
    have hdi : Integrable (fun u ↦ clockHamiltonianStateDerivative c L DL F DF
        (qExt s) (Q s) u) (μ s) := by
      have hk : Continuous (clockAugmentedRunningCostDerivative L DL (qExt s)) :=
        (continuous_clockAugmentedRunningCostDerivative hL hDL).comp
          (continuous_const.prodMk continuous_id)
      have hd' : Continuous (clockAugmentedDynamicsDerivative F DF (qExt s)) :=
        (continuous_clockAugmentedDynamicsDerivative hF hDF).comp
          (continuous_const.prodMk continuous_id)
      have hdiff : Continuous (fun u ↦ c • clockAugmentedRunningCostDerivative L DL (qExt s) u -
          (Q s).comp (clockAugmentedDynamicsDerivative F DF (qExt s) u)) :=
        (hk.const_smul c).sub (continuous_const.clm_comp hd')
      exact hdiff.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change -(P s (A s (w, 0))) = ev (∫ u, clockHamiltonianStateDerivative c L DL F DF
      (qExt s) (Q s) u ∂μ s)
    let L₁ : (Mayer →L[ℝ] Mayer) →L[ℝ] ℝ :=
      (P s).comp (apply ℝ Mayer (w, 0))
    change -L₁ (∫ u, AD s u ∂μ s) = _
    rw [← L₁.integral_comp_comm (hAD s), ← ev.integral_comp_comm hdi, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with u
    change -P s (AD s u (w, 0)) =
      clockHamiltonianStateDerivative c L DL F DF (qExt s) (Q s) u w
    rw [hsplit s hs]
    simp [AD, clockMayerDynamicsDerivative, hz s hs, clockHamiltonianStateDerivative]
  have hQmin : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ∀ u,
      (∫ v, clockHamiltonian c L F (qExt s) (Q s) v ∂μ s) ≤
        clockHamiltonian c L F (qExt s) (Q s) u := by
    filter_upwards [hPmin] with s h hs u
    have hrewrite (v : U) :
        -P s (clockMayerDynamics F L (γ (proj s)) v) =
          clockHamiltonian c L F (qExt s) (Q s) v := by
      rw [hsplit s hs]
      simp only [clockMayerDynamics, hz s hs, clockHamiltonian]
      ring
    have hh := h hs u
    change (∫ v, -P s (clockMayerDynamics F L (γ (proj s)) v) ∂μ s) ≤
      -P s (clockMayerDynamics F L (γ (proj s)) u) at hh
    simpa only [hrewrite] using hh
  have hQtan (z : Clock × Clock) (hz : DG (clockEndpointProjection z) = 0) :
      Q 0 z.1 - Q 1 z.2 = c * dg (clockEndpointProjection z) := by
    have hh := hPTan ((z.1, 0), (z.2, 0)) hz
    change Q 0 z.1 - Q 1 z.2 = c * (dg (clockEndpointProjection z) + (0 - 0)) at hh
    simpa only [sub_self, add_zero] using hh
  have hQn : c ≠ 0 ∨ Q 0 ≠ 0 ∨ Q 1 ≠ 0 := by
    contrapose! hPn
    refine ⟨hPn.1, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro w
      rw [hsplit 0 (by simp), hPn.1, hPn.2.1]
      simp
    · apply ContinuousLinearMap.ext
      intro w
      rw [hsplit 1 (by simp), hPn.1, hPn.2.2]
      simp
  have hqExt := relaxedTrajectory_clamp_integral zero_lt_one
    ((clockAugmented_field_continuous hF).comp (continuous_fst.snd.prodMk continuous_snd))
    hqa.2.1
  let πx : Clock →L[ℝ] E := (snd ℝ ℝ E).comp (fst ℝ (ℝ × E) ℝ)
  have hxEq (s : ℝ) : xExt s = πx (q (proj s)) := by rw [clockAugmentPath_apply]; rfl
  have hxFun : xExt = fun s ↦ πx (q (proj s)) := funext hxEq
  have hxAC : AbsolutelyContinuousOnInterval xExt 0 1 := by
    rw [hxFun]
    exact πx.lipschitzWith.comp_absolutelyContinuousOnInterval hqExt.2.2.1
  have hx' : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → HasDerivAt xExt
      (d • ∫ u, F (a + d * s, xExt s) u ∂μ s) s := by
    filter_upwards [hqExt.2.2.2] with s h hs
    have hh := πx.hasFDerivAt.comp_hasDerivAt s (h hs)
    change HasDerivAt (fun r ↦ πx (q (proj r))) _ s at hh
    rw [← hxFun] at hh
    refine hh.congr_deriv ?_
    have hi : Integrable
        (fun u ↦ clockAugmentedDynamics f (q (proj s)) u) (μ s) :=
      ((clockAugmented_field_continuous hF).comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [← πx.integral_comp_comm hi]
    have he' : q (proj s) = qExt s := (he _).symm.trans (hz s hs)
    simp [πx, he', clockAugmentedDynamics, f, qExt, integral_smul]
  obtain ⟨hpac, hpd, hpm, _, hpt, hpn⟩ :=
    relaxedClockPMP_project c a d hd hL hDL hF hDF hL' hF' hxAC hQac μ
      hx' hQder hQmin DG dg hQtan hQn
  exact ⟨c, fun s ↦ clockSpatialCovector (Q s), hc, hpac, hpd, hpm, hpt, hpn⟩

/-- Compact-control variable-endpoint necessity, under a regular physical
endpoint equality. The adjoint and the Hamiltonian minimum are written as
functions of normalized time, with the physical clock (a+d s) explicit. -/
theorem exists_variableTimeRelaxedPMP
    (a d : ℝ) (hd : 0 < d) (x : ControlTime d →ᵇ E)
    (ρ : RelaxedControl Time U (horizonProbability 1 zero_lt_one))
    {F : (ℝ × E) → U → E} {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E}
    {L : (ℝ × E) → U → ℝ} {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hL : Continuous (Function.uncurry L)) (hDL : Continuous (Function.uncurry DL))
    (hF' : ∀ z u, HasFDerivAt (F · u) (DF z u) z)
    (hL' : ∀ z u, HasFDerivAt (L · u) (DL z u) z)
    (g : PhysicalEndpoints → ℝ) (G : PhysicalEndpoints → M) (level : M)
    (dg : PhysicalEndpoints →L[ℝ] ℝ) (DG : PhysicalEndpoints →L[ℝ] M)
    (hg : ContDiffAt ℝ 1 g ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hG : ContDiffAt ℝ 1 G ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hg' : HasFDerivAt g dg ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hG' : HasFDerivAt G DG ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hregular : Function.Surjective DG)
    (hx : IsVariableTimeRelaxedAdmissible (fun t y ↦ F (t, y)) {z | G z = level} a d hd x
      (scaleRelaxedControl d hd ρ))
    (hopt : ∀ a' d' (hd' : 0 < d') (y : ControlTime d' →ᵇ E)
      (σ : RelaxedControl (ControlTime d') U (horizonProbability d' hd')),
      IsVariableTimeRelaxedAdmissible (fun t y ↦ F (t, y)) {z | G z = level} a' d' hd' y σ →
        variableTimeCost (fun t y ↦ L (t, y)) (fun v w ↦ g (v, w)) a d hd x
          (scaleRelaxedControl d hd ρ) ≤
        variableTimeCost (fun t y ↦ L (t, y)) (fun v w ↦ g (v, w)) a' d' hd' y σ) :
    let proj := projIcc (0 : ℝ) 1 zero_le_one
    let xExt := fun s ↦ normalizeControlPath d hd x (proj s)
    let μ := fun s ↦ ρ.kernel (proj s)
    ∃ (c : ℝ) (p : ℝ → Dual), 0 ≤ c ∧ AbsolutelyContinuousOnInterval p 0 1 ∧
      (∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → HasDerivAt p
        (d • ∫ u, controlHamiltonianStateDerivative c DL DF
          (a + d * s, xExt s) (p s) u ∂μ s) s) ∧
      (∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ∀ u,
        (∫ v, controlHamiltonian c L F ((a + d * s, xExt s), p s) v ∂μ s) ≤
          controlHamiltonian c L F ((a + d * s, xExt s), p s) u) ∧
      (let m := fun s ↦ sInf (range (controlHamiltonian c L F ((a + d * s, xExt s), p s)))
       ∀ η ∈ DG.ker, m 0 * η.1.1 + p 0 η.1.2 - m 1 * η.2.1 - p 1 η.2.2 - c * dg η = 0) ∧
        ¬ (c = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, p s = 0) := by
  exact exists_variableTimeRelaxedPMP_on a d hd x ρ hF hDF hL hDL hF' hL' g G level dg DG
    hg hG hg' hG' hregular hx univ isOpen_univ (mem_univ _)
    (fun a' d' hd' y σ _ ↦ hopt a' d' hd' y σ)

end OptimalControl

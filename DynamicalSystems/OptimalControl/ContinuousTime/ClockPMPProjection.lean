/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.ClockPMPAlgebra
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

/-! The physical relaxed adjoint, Hamiltonian minimum, and endpoint tangent
relation derived from the corresponding clock-augmented conditions. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Interval Topology
open ContinuousLinearMap

namespace OptimalControl

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Clock" => ClockState E

private theorem absolutelyContinuousOnInterval_compContinuousLinearMap
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ℝ → V} (Q : V →L[ℝ] X) (hP : AbsolutelyContinuousOnInterval P 0 1) :
    AbsolutelyContinuousOnInterval (fun s ↦ Q (P s)) 0 1 :=
  Q.lipschitzWith.comp_absolutelyContinuousOnInterval hP

private theorem ae_hasDerivAt_integral_compContinuousLinearMap {V X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace U]
    (Q : V →L[ℝ] X) {P : ℝ → V} {D : ℝ → U → V} {μ : ℝ → Measure U}
    (hi : ∀ s, Integrable (D s) (μ s))
    (hP : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → HasDerivAt P (∫ u, D s u ∂μ s) s) :
    ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun r ↦ Q (P r)) (∫ u, Q (D s u) ∂μ s) s := by
  filter_upwards [hP] with s hs hI
  rw [Q.integral_comp_comm (hi s)]
  exact Q.hasFDerivAt.comp_hasDerivAt s (hs hI)

section PMP

variable [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

local notation "ClockDual" => Clock →L[ℝ] ℝ
local notation "Dual" => E →L[ℝ] ℝ
local notation "PhysicalEndpoints" => (ℝ × E) × (ℝ × E)

private theorem eq_add_integral_of_ac_ae_deriv
    {f f' : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hf' : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → HasDerivAt f (f' s) s) :
    ∀ s ∈ Icc (0 : ℝ) 1, f s = f 0 + ∫ r in (0 : ℝ)..s, f' r := by
  intro s hs
  have hs' : s ∈ uIcc (0 : ℝ) 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs
  have hi := (hf.mono (uIcc_subset_uIcc_left hs')).integral_deriv_eq_sub
  have he : (∫ r in (0 : ℝ)..s, f' r) = ∫ r in (0 : ℝ)..s, deriv f r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf'] with r hr hmem
    have hrI : r ∈ Icc (0 : ℝ) 1 :=
      uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
        uIcc_subset_uIcc_left hs' (uIoc_subset_uIcc hmem)
    exact (hr hrI).deriv.symm
  linarith

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 500000 in
/-- Pull the necessary conditions of the actual clock-augmented dynamics and
running cost back to the physical Pontryagin multipliers. Both duration
endpoint directions are tested because the augmented equality is the
pullback of the physical endpoint equality. -/
theorem relaxedClockPMP_project (c a d : ℝ) (hd : 0 < d)
    {L : (ℝ × E) → U → ℝ} {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    {F : (ℝ × E) → U → E} {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E}
    (hL : Continuous (Function.uncurry L)) (hDL : Continuous (Function.uncurry DL))
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hL' : ∀ z u, HasFDerivAt (L · u) (DL z u) z)
    (hF' : ∀ z u, HasFDerivAt (F · u) (DF z u) z)
    {x : ℝ → E} {P : ℝ → ClockDual}
    (hx : AbsolutelyContinuousOnInterval x 0 1) (hP : AbsolutelyContinuousOnInterval P 0 1)
    (μ : ℝ → Measure U) [∀ t, IsProbabilityMeasure (μ t)]
    (hx' : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt x (d • ∫ u, F (a + d * s, x s) u ∂μ s) s)
    (hP' : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt P (∫ u, clockHamiltonianStateDerivative c L DL F DF
        ((a + d * s, x s), d) (P s) u ∂μ s) s)
    (hmin : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ∀ u,
      (∫ v, clockHamiltonian c L F ((a + d * s, x s), d) (P s) v ∂μ s) ≤
        clockHamiltonian c L F ((a + d * s, x s), d) (P s) u)
    (B : PhysicalEndpoints →L[ℝ] W) (dg : PhysicalEndpoints →L[ℝ] ℝ)
    (hTan : ∀ v : Clock × Clock, B (clockEndpointProjection v) = 0 →
      P 0 v.1 - P 1 v.2 = c * dg (clockEndpointProjection v))
    (hNontrivial : c ≠ 0 ∨ P 0 ≠ 0 ∨ P 1 ≠ 0) :
    let p : ℝ → Dual := fun s ↦ clockSpatialCovector (P s)
    let m := fun s ↦ sInf (range (controlHamiltonian c L F ((a + d * s, x s), p s)))
    AbsolutelyContinuousOnInterval p 0 1 ∧
    (∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → HasDerivAt p
      (d • ∫ u, controlHamiltonianStateDerivative c DL DF (a + d * s, x s) (p s) u ∂μ s) s) ∧
    (∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ∀ u,
      (∫ v, controlHamiltonian c L F ((a + d * s, x s), p s) v ∂μ s) ≤
        controlHamiltonian c L F ((a + d * s, x s), p s) u) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, P s ((1,0),0) = m s ∧ P s ((0,0),1) = 0) ∧
    (∀ η ∈ B.ker, m 0 * η.1.1 + p 0 η.1.2 - m 1 * η.2.1 - p 1 η.2.2 -
      c * dg η = 0) ∧
    ¬ (c = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, p s = 0) := by
  let z : ℝ → Clock := fun s ↦ ((a + d * s, x s), d)
  let D := fun s ↦ clockHamiltonianStateDerivative c L DL F DF (z s) (P s)
  let p : ℝ → Dual := fun s ↦ clockSpatialCovector (P s)
  let tEval : ClockDual →L[ℝ] ℝ := apply ℝ ℝ (((1,0),0) : Clock)
  let wEval : ClockDual →L[ℝ] ℝ := apply ℝ ℝ (((0,0),1) : Clock)
  let α : ℝ → ℝ := fun s ↦ tEval (P s)
  let β : ℝ → ℝ := fun s ↦ wEval (P s)
  let H := fun s ↦ controlHamiltonian c L F ((a + d * s, x s), p s)
  let dHt := fun s u ↦ controlHamiltonianTimeDerivative c DL DF (a + d * s, x s) (p s) u
  let dHx := fun s u ↦ controlHamiltonianStateDerivative c DL DF (a + d * s, x s) (p s) u
  have hD (s : ℝ) : Continuous (D s) := by
    have h₁ := (continuous_clockAugmentedRunningCostDerivative hL hDL).comp (.prodMk_right (z s))
    have h₂ := (continuous_clockAugmentedDynamicsDerivative hF hDF).comp (.prodMk_right (z s))
    exact (h₁.const_smul c).sub (continuous_const.clm_comp h₂)
  have hDi (s : ℝ) : Integrable (D s) (μ s) :=
    (hD s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hscalar (s : ℝ) : Continuous (H s) := by
    have hL₁ := hL.comp (.prodMk_right (a + d*s, x s))
    have hF₁ := hF.comp (.prodMk_right (a + d*s, x s))
    exact (continuous_const.mul hL₁).sub ((p s).continuous.comp hF₁)
  have hHi (s : ℝ) : Integrable (H s) (μ s) :=
    (hscalar s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := absolutelyContinuousOnInterval_compContinuousLinearMap
    (clockSpatialCovector (E := E)) hP
  have hα := absolutelyContinuousOnInterval_compContinuousLinearMap tEval hP
  have hβ := absolutelyContinuousOnInterval_compContinuousLinearMap wEval hP
  have hp' : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt p (d • ∫ u, dHx s u ∂μ s) s := by
    filter_upwards [ae_hasDerivAt_integral_compContinuousLinearMap (clockSpatialCovector (E := E)) hDi hP'] with s hs hI
    have he (u : U) : clockSpatialCovector (D s u) = d • dHx s u :=
      clockHamiltonianStateDerivative_state c L DL F DF (z s) (P s) u
    simpa only [he, integral_smul] using hs hI
  have hα' : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt α (d * ∫ u, dHt s u ∂μ s) s := by
    filter_upwards [ae_hasDerivAt_integral_compContinuousLinearMap tEval hDi hP'] with s hs hI
    have he (u : U) : tEval (D s u) = d * dHt s u :=
      clockHamiltonianStateDerivative_time c L DL F DF (z s) (P s) u
    simpa only [α, he, integral_const_mul] using hs hI
  have hβ' : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt β ((∫ u, H s u ∂μ s) - α s) s := by
    filter_upwards [ae_hasDerivAt_integral_compContinuousLinearMap wEval hDi hP'] with s hs hI
    have he (u : U) : wEval (D s u) = H s u - α s :=
      clockHamiltonianStateDerivative_duration c L DL F DF (z s) (P s) u
    simpa only [he, integral_sub (hHi s) (integrable_const (α s)), integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using hs hI
  have hm : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ∀ u, (∫ v, H s v ∂μ s) ≤ H s u := by
    filter_upwards [hmin] with s hs hI u
    have hu := hs hI u
    have he (v : U) : clockHamiltonian c L F (z s) (P s) v = d * (H s v - α s) :=
      clockHamiltonian_eq c L F (z s) (P s) v
    change (∫ v, clockHamiltonian c L F (z s) (P s) v ∂μ s) ≤
      clockHamiltonian c L F (z s) (P s) u at hu
    simp_rw [he] at hu
    rw [integral_const_mul, integral_sub (hHi s) (integrable_const (α s)), integral_const] at hu
    have hu' := (mul_le_mul_iff_right₀ hd).mp hu
    simpa [Measure.real] using hu'
  have htan (η : PhysicalEndpoints) (hη : η ∈ B.ker) (dw₀ dw₁ : ℝ) :
      α 0 * η.1.1 + p 0 η.1.2 - α 1 * η.2.1 - p 1 η.2.2 + β 0 * dw₀ -
        β 1 * dw₁ - c * dg η = 0 := by
    let v : Clock × Clock := ((η.1, dw₀), (η.2, dw₁))
    have hh := hTan v (by simpa [v] using hη)
    rw [clockCovector_split (P 0) v.1, clockCovector_split (P 1) v.2] at hh
    change α 0 * η.1.1 + p 0 η.1.2 + β 0 * dw₀ -
      (α 1 * η.2.1 + p 1 η.2.2 + β 1 * dw₁) = c * dg η at hh
    linarith
  have hnt : ¬ (c = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, p s = 0 ∧ α s = 0 ∧ β s = 0) := by
    rintro ⟨hc, h⟩
    have hzero (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : P s = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [clockCovector_split]
      change α s * v.1.1 + p s v.1.2 + β s * v.2 = 0
      obtain ⟨hp0, hα0, hβ0⟩ := h s hs
      simp [hp0, hα0, hβ0]
    exact hNontrivial.elim (fun h ↦ h hc) fun h ↦
      h.elim (fun hz ↦ hz (hzero 0 (by simp))) (fun hz ↦ hz (hzero 1 (by simp)))
  have hαint := eq_add_integral_of_ac_ae_deriv (f := α) hα hα'
  have hβint := eq_add_integral_of_ac_ae_deriv (f := β) hβ hβ'
  have hproj := relaxedClockEndpointOrthogonality (E := E) (U := U)
    (x := x) (p := p) (α := α) (β := β) c a d hd hL hDL hF hDF hL' hF' hx hp μ
    hx' hp' hm hαint hβint B.ker dg htan hnt
  exact ⟨hp, hp', hm, hproj⟩

end PMP

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedTimeRescaling
public import DynamicalSystems.OptimalControl.ContinuousTime.ClockEndpointOrthogonality
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Clock-field derivatives and coordinate identities for the clock-augmented PMP. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Interval Topology
open ContinuousLinearMap

namespace OptimalControl

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Clock" => ClockState E

/-- Running cost scaled by the speed of the physical clock. -/
def clockAugmentedRunningCost (L : (ℝ × E) → U → ℝ) (q : Clock) (u : U) : ℝ :=
  q.2 * L q.1 u

/-- Derivative of the clock-augmented field in clock, physical state and duration. -/
noncomputable def clockAugmentedDynamicsDerivative (F : (ℝ × E) → U → E)
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E) (q : Clock) (u : U) : Clock →L[ℝ] Clock :=
  let fw := snd ℝ (ℝ × E) ℝ
  let fz := fst ℝ (ℝ × E) ℝ
  (fw.prod (q.2 • (DF q.1 u).comp fz + fw.smulRight (F q.1 u))).prod 0

/-- Derivative of the augmented running cost in clock, physical state and duration. -/
noncomputable def clockAugmentedRunningCostDerivative (L : (ℝ × E) → U → ℝ)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ) (q : Clock) (u : U) : Clock →L[ℝ] ℝ :=
  q.2 • (DL q.1 u).comp (fst ℝ (ℝ × E) ℝ) + (snd ℝ (ℝ × E) ℝ).smulRight (L q.1 u)

@[simp]
theorem clockAugmentedDynamicsDerivative_apply (F : (ℝ × E) → U → E)
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E) (q v : Clock) (u : U) :
    clockAugmentedDynamicsDerivative F DF q u v =
      ((v.2, q.2 • DF q.1 u v.1 + v.2 • F q.1 u), 0) := rfl

@[simp]
theorem clockAugmentedRunningCostDerivative_apply (L : (ℝ × E) → U → ℝ)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ) (q v : Clock) (u : U) :
    clockAugmentedRunningCostDerivative L DL q u v =
      q.2 * DL q.1 u v.1 + v.2 * L q.1 u := rfl

theorem hasFDerivAt_clockAugmentedDynamics {F : (ℝ × E) → U → E}
    {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E} {q : Clock} {u : U}
    (hF : HasFDerivAt (F · u) (DF q.1 u) q.1) :
    HasFDerivAt (clockAugmentedDynamics (fun t x ↦ F (t,x)) · u)
      (clockAugmentedDynamicsDerivative F DF q u) q := by
  let fw := snd ℝ (ℝ × E) ℝ
  let fz := fst ℝ (ℝ × E) ℝ
  have hw : HasFDerivAt fw fw q := fw.hasFDerivAt
  have hfz : HasFDerivAt fz fz q := fz.hasFDerivAt
  have h := (hw.prodMk (hw.smul (hF.comp q hfz))).prodMk (hasFDerivAt_const (0 : ℝ) q)
  exact h

theorem hasFDerivAt_clockAugmentedRunningCost {L : (ℝ × E) → U → ℝ}
    {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ} {q : Clock} {u : U}
    (hL : HasFDerivAt (L · u) (DL q.1 u) q.1) :
    HasFDerivAt (clockAugmentedRunningCost L · u)
      (clockAugmentedRunningCostDerivative L DL q u) q := by
  let fw := snd ℝ (ℝ × E) ℝ
  let fz := fst ℝ (ℝ × E) ℝ
  have hw : HasFDerivAt fw fw q := fw.hasFDerivAt
  have hfz : HasFDerivAt fz fz q := fz.hasFDerivAt
  exact hw.smul (hL.comp q hfz)

section Continuous

variable [TopologicalSpace U]

theorem continuous_clockAugmentedDynamicsDerivative {F : (ℝ × E) → U → E}
    {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF)) :
    Continuous (Function.uncurry (clockAugmentedDynamicsDerivative F DF)) := by
  let fw := snd ℝ (ℝ × E) ℝ
  let fz := fst ℝ (ℝ × E) ℝ
  have hp : Continuous (fun z : Clock × U ↦ (z.1.1,z.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have hd : Continuous (fun z : Clock × U ↦ z.1.2 • (DF z.1.1 z.2).comp fz) :=
    continuous_fst.snd.smul ((hDF.comp hp).clm_comp continuous_const)
  have hw : Continuous (fun z : Clock × U ↦ fw.smulRight (F z.1.1 z.2)) :=
    ((smulRightL ℝ Clock E fw).continuous.comp (hF.comp hp))
  have h₁ : Continuous (fun z : Clock × U ↦ fw.prod
      (z.1.2 • (DF z.1.1 z.2).comp fz + fw.smulRight (F z.1.1 z.2))) :=
    (prodL ℝ).continuous.comp (continuous_const.prodMk (hd.add hw))
  exact (prodL ℝ).continuous.comp (h₁.prodMk continuous_const)

theorem continuous_clockAugmentedRunningCostDerivative {L : (ℝ × E) → U → ℝ}
    {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    (hL : Continuous (Function.uncurry L)) (hDL : Continuous (Function.uncurry DL)) :
    Continuous (Function.uncurry (clockAugmentedRunningCostDerivative L DL)) := by
  let fw := snd ℝ (ℝ × E) ℝ
  let fz := fst ℝ (ℝ × E) ℝ
  have hp : Continuous (fun z : Clock × U ↦ (z.1.1,z.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have hd : Continuous (fun z : Clock × U ↦ z.1.2 • (DL z.1.1 z.2).comp fz) :=
    continuous_fst.snd.smul ((hDL.comp hp).clm_comp continuous_const)
  have hw : Continuous (fun z : Clock × U ↦ fw.smulRight (L z.1.1 z.2)) :=
    ((smulRightL ℝ Clock ℝ fw).continuous.comp (hL.comp hp))
  exact hd.add hw

end Continuous

section Coordinate

local notation "ClockDual" => Clock →L[ℝ] ℝ
local notation "PhysicalEndpoints" => (ℝ × E) × (ℝ × E)

/-- Remove the two duration coordinates from the endpoint pair. -/
noncomputable def clockEndpointProjection : Clock × Clock →L[ℝ] PhysicalEndpoints :=
  ((fst ℝ (ℝ × E) ℝ).comp (fst ℝ Clock Clock)).prod
    ((fst ℝ (ℝ × E) ℝ).comp (snd ℝ Clock Clock))

@[simp]
theorem clockEndpointProjection_apply (v : Clock × Clock) :
    clockEndpointProjection v = (v.1.1, v.2.1) := rfl

theorem clockEndpointProjection_surjective :
    Function.Surjective (clockEndpointProjection (E := E)) := by
  intro v
  exact ⟨((v.1, 0), (v.2, 0)), Prod.eta _⟩

/-- Restrict a clock-system covector to physical state directions. -/
noncomputable def clockSpatialCovector : ClockDual →L[ℝ] (E →L[ℝ] ℝ) :=
  (compL ℝ E Clock ℝ).flip ((inl ℝ (ℝ × E) ℝ).comp (inr ℝ ℝ E))

@[simp]
theorem clockSpatialCovector_apply_apply (P : ClockDual) (v : E) :
    clockSpatialCovector P v = P ((0, v), 0) := rfl

theorem clockCovector_split (P : ClockDual) (v : Clock) :
    P v = P ((1, 0), 0) * v.1.1 + clockSpatialCovector P v.1.2 + P ((0, 0), 1) * v.2 := by
  have he : v = v.1.1 • (((1, 0), 0) : Clock) + ((0, v.1.2), 0) +
      v.2 • (((0, 0), 1) : Clock) := by
    rcases v with ⟨⟨t, x⟩, w⟩
    simp
  nth_rw 1 [he]
  simp only [map_add, map_smul, smul_eq_mul, clockSpatialCovector_apply_apply]
  ring

/-- Scalar minimization Hamiltonian in the clock-augmented coordinates. -/
def clockHamiltonian (c : ℝ) (L : (ℝ × E) → U → ℝ) (F : (ℝ × E) → U → E)
    (q : Clock) (P : ClockDual) (u : U) : ℝ :=
  c * clockAugmentedRunningCost L q u - P (clockAugmentedDynamics (fun t x ↦ F (t,x)) q u)

theorem clockHamiltonian_eq (c : ℝ) (L : (ℝ × E) → U → ℝ) (F : (ℝ × E) → U → E)
    (q : Clock) (P : ClockDual) (u : U) :
    clockHamiltonian c L F q P u =
      q.2 * (controlHamiltonian c L F (q.1, clockSpatialCovector P) u - P ((1,0),0)) := by
  unfold clockHamiltonian clockAugmentedRunningCost
  rw [clockCovector_split P (clockAugmentedDynamics (fun t x ↦ F (t,x)) q u)]
  simp only [clockAugmentedDynamics, map_smul, smul_eq_mul, mul_zero, add_zero]
  unfold controlHamiltonian
  ring

/-- Derivative of the clock Hamiltonian in the augmented state. -/
noncomputable def clockHamiltonianStateDerivative (c : ℝ)
    (L : (ℝ × E) → U → ℝ) (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (q : Clock) (P : ClockDual) (u : U) : ClockDual :=
  c • clockAugmentedRunningCostDerivative L DL q u -
    P.comp (clockAugmentedDynamicsDerivative F DF q u)

private theorem clockHamiltonianStateDerivative_apply (c : ℝ)
    (L : (ℝ × E) → U → ℝ) (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (q v : Clock) (P : ClockDual) (u : U) :
    clockHamiltonianStateDerivative c L DL F DF q P u v =
      q.2 * (c * DL q.1 u v.1 - clockSpatialCovector P (DF q.1 u v.1)) +
        v.2 * (controlHamiltonian c L F (q.1, clockSpatialCovector P) u - P ((1,0),0)) := by
  simp only [clockHamiltonianStateDerivative, sub_apply, smul_apply, smul_eq_mul, comp_apply,
    clockAugmentedRunningCostDerivative_apply, clockAugmentedDynamicsDerivative_apply]
  rw [clockCovector_split P ((v.2, q.2 • DF q.1 u v.1 + v.2 • F q.1 u), 0)]
  simp only [map_add, map_smul, smul_eq_mul, mul_zero, add_zero]
  unfold controlHamiltonian
  ring

theorem clockHamiltonianStateDerivative_time (c : ℝ)
    (L : (ℝ × E) → U → ℝ) (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (q : Clock) (P : ClockDual) (u : U) :
    clockHamiltonianStateDerivative c L DL F DF q P u ((1,0),0) =
      q.2 * controlHamiltonianTimeDerivative c DL DF q.1 (clockSpatialCovector P) u := by
  rw [clockHamiltonianStateDerivative_apply]
  simp [controlHamiltonianTimeDerivative]

theorem clockHamiltonianStateDerivative_duration (c : ℝ)
    (L : (ℝ × E) → U → ℝ) (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (q : Clock) (P : ClockDual) (u : U) :
    clockHamiltonianStateDerivative c L DL F DF q P u ((0,0),1) =
      controlHamiltonian c L F (q.1, clockSpatialCovector P) u - P ((1,0),0) := by
  rw [clockHamiltonianStateDerivative_apply]
  have hzero : ((0,0) : ℝ × E) = 0 := rfl
  have hzero' : ((0,0) : Clock) = 0 := rfl
  simp [hzero, hzero']

theorem clockHamiltonianStateDerivative_state (c : ℝ)
    (L : (ℝ × E) → U → ℝ) (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (q : Clock) (P : ClockDual) (u : U) :
    clockSpatialCovector (clockHamiltonianStateDerivative c L DL F DF q P u) =
      q.2 • controlHamiltonianStateDerivative c DL DF q.1 (clockSpatialCovector P) u := by
  apply ContinuousLinearMap.ext
  intro v
  rw [clockSpatialCovector_apply_apply, clockHamiltonianStateDerivative_apply]
  simp [controlHamiltonianStateDerivative, smul_eq_mul]

end Coordinate


end OptimalControl

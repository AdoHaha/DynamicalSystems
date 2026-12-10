/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.FrozenBolzaPhysicalPMP

open Set Filter MeasureTheory ContinuousLinearMap OptimalControl
open scoped RealInnerProductSpace

namespace FrozenBolzaPhysicalRegression

private abbrev Y := BolzaMayerState ℝ
private abbrev Dual := ℝ →L[ℝ] ℝ

private theorem htime : (1 : ℝ) ≤ 2 := by norm_num

private noncomputable def lifted : C(Icc (1 : ℝ) 2, Y) :=
  ⟨fun t ↦ WithLp.toLp 2 (2 - (t : ℝ), 1),
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp
      ((continuous_const.sub continuous_subtype_val).prodMk continuous_const)⟩

@[simp] private theorem lifted_fst (t : Icc (1 : ℝ) 2) : (lifted t).fst = 2 - (t : ℝ) := rfl

@[simp] private theorem lifted_snd (t : Icc (1 : ℝ) 2) : (lifted t).snd = 1 := rfl

private noncomputable def drift : Y →L[ℝ] Y := bolzaMayerJacobian 0 (ContinuousLinearMap.id ℝ ℝ)

private theorem adjoint_value (s : Icc (1 : ℝ) 2) :
    -(drift.adjoint (lifted s)) = WithLp.toLp 2 (-1, 0) := by
  apply ext_inner_right (𝕜 := ℝ)
  intro v
  rw [inner_neg_left, adjoint_inner_left]
  simp [drift, WithLp.prod_inner_apply]

/-- A nonzero running-cost derivative gives an increasing maximizing state
covector on a shifted interval. The fixed-initial, free-terminal condition
makes the terminal covector zero. -/
theorem projected_runningCost_adjoint :
    ∃ costate : ℝ → Dual, AbsolutelyContinuousOnInterval costate 1 2 ∧
      costate 1 1 = -1 ∧ costate 2 = 0 ∧
      ∀ᵐ t : ℝ, t ∈ Icc (1 : ℝ) 2 → HasDerivAt costate (ContinuousLinearMap.id ℝ ℝ) t := by
  let g : (ℝ × ℝ) →L[ℝ] ℝ := 0
  let G := fst ℝ ℝ ℝ
  have hend : (lifted ⟨1, left_mem_Icc.mpr htime⟩, lifted ⟨2, right_mem_Icc.mpr htime⟩) ∈
      bolzaMayerMultiplierEndpoints (g.comp bolzaPhysicalEndpoints + bolzaCostIncrement)
        (G.comp bolzaPhysicalEndpoints) := by
    refine ⟨by norm_num, fun z hz ↦ ?_⟩
    change z.1.fst = 0 at hz
    norm_num [WithLp.prod_inner_apply, Real.inner_apply, hz, g, bolzaCostIncrement]
  have hsol (t : Icc (1 : ℝ) 2) : lifted t = lifted ⟨1, left_mem_Icc.mpr htime⟩ +
      ∫ s in (1 : ℝ)..(t : ℝ), (-drift.adjoint) (lifted (projIcc 1 2 htime s)) := by
    simp only [neg_apply, adjoint_value, intervalIntegral.integral_const]
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
    change (2 - (t : ℝ), 1) = ((2 - 1) + ((t : ℝ) - 1) * (-1), 1 + ((t : ℝ) - 1) * 0)
    exact Prod.ext (by ring) (by ring)
  obtain ⟨_, _, _, _, hAC, hder, hterminal⟩ :=
    bolzaMayerAdjoint_physicalProjection htime (fun _ ↦ 0) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
      (J := fun _ ↦ drift) intervalIntegrable_const (Eventually.of_forall fun _ ↦ rfl)
    g G lifted (fun _ hz ↦ by simpa using congrArg WithLp.snd hz) hend hsol
  let costate (t : ℝ) := bolzaMaximizingStateCovector (lifted (projIcc 1 2 htime t))
  refine ⟨costate, hAC, ?_, ?_, ?_⟩
  · norm_num [costate, projIcc_of_mem htime (left_mem_Icc.mpr htime), Real.inner_apply]
  · apply ContinuousLinearMap.ext
    intro v
    have h : -(costate 2 v) = 0 := by simp [costate]
    exact neg_eq_zero.mp h
  · filter_upwards [hder] with t ht htI
    have h := ht htI
    simpa [costate, projIcc_of_mem htime (left_mem_Icc.mpr htime)] using h

#print axioms projected_runningCost_adjoint
#print axioms exists_physicalBolzaPMP_of_bolzaMinimum_cutoffData
#print axioms IsFiniteRelaxedBolzaMaximumPrinciple.ae_atoms_maximize

end FrozenBolzaPhysicalRegression

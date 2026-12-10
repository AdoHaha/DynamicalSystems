/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.NonlinearPathConstraintNormality

/-! Exact endpoint correction for differentiable families of admissible paths. -/

@[expose] public section

open Set Filter ContinuousLinearMap
open scoped Topology

namespace OptimalControl

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The expected derivative of a radial variation with independent correction parameters. -/
def pathCorrectionDerivative (d : X) (R : Y →L[ℝ] X) : (ℝ × Y) →L[ℝ] X :=
  ((1 : ℝ →L[ℝ] ℝ).smulRight d).comp (fst ℝ ℝ Y) + R.comp (snd ℝ ℝ Y)

@[simp] theorem pathCorrectionDerivative_apply (d : X) (R : Y →L[ℝ] X) (z : ℝ × Y) :
    pathCorrectionDerivative d R z = z.1 • d + R z.2 := by
  simp [pathCorrectionDerivative]

/-- A differentiable trajectory family is admissible at every nearby parameter with
nonnegative radial coordinate. The correction coordinates can vary on both sides of zero.
For relaxed dynamics, `S` can require a witness that is a probability occupation law. -/
def HasTwoSidedPathCorrection (S : Set X) (x d : X) (R : Y →L[ℝ] X) : Prop :=
  ∃ solve : ℝ × Y → X, solve 0 = x ∧
    HasStrictFDerivAt solve (pathCorrectionDerivative d R) 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℝ × Y), 0 ≤ z.1 → solve z ∈ S

variable [FiniteDimensional ℝ Y]

/-- The correction parameters restore the nonlinear terminal equality along a genuine
one-sided comparison without changing its tangent velocity. -/
theorem HasTwoSidedPathCorrection.exists_endpointLevel_curve
    {S : Set X} {x d : X} {R : Y →L[ℝ] X} (hslice : HasTwoSidedPathCorrection S x d R)
    {H : X → Y} {DH : X →L[ℝ] Y} (hH : HasStrictFDerivAt H DH x)
    (hR : ∀ y, DH (R y) = y) (hd : DH d = 0) :
    ∃ γ : ℝ → X, γ 0 = x ∧ HasDerivAt γ d 0 ∧
      ∀ᶠ s in 𝓝[Ioi 0] 0, γ s ∈ S ∧ H (γ s) = H x := by
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  obtain ⟨solve, hbase, hsolve, hmem⟩ := hslice
  have hDH : DH.comp (pathCorrectionDerivative d R) = snd ℝ ℝ Y := by
    apply ContinuousLinearMap.ext
    intro z
    simp [hd, hR]
  have heq : HasStrictFDerivAt (fun z : ℝ × Y ↦ H (solve z))
      (snd ℝ ℝ Y) (0 : ℝ × Y) := by
    have h := (show HasStrictFDerivAt H DH (solve 0) by rwa [hbase]).comp 0 hsolve
    simpa only [Function.comp_def, hDH] using h
  obtain ⟨β, hβ₀, hβ, hβH⟩ := OptimalControl.exists_endpointLevel_curve heq
    (fun y ↦ ⟨(0, y), rfl⟩) (d := ((1, 0) : ℝ × Y)) rfl
  have htangent : HasDerivAt (fun s : ℝ ↦ solve (β s)) d 0 := by
    have hh := (show HasFDerivAt solve (pathCorrectionDerivative d R) (β 0) by
      rw [hβ₀]
      exact hsolve.hasFDerivAt).comp_hasDerivAt 0 hβ
    simpa only [Function.comp_def, pathCorrectionDerivative_apply, one_smul, map_zero, add_zero]
      using hh
  let r (t : ℝ) := (β t).1
  have hr₀ : r 0 = 0 := by simp [r, hβ₀]
  have hr : HasDerivAt r 1 0 := (fst ℝ ℝ Y).hasFDerivAt.comp_hasDerivAt 0 hβ
  have hrclose : ∀ᶠ t in 𝓝 (0 : ℝ), ‖r t - t‖ ≤ (1 / 2 : ℝ) * ‖t‖ := by
    simpa only [hr₀, sub_zero, smul_eq_mul, mul_one] using
      hr.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hrpos : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, 0 ≤ r t := by
    filter_upwards [self_mem_nhdsWithin, hrclose.filter_mono nhdsWithin_le_nhds] with t ht hb
    have ht₀ : 0 < t := ht
    rw [Real.norm_eq_abs, Real.norm_of_nonneg ht₀.le] at hb
    linarith [(abs_le.mp hb).1]
  have hβlim : Tendsto β (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (0 : ℝ × Y)) := by
    simpa only [hβ₀] using hβ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨fun s ↦ solve (β s), ?_, htangent, ?_⟩
  · change solve (β 0) = x
    rw [hβ₀, hbase]
  · filter_upwards [hβH.filter_mono nhdsWithin_le_nhds, hβlim.eventually hmem, hrpos]
      with h he hm hp
    exact ⟨hm hp, by simpa only [hbase] using he⟩

end OptimalControl

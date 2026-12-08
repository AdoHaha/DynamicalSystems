/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedHamiltonianBalance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

/-!
# Projection of the relaxed clock costates

The endpoint transversality for the clock-augmented problem reduces to the
physical orthogonality identity in Berkovitz and Medhin (2012), Equation (6.3.26).
The convention is minimization with (H = c L - p f).

Independently free duration coordinates in the two endpoint tangents force
the duration costate to vanish at both endpoints. The adjoint equations and
Hamiltonian balance then identify the clock costate with the continuous
Hamiltonian representative. This also transfers multiplier nontriviality to
the physical multipliers.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Interval Topology NNReal

namespace OptimalControl

private theorem clockDurationCostates_eq
    {m avg α β : ℝ → ℝ}
    (havg : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) 1 → avg r = m r)
    (hconst : ∀ s ∈ Icc (0 : ℝ) 1, α s - m s = α 0 - m 0)
    (hβ : ∀ s ∈ Icc (0 : ℝ) 1, β s = β 0 + ∫ r in (0 : ℝ)..s, (avg r - α r))
    (hβ₀ : β 0 = 0) (hβ₁ : β 1 = 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, α s = m s ∧ β s = 0 := by
  have hlin (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : β s = β 0 + s * (m 0 - α 0) := by
    rw [hβ s hs]
    congr 1
    have hi : (∫ r in (0 : ℝ)..s, (avg r - α r)) = ∫ _r in (0 : ℝ)..s, (m 0 - α 0) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [havg] with r hr hrs
      have hrI : r ∈ Icc (0 : ℝ) 1 := by
        have hmem := uIoc_subset_uIcc hrs
        rw [uIcc_of_le hs.1] at hmem
        exact ⟨hmem.1, hmem.2.trans hs.2⟩
      rw [hr hrI]
      linarith [hconst r hrI]
    rw [hi, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hc : α 0 = m 0 := by
    have h := hlin 1 (by simp)
    linarith
  intro s hs
  constructor
  · linarith [hconst s hs]
  · simp [hlin s hs, hβ₀, hc]

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
  [MeasurableSpace U] [BorelSpace U]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Endpoints" => (ℝ × E) × (ℝ × E)

/-- Translate the augmented adjoint equations and endpoint tangent relation
into the physical endpoint transversality of BM (6.3.26). Assumptions are
the necessary-condition data of the augmented problem in physical coordinates.
The endpoint Hamiltonian is the compact pointwise minimum. -/
theorem relaxedClockEndpointOrthogonality (c a d : ℝ) (hd : 0 < d)
    {L : (ℝ × E) → U → ℝ} {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    {F : (ℝ × E) → U → E} {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E}
    (hL : Continuous (Function.uncurry L)) (hDL : Continuous (Function.uncurry DL))
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hL' : ∀ z u, HasFDerivAt (L · u) (DL z u) z)
    (hF' : ∀ z u, HasFDerivAt (F · u) (DF z u) z)
    {x : ℝ → E} {p : ℝ → Dual} {α β : ℝ → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 1) (hp : AbsolutelyContinuousOnInterval p 0 1)
    (μ : ℝ → Measure U) [∀ t, IsProbabilityMeasure (μ t)]
    (hx' : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt x (d • ∫ u, F (a + d * s, x s) u ∂μ s) s)
    (hp' : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt p (d • ∫ u, controlHamiltonianStateDerivative c DL DF
        (a + d * s, x s) (p s) u ∂μ s) s)
    (hmin : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ∀ u,
      (∫ v, controlHamiltonian c L F ((a + d * s, x s), p s) v ∂μ s) ≤
        controlHamiltonian c L F ((a + d * s, x s), p s) u)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s = α 0 + ∫ r in (0 : ℝ)..s,
      d * ∫ u, controlHamiltonianTimeDerivative c DL DF (a + d * r, x r) (p r) u ∂μ r)
    (hβ : ∀ s ∈ Icc (0 : ℝ) 1, β s = β 0 + ∫ r in (0 : ℝ)..s,
      ((∫ u, controlHamiltonian c L F ((a + d * r, x r), p r) u ∂μ r) - α r))
    (tangent : Submodule ℝ Endpoints) (dg : Endpoints →L[ℝ] ℝ)
    (hTan : ∀ η ∈ tangent, ∀ dw₀ dw₁ : ℝ,
      α 0 * η.1.1 + p 0 η.1.2 - α 1 * η.2.1 - p 1 η.2.2 +
        β 0 * dw₀ - β 1 * dw₁ - c * dg η = 0)
    (hNontrivial : ¬ (c = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, p s = 0 ∧ α s = 0 ∧ β s = 0)) :
    let m := fun s ↦ sInf (Set.range (controlHamiltonian c L F ((a + d * s, x s), p s)))
    (∀ s ∈ Icc (0 : ℝ) 1, α s = m s ∧ β s = 0) ∧
    (∀ η ∈ tangent, m 0 * η.1.1 + p 0 η.1.2 - m 1 * η.2.1 - p 1 η.2.2 -
      c * dg η = 0) ∧
    ¬ (c = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, p s = 0) := by
  let τ : ℝ → ℝ := fun s ↦ a + d * s
  let m := fun s ↦ sInf (Set.range (controlHamiltonian c L F ((τ s, x s), p s)))
  have hτL : LipschitzWith ⟨d, hd.le⟩ τ := LipschitzWith.of_dist_le_mul fun s r ↦ by
    change dist (a + d * s) (a + d * r) ≤ d * dist s r
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hd]
  have hτ : AbsolutelyContinuousOnInterval τ 0 1 :=
    hτL.lipschitzOnWith.absolutelyContinuousOnInterval
  have hτ' : ∀ᵐ s : ℝ, s ∈ uIcc (0 : ℝ) 1 → HasDerivAt τ d s :=
    Eventually.of_forall fun s _ ↦ by
      simpa only [τ, id_eq, mul_one] using ((hasDerivAt_id s).const_mul d).const_add a
  have he := relaxedHamiltonian_balance_clock (τ := τ) (v := fun _ ↦ d)
    c 0 1 hL hDL hF hDF hL' hF' hτ hx hp μ hτ'
    (by simpa only [uIcc_of_le zero_le_one] using hx')
    (by simpa only [uIcc_of_le zero_le_one] using hp')
    (by simpa only [uIcc_of_le zero_le_one] using hmin)
  have hconst (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : α s - m s = α 0 - m 0 := by
    have h := he.2.2.2 s (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs)
    change m s = m 0 + ∫ r in (0 : ℝ)..s, d *
      ∫ u, controlHamiltonianTimeDerivative c DL DF (a + d * r, x r) (p r) u ∂μ r at h
    linarith [hα s hs]
  have hβ₀ : β 0 = 0 := by
    simpa using hTan 0 (Submodule.zero_mem tangent) 1 0
  have hβ₁ : β 1 = 0 := by
    simpa using hTan 0 (Submodule.zero_mem tangent) 0 1
  have havg : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) 1 →
      (∫ u, controlHamiltonian c L F ((τ r, x r), p r) u ∂μ r) = m r := by
    simpa only [uIcc_of_le zero_le_one] using he.2.1
  have hproj := clockDurationCostates_eq havg hconst hβ hβ₀ hβ₁
  refine ⟨hproj, ?_, ?_⟩
  · intro η hη
    have hh := hTan η hη 0 0
    change m 0 * η.1.1 + p 0 η.1.2 - m 1 * η.2.1 - p 1 η.2.2 - c * dg η = 0
    simpa only [(hproj 0 (by simp)).1, (hproj 1 (by simp)).1, mul_zero, add_zero, sub_zero]
      using hh
  · rintro ⟨hc, hzero⟩
    apply hNontrivial
    refine ⟨hc, fun s hs ↦ ⟨hzero s hs, ?_, (hproj s hs).2⟩⟩
    rw [(hproj s hs).1]
    have heq : controlHamiltonian c L F ((τ s, x s), p s) = fun _ ↦ 0 := by
      funext u
      change c * L (τ s, x s) u - p s (F (τ s, x s) u) = 0
      rw [hc, hzero s hs]
      simp
    simp [m, heq]

end OptimalControl

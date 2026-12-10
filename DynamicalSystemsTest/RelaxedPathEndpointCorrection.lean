/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedPathEndpointCorrection

/-! Curved terminal equality with a one-sided radial direction. -/

open Set Filter ContinuousLinearMap OptimalControl
open scoped Topology

namespace DynamicalSystemsTest.RelaxedPathEndpointCorrection

private abbrev X := ℝ × ℝ
private def restriction : Set X := {z | 0 ≤ z.1}
private def endpoint (z : X) : ℝ := z.2 - z.1 * z.1
private def correction : ℝ →L[ℝ] X := inr ℝ ℝ ℝ

/-- The corrected path stays in the radial half-space and follows the exact parabola.
Its derivative retains the original horizontal radial velocity. -/
theorem exists_curved_endpointLevel_radial_curve :
    ∃ γ : ℝ → X, γ 0 = 0 ∧ HasDerivAt γ (1, 0) 0 ∧
      ∀ᶠ h in 𝓝[Ioi (0 : ℝ)] 0, 0 ≤ (γ h).1 ∧ (γ h).2 = (γ h).1 * (γ h).1 := by
  have hslice : HasTwoSidedPathCorrection restriction 0 (1, 0) correction := by
    have heq : pathCorrectionDerivative (1, 0) correction = ContinuousLinearMap.id ℝ X := by
      apply ContinuousLinearMap.ext
      rintro ⟨a, b⟩
      simp [correction]
    refine ⟨id, rfl, heq ▸ ?_, Eventually.of_forall fun _ h ↦ h⟩
    exact hasStrictFDerivAt_id _
  have he : HasStrictFDerivAt endpoint (snd ℝ ℝ ℝ) (0 : X) := by
    have h₁ := (fst ℝ ℝ ℝ).hasStrictFDerivAt (x := (0 : X))
    have h₂ := (snd ℝ ℝ ℝ).hasStrictFDerivAt (x := (0 : X))
    have hh := h₂.sub (h₁.mul h₁)
    change HasStrictFDerivAt ((Prod.snd : X → ℝ) - Prod.fst * Prod.fst) (snd ℝ ℝ ℝ) 0
    simpa using hh
  obtain ⟨γ, hz, hd, heq⟩ := hslice.exists_endpointLevel_curve he (fun _ ↦ rfl) rfl
  refine ⟨γ, hz, hd, heq.mono fun h hh ↦ ⟨hh.1, ?_⟩⟩
  exact sub_eq_zero.mp (by simpa [endpoint] using hh.2)

#print axioms exists_curved_endpointLevel_radial_curve

end DynamicalSystemsTest.RelaxedPathEndpointCorrection

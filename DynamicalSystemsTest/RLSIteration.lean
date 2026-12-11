/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.ParameterAdaptation.RLSIteration

/-! # Noiseless scalar identification from a wrong initial estimate -/

open ParameterAdaptation Matrix

namespace RLSExample

private abbrev Scalar := Fin 1 → ℝ

private def sample (_ : ℕ) : Scalar := fun _ ↦ 1

/-- Starting at zero, a measurement of two halves the estimation error at the first
sample. The inverse gain increases by one at every step. -/
theorem scalar_recursion (k : ℕ) :
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y := fun _ : ℕ ↦ (2 : ℝ)
    let θ : Scalar := fun _ ↦ 2
    paramError θ (rlsEstimate F sample y 0 1) 0 = 1 ∧
      (rlsGain F sample k).PosDef ∧
      0 < 1 + sample k ⬝ᵥ (rlsGain F sample k *ᵥ sample k) ∧
      (rlsGain F sample k)⁻¹ 0 0 = 1 + k := by
  intro F y θ
  have hp : F.PosDef := PosDef.one
  have hy : ∀ i, y i = predictedOutput θ (sample i) := by
    intro i
    simp [y, θ, predictedOutput, sample, dotProduct]
  refine ⟨?_, rlsGain_posDef hp _ _, rlsGain_denominator_pos hp _ _, ?_⟩
  · have step := rlsEstimate_error_succ (F₀ := F) sample y θ 0 hy 0
    dsimp only [Nat.zero_add] at step
    rw [step]
    norm_num [rlsEstimate, rlsGain, F, θ, paramError, sample, dotProduct]
  · rw [rlsGain_inverse hp]
    simp [F, sample, vecMulVec]

end RLSExample

#print axioms ParameterAdaptation.rlsGain_inverse
#print axioms ParameterAdaptation.rlsEstimate_normalization
#print axioms RLSExample.scalar_recursion

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.ParameterAdaptation.RLS
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Recursive least squares along a measurement sequence

The gain and estimate use the same regressor at each sample. The algorithm only sees the
measured output. The noiseless model is needed for the parameter-error recursion, while the
gain remains positive definite for arbitrary data. See Landau et al., *Adaptive Control*,
second edition, chapter 3.
-/

@[expose] public noncomputable section

open Matrix

namespace ParameterAdaptation

variable {n : ℕ}

local notation "Vec" => Fin n → ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- The normalization in the RLS update is at least one, even for a zero regressor. -/
theorem rlsDenominator_ge_one {F : Mat} (hF : F.PosDef) (φ : Vec) :
    1 ≤ 1 + φ ⬝ᵥ (F *ᵥ φ) := by
  apply le_add_of_nonneg_right
  simpa using hF.posSemidef.dotProduct_mulVec_nonneg φ

private theorem update_mul_information {F : Mat} (hF : F.PosDef) (φ : Vec) :
    rlsGainUpdate F φ * (F⁻¹ + vecMulVec φ φ) = 1 := by
  have hd := (lt_of_lt_of_le zero_lt_one (rlsDenominator_ge_one hF φ)).ne'
  have hinv := Matrix.mul_nonsing_inv F ((Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit)
  let D := vecMulVec φ φ
  have hD : D * (F * D) = (φ ⬝ᵥ (F *ᵥ φ)) • D := by
    unfold D
    rw [mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have h : F * D * F * (F⁻¹ + D) = (1 + φ ⬝ᵥ (F *ᵥ φ)) • (F * D) := by
    rw [Matrix.mul_assoc, Matrix.mul_add, hinv, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_assoc, hD, Matrix.mul_smul, add_smul, one_smul]
  unfold rlsGainUpdate
  rw [Matrix.sub_mul, Matrix.smul_mul, h, inv_smul_smul₀ hd, Matrix.mul_add, hinv]
  exact add_sub_cancel_right _ _

/-- Adding the measured rank-one information is the inverse of the actual gain update. -/
theorem rlsGainUpdate_inverse {F : Mat} (hF : F.PosDef) (φ : Vec) :
    (rlsGainUpdate F φ)⁻¹ = F⁻¹ + vecMulVec φ φ :=
  Matrix.inv_eq_right_inv (update_mul_information hF φ)

/-- A positive definite starting gain stays positive definite at one sample. -/
theorem rlsGainUpdate_posDef {F : Mat} (hF : F.PosDef) (φ : Vec) :
    (rlsGainUpdate F φ).PosDef := by
  have hD : (vecMulVec φ φ).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star φ
  rw [← Matrix.inv_eq_left_inv (update_mul_information hF φ)]
  exact (hF.inv.add_posSemidef hD).inv

/-- Gain before processing sample `k`. -/
def rlsGain (F₀ : Mat) (φ : ℕ → Vec) : ℕ → Mat
  | 0 => F₀
  | k + 1 => rlsGainUpdate (rlsGain F₀ φ k) (φ k)

/-- Estimate before processing sample `k`, driven by observed data `y`. -/
def rlsEstimate (F₀ : Mat) (φ : ℕ → Vec) (y : ℕ → ℝ) (initial : Vec) : ℕ → Vec
  | 0 => initial
  | k + 1 =>
    let θ := rlsEstimate F₀ φ y initial k
    rlsStep (rlsGain F₀ φ k) (φ k) (aprioriError (y k) θ (φ k)) θ

variable {F₀ : Matrix (Fin n) (Fin n) ℝ} (hF : F₀.PosDef) (φ : ℕ → Fin n → ℝ)

include hF

/-- Positivity is an invariant, without any excitation hypothesis. -/
theorem rlsGain_posDef (k : ℕ) : (rlsGain F₀ φ k).PosDef := by
  induction k with
  | zero => exact hF
  | succ k ih => exact rlsGainUpdate_posDef ih (φ k)

/-- Every computed denominator is strictly positive. -/
theorem rlsGain_denominator_pos (k : ℕ) : 0 < 1 + φ k ⬝ᵥ (rlsGain F₀ φ k *ᵥ φ k) :=
  lt_of_lt_of_le zero_lt_one (rlsDenominator_ge_one (rlsGain_posDef hF φ k) _)

/-- The information matrix accumulates exactly one outer product per sample. -/
theorem rlsGain_inverse_succ (k : ℕ) :
    (rlsGain F₀ φ (k + 1))⁻¹ = (rlsGain F₀ φ k)⁻¹ + vecMulVec (φ k) (φ k) :=
  rlsGainUpdate_inverse (rlsGain_posDef hF φ k) (φ k)

/-- Closed information formula, useful for excitation bounds over consecutive samples. -/
theorem rlsGain_inverse (k : ℕ) :
    (rlsGain F₀ φ k)⁻¹ = F₀⁻¹ + ∑ j ∈ Finset.range k, vecMulVec (φ j) (φ j) := by
  induction k with
  | zero => simp [rlsGain]
  | succ k ih => rw [rlsGain_inverse_succ hF, ih, Finset.sum_range_succ, add_assoc]

/-- The measured posterior error is the normalized innovation at every step. -/
theorem rlsEstimate_normalization (y : ℕ → ℝ) (initial : Vec) (k : ℕ) :
    aposterioriError (y k) (rlsEstimate F₀ φ y initial (k + 1)) (φ k) =
      aprioriError (y k) (rlsEstimate F₀ φ y initial k) (φ k) *
        (1 + φ k ⬝ᵥ (rlsGain F₀ φ k *ᵥ φ k))⁻¹ := by
  rw [rlsEstimate]
  exact rls_normalization_apriori _ _ _ _ (rlsGain_denominator_pos hF φ k).ne'

omit hF in
/-- Under noiseless measurements, error evolution uses the current regressor projection. -/
theorem rlsEstimate_error_succ (y : ℕ → ℝ) (θ initial : Vec)
    (hy : ∀ k, y k = predictedOutput θ (φ k)) (k : ℕ) :
    let err := fun j ↦ paramError θ (rlsEstimate F₀ φ y initial j)
    let F := rlsGain F₀ φ k
    let ν := (err k ⬝ᵥ φ k) * (1 + φ k ⬝ᵥ (F *ᵥ φ k))⁻¹
    err (k + 1) = err k - F *ᵥ (ν • φ k) := by
  dsimp only
  rw [rlsEstimate]
  rw [rlsStep, paramError_paaStep, aprioriError, hy]
  simp only [predictedOutput, paramError, sub_dotProduct]

end ParameterAdaptation

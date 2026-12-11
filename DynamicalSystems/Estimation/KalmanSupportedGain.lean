/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Estimation.KalmanSmoothing

/-!
# Backward regression with singular prediction covariance

The normal equation determines a gain on the range of the predicted covariance.
Any extension off that range suffices. For positive definite predictions the gain
is unique and agrees with the inverse formula.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace DynamicalSystems.Estimation

variable {n : ℕ}

private theorem factor_of_kernel (S C : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ v, S *ᵥ v = 0 → C *ᵥ v = 0) : ∃ G, G * S = C := by
  let L := S.mulVecLin
  have hr : Function.Surjective L.rangeRestrict := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  obtain ⟨R, hR⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hr)
  obtain ⟨E, hE⟩ := R.exists_extend
  have hsection (v : Fin n → ℝ) : S *ᵥ E (S *ᵥ v) = S *ᵥ v := by
    have he : E (S *ᵥ v) = R (L.rangeRestrict v) :=
      DFunLike.congr_fun hE (L.rangeRestrict v)
    rw [he]
    exact congrArg Subtype.val (DFunLike.congr_fun hR (L.rangeRestrict v))
  refine ⟨C * LinearMap.toMatrix' E, Matrix.ext_of_mulVec_single fun i ↦ ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  apply sub_eq_zero.mp
  rw [← mulVec_sub]
  exact h _ (by rw [mulVec_sub, hsection, sub_self])

open Classical in
/-- An arbitrary linear extension of the backward gain from the supported subspace.
The fallback is unreachable for a covariance prediction from PSD data. -/
def rtsSupportedGain (A P S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if h : ∃ G, G * S = P * Aᵀ then h.choose else 0

private theorem supported_normal {A P S : Matrix (Fin n) (Fin n) ℝ}
    (h : ∃ G, G * S = P * Aᵀ) : rtsSupportedGain A P S * S = P * Aᵀ := by
  rw [rtsSupportedGain, dite_eq_left h]
  exact h.choose_spec

/-- PSD process and filtering covariances imply solvability even if the prediction
has zero eigenvalues. -/
theorem rtsSupportedGain_mul_prediction (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    let S := kalmanPredictionCovariance A Q P
    rtsSupportedGain A P S * S = P * Aᵀ := by
  intro S
  apply supported_normal
  apply factor_of_kernel
  intro v hv
  rw [← mulVec_mulVec, ← hp.dotProduct_mulVec_zero_iff]
  have hzero : v ⬝ᵥ (S *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  have hn := hp.dotProduct_mulVec_nonneg (Aᵀ *ᵥ v)
  have hm := hq.dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hn hm ⊢
  simp only [S, kalmanPredictionCovariance, add_mulVec, dotProduct_add,
    ← mulVec_mulVec] at hzero
  rw [← dotProduct_transpose_mulVec A] at hzero
  rw [dotProduct_comm (Aᵀ *ᵥ v)] at hn ⊢
  exact le_antisymm (by linarith) hn

/-- All solutions agree on the supported subspace. -/
theorem rtsGain_agree_on_range {S G H : Matrix (Fin n) (Fin n) ℝ}
    (h : G * S = H * S) {v : Fin n → ℝ} (hv : v ∈ LinearMap.range S.mulVecLin) :
    G *ᵥ v = H *ᵥ v := by
  obtain ⟨w, rfl⟩ := hv
  change G *ᵥ S *ᵥ w = H *ᵥ S *ᵥ w
  rw [mulVec_mulVec, h, mulVec_mulVec]

/-- On positive definite predictions the supported gain is exactly the classical gain. -/
theorem rtsSupportedGain_eq_rtsGain (A P S : Matrix (Fin n) (Fin n) ℝ) (hs : S.PosDef) :
    rtsSupportedGain A P S = rtsGain A P S := by
  have he := supported_normal (A := A) (P := P) (S := S)
    ⟨_, rtsGain_mul_prediction A P S hs⟩
  rw [rtsGain, ← he, Matrix.mul_assoc,
    mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hs.isUnit), Matrix.mul_one]

end DynamicalSystems.Estimation

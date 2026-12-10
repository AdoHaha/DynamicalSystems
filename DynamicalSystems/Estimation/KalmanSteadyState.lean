/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Estimation.KalmanRecursion
public import DynamicalSystems.OptimalControl.DiscreteRiccatiDetectability

/-!
# Stabilizing steady-state Kalman covariance

Discrete Riccati duality gives a positive semidefinite fixed point of the
Kalman covariance recursion and decay of the corresponding predictor error
transition. The covariance recursion converges to this fixed point from every
positive semidefinite initial covariance.
-/

@[expose] public noncomputable section

open Matrix Filter Topology

namespace DynamicalSystems.Estimation

variable {n m : ℕ}

/-- The deterministic transition of the prior error after correction and prediction. -/
def kalmanPredictorTransition (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A - A * kalmanMeasurementGain C P R * C

private theorem covarianceStep_eq_dualStep
    {A Q P : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hS : (innovationCovariance C P R).PosDef) :
    kalmanCovarianceStep A Q P C R = DiscreteLQR.step Aᵀ Cᵀ Q R P := by
  rw [kalmanCovarianceStep, kalmanPredictionCovariance, josephCovariance_eq_quadratic,
    kalmanMeasurementGain_mul_innovationCovariance C P R hS]
  rw [show P - kalmanMeasurementGain C P R * (C * P) -
      (P * Cᵀ) * (kalmanMeasurementGain C P R)ᵀ +
      (P * Cᵀ) * (kalmanMeasurementGain C P R)ᵀ =
      P - kalmanMeasurementGain C P R * (C * P) by abel]
  simp only [DiscreteLQR.step, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
    kalmanMeasurementGain, innovationCovariance, Matrix.mul_assoc]

private theorem priorCovariance_eq_dualStepIterate
    {A Q : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef) (k : ℕ) :
    kalmanPriorCovariance A Q P₀ C R k = (DiscreteLQR.step Aᵀ Cᵀ Q R)^[k] P₀ := by
  have hpsd (j : ℕ) : ((DiscreteLQR.step Aᵀ Cᵀ Q R)^[j] P₀).PosSemidef := by
    induction j with
    | zero => exact hP₀
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact DiscreteLQR.step_posSemidef hQ hR ih
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [kalmanPriorCovariance, ih, Function.iterate_succ_apply']
    exact covarianceStep_eq_dualStep (innovationCovariance_posDef C (hpsd k) hR)

private theorem predictorTransition_eq_dualTranspose
    {A P : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    kalmanPredictorTransition A C P R = (Aᵀ + Cᵀ * DiscreteLQR.gain Aᵀ Cᵀ R P)ᵀ := by
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hRt : Rᵀ = R := by simpa using hR.isHermitian.eq
  unfold kalmanPredictorTransition kalmanMeasurementGain innovationCovariance DiscreteLQR.gain
  simp [transpose_nonsing_inv, hPt, hRt, Matrix.neg_mul, Matrix.mul_neg, ← sub_eq_add_neg,
    Matrix.mul_assoc]

private theorem tendsto_transpose_powers {T : Matrix (Fin n) (Fin n) ℝ}
    (h : Tendsto (fun k : ℕ ↦ T ^ k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ Tᵀ ^ k) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, transpose_pow, transpose_zero] using
    (continuous_id.matrix_transpose.tendsto (0 : Matrix (Fin n) (Fin n) ℝ)).comp h

/-- Under the dual stabilizability and detectability hypotheses, every PSD initial prior
covariance converges to the same stabilizing fixed point. -/
theorem exists_stabilizing_kalmanPriorCovariance_forall_psd
    (A Q : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : DiscreteLQR.IsStateCostDetectable Aᵀ Q) (K : Matrix (Fin m) (Fin n) ℝ)
    (hstab : spectralRadius ℂ (DiscreteLQR.complexify (Aᵀ + Cᵀ * K)) < 1) :
    ∃ P, P.PosSemidef ∧ P = kalmanCovarianceStep A Q P C R ∧
      (∀ P₀, P₀.PosSemidef → Tendsto (kalmanPriorCovariance A Q P₀ C R) atTop (𝓝 P)) ∧
      Tendsto (fun k : ℕ ↦ kalmanPredictorTransition A C P R ^ k) atTop (𝓝 0) := by
  obtain ⟨P, hP, hD, hlim, _, hpow⟩ :=
    DiscreteLQR.exists_stabilizing_dare_of_detectable_schur_feedback Aᵀ Q Cᵀ R hQ hR hdet K hstab
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · exact (kalmanCovarianceStep_fixedPoint_iff_mheRiccati A Q P C R
      (innovationCovariance_posDef C hP hR)).2 ((mhe_dual_lqr A C Q R P).2 hD)
  · intro P₀ hP₀
    rw [show kalmanPriorCovariance A Q P₀ C R =
        (fun k ↦ (DiscreteLQR.step Aᵀ Cᵀ Q R)^[k] P₀) from
      funext (priorCovariance_eq_dualStepIterate hQ hR hP₀)]
    exact DiscreteLQR.tendsto_step_iterate_of_stabilizing_dare hQ hR hP hD hlim hpow hP₀
  · rw [predictorTransition_eq_dualTranspose hP hR]
    exact tendsto_transpose_powers hpow

/-- A Schur-stabilizable dual plant and detectability of its process weighting
give a stabilizing steady-state prior covariance. The fixed point is attained
as a limit of the actual covariance recursion initialized at zero. -/
theorem exists_stabilizing_kalmanPriorCovariance
    (A Q : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : DiscreteLQR.IsStateCostDetectable Aᵀ Q) (K : Matrix (Fin m) (Fin n) ℝ)
    (hstab : spectralRadius ℂ (DiscreteLQR.complexify (Aᵀ + Cᵀ * K)) < 1) :
    ∃ P, P.PosSemidef ∧ P = kalmanCovarianceStep A Q P C R ∧
      Tendsto (kalmanPriorCovariance A Q 0 C R) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ ↦ kalmanPredictorTransition A C P R ^ k) atTop (𝓝 0) := by
  obtain ⟨P, hP, hfix, hlim, hpow⟩ :=
    exists_stabilizing_kalmanPriorCovariance_forall_psd A Q C R hQ hR hdet K hstab
  exact ⟨P, hP, hfix, hlim 0 PosSemidef.zero, hpow⟩

/-- A limit common to all PSD initial covariances is the only PSD fixed point. -/
theorem kalmanPriorCovariance_fixedPoint_eq_of_forall_psd_tendsto
    {A Q P T : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ}
    (hlim : ∀ P₀, P₀.PosSemidef → Tendsto (kalmanPriorCovariance A Q P₀ C R) atTop (𝓝 P))
    (hT : T.PosSemidef) (hfix : T = kalmanCovarianceStep A Q T C R) : T = P := by
  have hconst (k : ℕ) : kalmanPriorCovariance A Q T C R k = T := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [kalmanPriorCovariance, ih] using hfix.symm
  have ht := hlim T hT
  rw [show kalmanPriorCovariance A Q T C R = (fun _ ↦ T) from funext hconst] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Stabilizing positive semidefinite fixed points of the Kalman covariance
recursion are unique. -/
theorem stabilizing_kalmanPriorCovariance_unique
    {A Q P T : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (hP : P.PosSemidef) (hT : T.PosSemidef)
    (hPfix : P = kalmanCovarianceStep A Q P C R)
    (hTfix : T = kalmanCovarianceStep A Q T C R)
    (hPpow : Tendsto (fun k : ℕ ↦ kalmanPredictorTransition A C P R ^ k) atTop (𝓝 0))
    (hTpow : Tendsto (fun k : ℕ ↦ kalmanPredictorTransition A C T R ^ k) atTop (𝓝 0)) :
    P = T := by
  apply DiscreteLQR.stabilizing_dare_unique hR hP hT (A := Aᵀ) (B := Cᵀ) (Q := Q)
  · exact (mhe_dual_lqr A C Q R P).1
      ((kalmanCovarianceStep_fixedPoint_iff_mheRiccati A Q P C R
        (innovationCovariance_posDef C hP hR)).1 hPfix)
  · exact (mhe_dual_lqr A C Q R T).1
      ((kalmanCovarianceStep_fixedPoint_iff_mheRiccati A Q T C R
        (innovationCovariance_posDef C hT hR)).1 hTfix)
  · simpa only [predictorTransition_eq_dualTranspose hP hR, transpose_transpose] using
      tendsto_transpose_powers hPpow
  · simpa only [predictorTransition_eq_dualTranspose hT hR, transpose_transpose] using
      tendsto_transpose_powers hTpow

end DynamicalSystems.Estimation

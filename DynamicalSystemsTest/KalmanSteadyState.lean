/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Estimation.KalmanSteadyState

open Matrix Filter DynamicalSystems.Estimation
open scoped Topology

private abbrev Scalar := Matrix (Fin 1) (Fin 1) ℝ

/-- A unit sensor stabilizes the predictor of the unstable scalar plant `A = 2`. -/
theorem unstable_scalar_has_stabilizing_kalmanPriorCovariance :
    ∃ P : Scalar, P.PosSemidef ∧ P = kalmanCovarianceStep 2 1 P (1 : Scalar) 1 ∧
      (∀ P₀ : Scalar, P₀.PosSemidef →
        Tendsto (kalmanPriorCovariance 2 1 P₀ (1 : Scalar) 1) atTop (𝓝 P)) ∧
      Tendsto (fun k : ℕ ↦ kalmanPredictorTransition 2 (1 : Scalar) P 1 ^ k) atTop (𝓝 0) := by
  have hdet : DiscreteLQR.IsStateCostDetectable ((2 : Scalar)ᵀ) 1 := by
    intro z v _ _ h
    simpa [DiscreteLQR.complexify] using h
  have hstab : spectralRadius ℂ (DiscreteLQR.complexify ((2 : Scalar)ᵀ + (1 : Scalar)ᵀ * (-2))) < 1 := by
    have hzero : DiscreteLQR.complexify (0 : Scalar) = 0 :=
      Matrix.map_zero (algebraMap ℝ ℂ) (map_zero _)
    rw [transpose_ofNat, transpose_one, one_mul, add_neg_cancel, hzero, spectrum.spectralRadius_zero]
    exact zero_lt_one
  exact exists_stabilizing_kalmanPriorCovariance_forall_psd 2 1 1 1
    PosSemidef.one PosDef.one hdet (-2) hstab

/-- Without process detectability on the dual system, two PSD starts can stay at distinct
fixed points even with an observable scalar plant. -/
theorem unstable_scalar_zero_processNoise_distinct_kalmanLimits :
    Tendsto (kalmanPriorCovariance 2 0 0 (1 : Scalar) 1) atTop (𝓝 0) ∧
    Tendsto (kalmanPriorCovariance 2 0 3 (1 : Scalar) 1) atTop (𝓝 3) := by
  have hzero : (0 : Scalar) = kalmanCovarianceStep 2 0 0 (1 : Scalar) 1 := by
    simp [kalmanCovarianceStep, kalmanPredictionCovariance, josephCovariance, kalmanMeasurementGain]
  have hthree : (3 : Scalar) = kalmanCovarianceStep 2 0 3 (1 : Scalar) 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    norm_num [hi, hj, kalmanCovarianceStep, kalmanPredictionCovariance, josephCovariance,
      kalmanMeasurementGain, innovationCovariance, Matrix.mul_apply, Matrix.one_apply,
      Matrix.ofNat_apply, Matrix.inv_subsingleton, Ring.inverse_eq_inv]
  have hconst (P : Scalar) (hP : P = kalmanCovarianceStep 2 0 P (1 : Scalar) 1) :
      kalmanPriorCovariance 2 0 P (1 : Scalar) 1 = fun _ ↦ P := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih => simpa only [kalmanPriorCovariance, ih] using hP.symm
  rw [hconst 0 hzero, hconst 3 hthree]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

#print axioms unstable_scalar_has_stabilizing_kalmanPriorCovariance
#print axioms unstable_scalar_zero_processNoise_distinct_kalmanLimits
#print axioms kalmanPriorCovariance_fixedPoint_eq_of_forall_psd_tendsto
#print axioms stabilizing_kalmanPriorCovariance_unique
#print axioms errorNoiseOrthogonality_of_whiteNoise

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
      Tendsto (kalmanPriorCovariance 2 1 0 (1 : Scalar) 1) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ ↦ kalmanPredictorTransition 2 (1 : Scalar) P 1 ^ k) atTop (𝓝 0) := by
  have hdet : DiscreteLQR.IsStateCostDetectable ((2 : Scalar)ᵀ) 1 := by
    intro z v _ _ h
    simpa [DiscreteLQR.complexify] using h
  have hstab : spectralRadius ℂ (DiscreteLQR.complexify ((2 : Scalar)ᵀ + (1 : Scalar)ᵀ * (-2))) < 1 := by
    have hzero : DiscreteLQR.complexify (0 : Scalar) = 0 :=
      Matrix.map_zero (algebraMap ℝ ℂ) (map_zero _)
    rw [transpose_ofNat, transpose_one, one_mul, add_neg_cancel, hzero, spectrum.spectralRadius_zero]
    exact zero_lt_one
  exact exists_stabilizing_kalmanPriorCovariance 2 1 1 1 PosSemidef.one PosDef.one hdet (-2) hstab

#print axioms unstable_scalar_has_stabilizing_kalmanPriorCovariance
#print axioms stabilizing_kalmanPriorCovariance_unique
#print axioms errorNoiseOrthogonality_of_whiteNoise

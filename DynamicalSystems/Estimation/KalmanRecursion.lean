/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Estimation.KalmanMeasurement

/-!
# Kalman prediction and covariance recursion

The prediction law is derived for the actual estimation error. Iterating it
with the Joseph measurement update tracks the true prior covariance at every
finite time under the respective process and measurement uncorrelatedness
assumptions. Positive definite innovation covariance identifies the fixed
point equation with the estimator DARE.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace DynamicalSystems.Estimation

variable {n m : ℕ}

/-- The covariance predicted one step ahead by a deterministic transition,
with uncorrelated additive noise of covariance `Q`. -/
def kalmanPredictionCovariance (A Q P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A * P * Aᵀ + Q

/-- One complete correction and prediction from a prior covariance. -/
noncomputable def kalmanCovarianceStep (A Q P : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  kalmanPredictionCovariance A Q (josephCovariance C P R (kalmanMeasurementGain C P R))

/-- The prior covariance sequence, initialized with the true initial error covariance. -/
noncomputable def kalmanPriorCovariance (A Q P₀ : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => P₀
  | k + 1 => kalmanCovarianceStep A Q (kalmanPriorCovariance A Q P₀ C R k) C R

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Covariance prediction follows from the actual difference between the
noisy next state and the deterministically propagated estimate. -/
theorem covarianceMatrix_prediction_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (x estimate w : Ω → Fin n → ℝ)
    (he : ∀ i, MemLp (fun ω ↦ (x ω - estimate ω) i) 2 μ)
    (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 μ)
    (hew : crossCovarianceMatrix μ (x - estimate) w = 0) :
    let err := linearMeasurement A x w - fun ω ↦ A *ᵥ estimate ω
    crossCovarianceMatrix μ err err = kalmanPredictionCovariance A
      (crossCovarianceMatrix μ w w) (crossCovarianceMatrix μ (x - estimate) (x - estimate)) := by
  change crossCovarianceMatrix μ (measurementInnovation A estimate (linearMeasurement A x w))
    (measurementInnovation A estimate (linearMeasurement A x w)) = _
  simpa only [innovationCovariance, kalmanPredictionCovariance, add_comm] using
    covarianceMatrix_measurementInnovation μ A x estimate w he hw hew

private theorem linearCombination_memLp_coordinate
    {μ : Measure Ω} {r s t : Type*} [Fintype r] [Fintype s]
    {x : Ω → r → ℝ} {w : Ω → s → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 μ)
    (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 μ)
    (A : Matrix t r ℝ) (B : Matrix t s ℝ) (i : t) :
    MemLp (fun ω ↦ (A *ᵥ x ω + B *ᵥ w ω) i) 2 μ := by
  change MemLp (fun ω ↦ (∑ j, A i j * x ω j) + ∑ j, B i j * w ω j) 2 μ
  exact (memLp_finsetSum Finset.univ fun j _ ↦ (hx j).const_mul _).add
    (memLp_finsetSum Finset.univ fun j _ ↦ (hw j).const_mul _)

/-- The prior covariance recursion equals the true error covariance at every
finite time along a noisy linear state process and its deterministic Kalman
estimate. The two orthogonality hypotheses concern the measurement noise and
the process noise at their respective updates. -/
theorem covarianceMatrix_prior_eq_kalmanPriorCovariance
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A Q P₀ : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x prior w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin m → ℝ)
    (he₀ : ∀ i, MemLp (fun ω ↦ (x 0 ω - prior 0 ω) i) 2 μ)
    (hP₀ : crossCovarianceMatrix μ (x 0 - prior 0) (x 0 - prior 0) = P₀)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ) (hv : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 μ)
    (hwCov : ∀ k, crossCovarianceMatrix μ (w k) (w k) = Q)
    (hvCov : ∀ k, crossCovarianceMatrix μ (v k) (v k) = R) :
    let P := kalmanPriorCovariance A Q P₀ C R
    let K := fun k ↦ kalmanMeasurementGain C (P k) R
    let posterior := fun k ↦ measurementCorrection C (K k) (prior k)
      (linearMeasurement C (x k) (v k))
    (∀ k, x (k + 1) = linearMeasurement A (x k) (w k)) →
    (∀ k, prior (k + 1) = (fun ω ↦ A *ᵥ posterior k ω)) →
    (∀ k, crossCovarianceMatrix μ (x k - prior k) (v k) = 0) →
    (∀ k, crossCovarianceMatrix μ (x k - posterior k) (w k) = 0) →
    ∀ k, crossCovarianceMatrix μ (x k - prior k) (x k - prior k) = P k := by
  intro P K posterior hx hp hprior hpost
  have every (k : ℕ) :
      (∀ i, MemLp (fun ω ↦ (x k ω - prior k ω) i) 2 μ) ∧
        crossCovarianceMatrix μ (x k - prior k) (x k - prior k) = P k := by
    induction k with
    | zero => exact ⟨he₀, hP₀⟩
    | succ k ih =>
      have hpostLp (i : Fin n) : MemLp (fun ω ↦ (x k - posterior k) ω i) 2 μ := by
        change MemLp (fun ω ↦
          (x k - measurementCorrection C (K k) (prior k) (linearMeasurement C (x k) (v k))) ω i)
          2 μ
        rw [error_measurementCorrection]
        exact linearCombination_memLp_coordinate (x := x k - prior k) ih.1 (hv k) _ _ i
      have hpostCov : crossCovarianceMatrix μ (x k - posterior k) (x k - posterior k) =
          josephCovariance C (P k) R (K k) := by
        simpa only [posterior, ih.2, hvCov] using
          covarianceMatrix_measurementCorrection_error μ C (K k) (x k) (prior k) (v k)
            ih.1 (hv k) (hprior k)
      constructor
      · intro i
        change MemLp (fun ω ↦ (x (k + 1) - prior (k + 1)) ω i) 2 μ
        rw [hx k, hp k, ← show measurementInnovation A (posterior k)
          (linearMeasurement A (x k) (w k)) =
          linearMeasurement A (x k) (w k) - fun ω ↦ A *ᵥ posterior k ω from rfl,
          measurementInnovation_linearMeasurement]
        simpa only [Matrix.one_mulVec, Pi.sub_apply] using linearCombination_memLp_coordinate
          hpostLp (hw k) A (1 : Matrix (Fin n) (Fin n) ℝ) i
      · rw [hx k, hp k, covarianceMatrix_prediction_error μ A (x k) (posterior k) (w k)
          hpostLp (hw k) (hpost k), hwCov, hpostCov]
        rfl
  exact fun k ↦ (every k).2

private theorem crossCovarianceMatrix_mulVec_left_eq_zero
    {μ : Measure Ω} [IsFiniteMeasure μ] {r t u : Type*} [Fintype r] [Finite u]
    {x : Ω → r → ℝ} {z : Ω → u → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 μ) (hz : ∀ i, MemLp (fun ω ↦ z ω i) 2 μ)
    (hxz : crossCovarianceMatrix μ x z = 0) (A : Matrix t r ℝ) :
    crossCovarianceMatrix μ (fun ω ↦ A *ᵥ x ω) z = 0 := by
  classical
  let _ := Fintype.ofFinite u
  simpa only [Matrix.one_mulVec, hxz, Matrix.mul_zero, Matrix.zero_mul] using
    crossCovarianceMatrix_mulVec μ hx hz A (1 : Matrix u u ℝ)

private theorem crossCovarianceMatrix_linearCombination_eq_zero
    {μ : Measure Ω} [IsFiniteMeasure μ] {r s t u : Type*} [Fintype r] [Fintype s] [Finite u]
    {x : Ω → r → ℝ} {w : Ω → s → ℝ} {z : Ω → u → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 μ)
    (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 μ)
    (hz : ∀ i, MemLp (fun ω ↦ z ω i) 2 μ)
    (hxz : crossCovarianceMatrix μ x z = 0) (hwz : crossCovarianceMatrix μ w z = 0)
    (A : Matrix t r ℝ) (B : Matrix t s ℝ) :
    crossCovarianceMatrix μ (fun ω ↦ A *ᵥ x ω + B *ᵥ w ω) z = 0 := by
  ext i j
  have hAx : MemLp (fun ω ↦ (A *ᵥ x ω) i) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ ↦ (hx k).const_mul _
  have hBw : MemLp (fun ω ↦ (B *ᵥ w ω) i) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ ↦ (hw k).const_mul _
  change covariance ((fun ω ↦ (A *ᵥ x ω) i) + fun ω ↦ (B *ᵥ w ω) i)
    (fun ω ↦ z ω j) μ = 0
  rw [covariance_add_left hAx hBw (hz j)]
  have hxz' : covariance (fun ω ↦ (A *ᵥ x ω) i) (fun ω ↦ z ω j) μ = 0 :=
    congrFun (congrFun (crossCovarianceMatrix_mulVec_left_eq_zero hx hz hxz A) i) j
  have hwz' : covariance (fun ω ↦ (B *ᵥ w ω) i) (fun ω ↦ z ω j) μ = 0 :=
    congrFun (congrFun (crossCovarianceMatrix_mulVec_left_eq_zero hw hz hwz B) i) j
  rw [hxz', hwz', add_zero]

/-- In the noisy linear state and observation model, time-ordered pairwise
uncorrelated noises and orthogonality to the initial error imply both error-noise
orthogonality conditions used by the Kalman covariance recursion. Gains may be
any prescribed deterministic matrices. -/
theorem errorNoiseOrthogonality_of_whiteNoise
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (x prior w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin m → ℝ)
    (K : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (he₀ : ∀ i, MemLp (fun ω ↦ (x 0 ω - prior 0 ω) i) 2 μ)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ) (hv : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 μ)
    (he₀v : ∀ k, crossCovarianceMatrix μ (x 0 - prior 0) (v k) = 0)
    (he₀w : ∀ k, crossCovarianceMatrix μ (x 0 - prior 0) (w k) = 0)
    (hvv : ∀ i j, i < j → crossCovarianceMatrix μ (v i) (v j) = 0)
    (hvw : ∀ i j, i ≤ j → crossCovarianceMatrix μ (v i) (w j) = 0)
    (hwv : ∀ i j, i < j → crossCovarianceMatrix μ (w i) (v j) = 0)
    (hww : ∀ i j, i < j → crossCovarianceMatrix μ (w i) (w j) = 0) :
    let posterior := fun k ↦ measurementCorrection C (K k) (prior k)
      (linearMeasurement C (x k) (v k))
    (∀ k, x (k + 1) = linearMeasurement A (x k) (w k)) →
    (∀ k, prior (k + 1) = (fun ω ↦ A *ᵥ posterior k ω)) →
    (∀ k, crossCovarianceMatrix μ (x k - prior k) (v k) = 0) ∧
      (∀ k, crossCovarianceMatrix μ (x k - posterior k) (w k) = 0) := by
  intro posterior hx hp
  have hpost (k : ℕ) : x k - posterior k =
      (fun ω ↦ (1 - K k * C) *ᵥ (x k ω - prior k ω) + (-K k) *ᵥ v k ω) :=
    error_measurementCorrection C (K k) (x k) (prior k) (v k)
  have hnext (k : ℕ) : x (k + 1) - prior (k + 1) =
      (fun ω ↦ A *ᵥ (x k ω - posterior k ω) + (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w k ω) := by
    rw [hx k, hp k]
    change measurementInnovation A (posterior k) (linearMeasurement A (x k) (w k)) = _
    simpa only [Matrix.one_mulVec] using
      measurementInnovation_linearMeasurement A (x k) (posterior k) (w k)
  have hpriorData (k : ℕ) :
      (∀ i, MemLp (fun ω ↦ (x k ω - prior k ω) i) 2 μ) ∧
      (∀ j, k ≤ j → crossCovarianceMatrix μ (x k - prior k) (v j) = 0) ∧
      (∀ j, k ≤ j → crossCovarianceMatrix μ (x k - prior k) (w j) = 0) := by
    induction k with
    | zero => exact ⟨he₀, fun j _ ↦ he₀v j, fun j _ ↦ he₀w j⟩
    | succ k ih =>
        have hpostLp : ∀ i, MemLp (fun ω ↦ (x k - posterior k) ω i) 2 μ := by
          intro i
          rw [hpost]
          exact linearCombination_memLp_coordinate (x := x k - prior k) ih.1 (hv k) _ _ i
        refine ⟨?_, ?_, ?_⟩
        · intro i
          change MemLp (fun ω ↦ (x (k + 1) - prior (k + 1)) ω i) 2 μ
          rw [hnext]
          exact linearCombination_memLp_coordinate hpostLp (hw k) _ _ i
        · intro j hj
          have h : crossCovarianceMatrix μ (x k - posterior k) (v j) = 0 := by
            rw [hpost]
            exact crossCovarianceMatrix_linearCombination_eq_zero ih.1 (hv k) (hv j)
              (ih.2.1 j (Nat.le_of_lt hj)) (hvv k j hj) _ _
          rw [hnext]
          exact crossCovarianceMatrix_linearCombination_eq_zero hpostLp (hw k) (hv j)
            h (hwv k j hj) _ _
        · intro j hj
          have h : crossCovarianceMatrix μ (x k - posterior k) (w j) = 0 := by
            rw [hpost]
            exact crossCovarianceMatrix_linearCombination_eq_zero ih.1 (hv k) (hw j)
              (ih.2.2 j (Nat.le_of_lt hj)) (hvw k j (Nat.le_of_lt hj)) _ _
          rw [hnext]
          exact crossCovarianceMatrix_linearCombination_eq_zero hpostLp (hw k) (hw j)
            h (hww k j hj) _ _
  refine ⟨fun k ↦ (hpriorData k).2.1 k le_rfl, fun k ↦ ?_⟩
  rw [hpost]
  exact crossCovarianceMatrix_linearCombination_eq_zero (hpriorData k).1 (hv k) (hw k)
    ((hpriorData k).2.2 k le_rfl) (hvw k k le_rfl) _ _

omit [MeasurableSpace Ω] in
/-- Fixed points of the covariance update satisfy the estimator DARE when
the innovation covariance is positive definite. -/
theorem kalmanCovarianceStep_fixedPoint_iff_mheRiccati
    (A Q P : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hS : (innovationCovariance C P R).PosDef) :
    P = kalmanCovarianceStep A Q P C R ↔ mheRiccati A C Q R P := by
  let K := kalmanMeasurementGain C P R
  have hJ : josephCovariance C P R K = P - K * (C * P) := by
    rw [josephCovariance_eq_quadratic,
      kalmanMeasurementGain_mul_innovationCovariance C P R hS]
    abel
  unfold kalmanCovarianceStep kalmanPredictionCovariance mheRiccati
  rw [hJ]
  unfold K kalmanMeasurementGain innovationCovariance
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

end DynamicalSystems.Estimation

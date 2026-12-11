/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Control.MPC.Estimation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Abel

/-!
# One-step Kalman measurement covariance

Crassidis and Junkins, *Optimal Estimation of Dynamic Systems*, 2nd edition
(2012), §3.3.1, Table 3.1 and equations (3.27b), (3.30b), (3.37)–(3.45), with
the covariance gap in §3.3.2, equation (3.77). A finite-dimensional
measurement is represented by its coordinate random variables on a common
probability space. The covariance comparison is over deterministic linear
correction gains.
-/

@[expose] public section

open Matrix

namespace DynamicalSystems.Estimation

variable {n m : ℕ}

/-- The covariance of the measurement innovation. -/
def innovationCovariance (C : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  R + C * P * Cᵀ

/-- The state-correction gain for a positive definite innovation covariance. -/
noncomputable def kalmanMeasurementGain (C : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  P * Cᵀ * (innovationCovariance C P R)⁻¹

/-- The measurement gain is the existing estimator gain with identity propagation. -/
theorem kalmanMeasurementGain_eq_mheOptimalGain (C : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    [Invertible (R + C * P * Cᵀ)] :
    kalmanMeasurementGain C P R = mheOptimalGain 1 C R P := by
  simp [kalmanMeasurementGain, innovationCovariance, mheOptimalGain,
    invOf_eq_nonsing_inv]

/-- Joseph's covariance formula for an arbitrary measurement gain. -/
def josephCovariance (C : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - K * C) * P * (1 - K * C)ᵀ + K * R * Kᵀ

/-- Positive definite measurement noise makes the innovation covariance positive definite. -/
theorem innovationCovariance_posDef (C : Matrix (Fin m) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) : (innovationCovariance C P R).PosDef :=
  hR.add_posSemidef (by simpa only [conjTranspose_eq_transpose_of_trivial] using
    hP.mul_mul_conjTranspose_same C)

/-- The optimal gain solves the innovation normal equation. -/
theorem kalmanMeasurementGain_mul_innovationCovariance
    (C : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hS : (innovationCovariance C P R).PosDef) :
    kalmanMeasurementGain C P R * innovationCovariance C P R = P * Cᵀ := by
  have hd := (isUnit_iff_isUnit_det (innovationCovariance C P R)).mp hS.isUnit
  rw [kalmanMeasurementGain, Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]

/-- The expanded quadratic dependence on an arbitrary gain. -/
theorem josephCovariance_eq_quadratic (C : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin n) (Fin m) ℝ) :
    josephCovariance C P R K =
      P - K * (C * P) - (P * Cᵀ) * Kᵀ + K * innovationCovariance C P R * Kᵀ := by
  simp only [josephCovariance, innovationCovariance, transpose_sub, transpose_one, transpose_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- The Joseph covariance at any gain exceeds that at the Kalman gain by the
exact positive-semidefinite innovation quadratic. -/
theorem josephCovariance_sub_kalmanMeasurementGain (C : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin n) (Fin m) ℝ) (hP : P.IsHermitian)
    (hS : (innovationCovariance C P R).PosDef) :
    josephCovariance C P R K - josephCovariance C P R (kalmanMeasurementGain C P R) =
      (K - kalmanMeasurementGain C P R) * innovationCovariance C P R *
        (K - kalmanMeasurementGain C P R)ᵀ := by
  let S := innovationCovariance C P R
  let G := kalmanMeasurementGain C P R
  have hGS : G * S = P * Cᵀ := kalmanMeasurementGain_mul_innovationCovariance C P R hS
  have hPt : Pᵀ = P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.eq
  have hSt : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hSG : S * Gᵀ = C * P := by
    simpa only [transpose_mul, transpose_transpose, hPt, hSt] using
      congrArg Matrix.transpose hGS
  rw [josephCovariance_eq_quadratic, josephCovariance_eq_quadratic]
  change P - K * (C * P) - (P * Cᵀ) * Kᵀ + K * S * Kᵀ -
    (P - G * (C * P) - (P * Cᵀ) * Gᵀ + G * S * Gᵀ) =
      (K - G) * S * (K - G)ᵀ
  rw [← hGS, ← hSG]
  simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- No other gain improves the posterior covariance in the positive-semidefinite order. -/
theorem kalmanMeasurementGain_covariance_optimal (C : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin n) (Fin m) ℝ) (hP : P.IsHermitian)
    (hS : (innovationCovariance C P R).PosDef) :
    (josephCovariance C P R K -
      josephCovariance C P R (kalmanMeasurementGain C P R)).PosSemidef := by
  rw [josephCovariance_sub_kalmanMeasurementGain C P R K hP hS]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hS.posSemidef.mul_mul_conjTranspose_same (K - kalmanMeasurementGain C P R)

section Covariance

open MeasureTheory ProbabilityTheory

variable {Ω ι κ a b : Type*} [MeasurableSpace Ω]

/-- Matrix of Mathlib's covariances between coordinate random variables. -/
noncomputable def crossCovarianceMatrix (μ : Measure Ω)
    (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) : Matrix ι κ ℝ :=
  fun i j ↦ covariance (fun ω ↦ X ω i) (fun ω ↦ Y ω j) μ

/-- Transposition exchanges the two random vectors. -/
theorem crossCovarianceMatrix_transpose (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    (crossCovarianceMatrix μ X Y)ᵀ = crossCovarianceMatrix μ Y X := by
  ext i j
  exact covariance_comm _ _

/-- A deterministic matrix preserves square integrability of each coordinate. -/
theorem memLp_mulVec_coordinate [Fintype ι] {μ : Measure Ω}
    {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (A : Matrix a ι ℝ) (i : a) :
    MemLp (fun ω ↦ (A *ᵥ X ω) i) 2 μ := by
  change MemLp (fun ω ↦ ∑ j, A i j * X ω j) 2 μ
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hX j).const_mul _

/-- Deterministic linear transformations act on a cross covariance by left
and right matrix multiplication. -/
theorem crossCovarianceMatrix_mulVec [Fintype ι] [Fintype κ]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (A : Matrix a ι ℝ) (B : Matrix b κ ℝ) :
    crossCovarianceMatrix μ (fun ω ↦ A *ᵥ X ω) (fun ω ↦ B *ᵥ Y ω) =
      A * crossCovarianceMatrix μ X Y * Bᵀ := by
  ext i j
  change covariance (fun ω ↦ ∑ k, A i k * X ω k) (fun ω ↦ ∑ k, B j k * Y ω k) μ = _
  rw [covariance_fun_sum_fun_sum (fun k ↦ (hX k).const_mul _)
    (fun k ↦ (hY k).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mul_apply,
    transpose_apply, crossCovarianceMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Cross covariance is additive in its right vector. -/
theorem crossCovarianceMatrix_add_right (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → ι → ℝ} {Y Z : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (hZ : ∀ j, MemLp (fun ω ↦ Z ω j) 2 μ) :
    crossCovarianceMatrix μ X (Y + Z) =
      crossCovarianceMatrix μ X Y + crossCovarianceMatrix μ X Z := by
  apply Matrix.ext
  intro i j
  exact covariance_add_right (hX i) (hY j) (hZ j)

/-- Cross covariance subtracts coordinatewise in its left vector. -/
theorem crossCovarianceMatrix_sub_left (μ : Measure Ω) [IsFiniteMeasure μ]
    {X Y : Ω → ι → ℝ} {Z : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ)
    (hZ : ∀ j, MemLp (fun ω ↦ Z ω j) 2 μ) :
    crossCovarianceMatrix μ (X - Y) Z =
      crossCovarianceMatrix μ X Z - crossCovarianceMatrix μ Y Z := by
  apply Matrix.ext
  intro i j
  exact covariance_sub_left (hX i) (hY i) (hZ j)

/-- Cross covariance subtracts coordinatewise in its right vector. -/
theorem crossCovarianceMatrix_sub_right (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → ι → ℝ} {Y Z : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (hZ : ∀ j, MemLp (fun ω ↦ Z ω j) 2 μ) :
    crossCovarianceMatrix μ X (Y - Z) =
      crossCovarianceMatrix μ X Y - crossCovarianceMatrix μ X Z := by
  apply Matrix.ext
  intro i j
  exact covariance_sub_right (hX i) (hY j) (hZ j)

/-- Applying a matrix to the left random vector left-multiplies cross covariance. -/
theorem crossCovarianceMatrix_mulVec_left [Fintype ι] [Finite κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (A : Matrix a ι ℝ) :
    crossCovarianceMatrix μ (fun ω ↦ A *ᵥ X ω) Y = A * crossCovarianceMatrix μ X Y := by
  classical
  let _ := Fintype.ofFinite κ
  simpa only [one_mulVec, transpose_one, Matrix.mul_one] using
    crossCovarianceMatrix_mulVec μ hX hY A (1 : Matrix κ κ ℝ)

/-- Applying a matrix to the right random vector right-multiplies cross
covariance by the transpose. -/
theorem crossCovarianceMatrix_mulVec_right [Finite ι] [Fintype κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (B : Matrix b κ ℝ) :
    crossCovarianceMatrix μ X (fun ω ↦ B *ᵥ Y ω) = crossCovarianceMatrix μ X Y * Bᵀ := by
  classical
  let _ := Fintype.ofFinite ι
  simpa only [one_mulVec, Matrix.one_mul] using
    crossCovarianceMatrix_mulVec μ hX hY (1 : Matrix ι ι ℝ) B

/-- The covariance matrix of a sum of uncorrelated random vectors is additive. -/
theorem covarianceMatrix_add_of_crossCovarianceMatrix_eq_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    {X Y : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ)
    (hXY : crossCovarianceMatrix μ X Y = 0) :
    crossCovarianceMatrix μ (X + Y) (X + Y) =
      crossCovarianceMatrix μ X X + crossCovarianceMatrix μ Y Y := by
  have hYX : crossCovarianceMatrix μ Y X = 0 := by
    rw [← crossCovarianceMatrix_transpose, hXY, transpose_zero]
  ext i j
  have h₁ := congrFun (congrFun hXY i) j
  have h₂ := congrFun (congrFun hYX i) j
  change covariance (fun ω ↦ X ω i) (fun ω ↦ Y ω j) μ = 0 at h₁
  change covariance (fun ω ↦ Y ω i) (fun ω ↦ X ω j) μ = 0 at h₂
  change covariance ((fun ω ↦ X ω i) + fun ω ↦ Y ω i)
    ((fun ω ↦ X ω j) + fun ω ↦ Y ω j) μ = _
  rw [covariance_add_left (hX i) (hY i) ((hX j).add (hY j)),
    covariance_add_right (hX i) (hX j) (hY j),
    covariance_add_right (hY i) (hX j) (hY j), h₁, h₂, add_zero, zero_add]
  rfl

/-- Covariance of a finite vector with square-integrable coordinates is positive semidefinite. -/
theorem covarianceMatrix_posSemidef [Finite ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) :
    (crossCovarianceMatrix μ X X).PosSemidef := by
  let _ := Fintype.ofFinite ι
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, crossCovarianceMatrix_transpose]
  · intro x
    let row : Matrix (Fin 1) ι ℝ := fun _ i ↦ x i
    have hc := congrFun (congrFun (crossCovarianceMatrix_mulVec μ hX hX row row) 0) 0
    have hr := memLp_mulVec_coordinate hX row 0
    have hn := variance_nonneg (fun ω ↦ (row *ᵥ X ω) 0) μ
    rw [← covariance_self hr.aemeasurable, ← crossCovarianceMatrix, hc] at hn
    have he : (row * crossCovarianceMatrix μ X X * rowᵀ) 0 0 =
        star x ⬝ᵥ (crossCovarianceMatrix μ X X *ᵥ x) := by
      change (∑ i, (∑ j, x j * crossCovarianceMatrix μ X X j i) * x i) =
        ∑ i, star x i * ∑ j, crossCovarianceMatrix μ X X i j * x j
      simp only [star_trivial]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rwa [he] at hn

end Covariance

section MeasurementModel

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A noisy linear measurement of the actual state. -/
def linearMeasurement (C : Matrix (Fin m) (Fin n) ℝ)
    (x : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ) : Ω → Fin m → ℝ :=
  fun ω ↦ C *ᵥ x ω + v ω

/-- The measured output minus the output predicted from the prior state estimate. -/
def measurementInnovation (C : Matrix (Fin m) (Fin n) ℝ)
    (prior : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) : Ω → Fin m → ℝ :=
  fun ω ↦ y ω - C *ᵥ prior ω

/-- The estimate after adding a deterministic gain times the measurement innovation. -/
def measurementCorrection (C : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (prior : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) : Ω → Fin n → ℝ :=
  fun ω ↦ prior ω + K *ᵥ measurementInnovation C prior y ω

omit [MeasurableSpace Ω] in
/-- The innovation of the noisy measurement is the predicted output error plus noise. -/
theorem measurementInnovation_linearMeasurement (C : Matrix (Fin m) (Fin n) ℝ)
    (x prior : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ) :
    measurementInnovation C prior (linearMeasurement C x v) =
      fun ω ↦ C *ᵥ (x ω - prior ω) + v ω := by
  funext ω
  simp only [measurementInnovation, linearMeasurement, Matrix.mulVec_sub]
  abel

omit [MeasurableSpace Ω] in
/-- The posterior error, with error defined as truth minus estimate. -/
theorem error_measurementCorrection (C : Matrix (Fin m) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin m) ℝ) (x prior : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ) :
    x - measurementCorrection C K prior (linearMeasurement C x v) =
      fun ω ↦ (1 - K * C) *ᵥ (x ω - prior ω) + (-K) *ᵥ v ω := by
  funext ω
  simp only [measurementCorrection, measurementInnovation_linearMeasurement,
    Pi.sub_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.neg_mulVec]
  abel

private theorem covarianceMatrix_sum_of_uncorrelated_mulVec
    {μ : Measure Ω} [IsFiniteMeasure μ] {a b k : Type*} [Fintype a] [Fintype b]
    {X : Ω → a → ℝ} {Y : Ω → b → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (hXY : crossCovarianceMatrix μ X Y = 0)
    (A : Matrix k a ℝ) (B : Matrix k b ℝ) :
    crossCovarianceMatrix μ (fun ω ↦ A *ᵥ X ω + B *ᵥ Y ω) (fun ω ↦ A *ᵥ X ω + B *ᵥ Y ω) =
      A * crossCovarianceMatrix μ X X * Aᵀ + B * crossCovarianceMatrix μ Y Y * Bᵀ := by
  have h0 : crossCovarianceMatrix μ (fun ω ↦ A *ᵥ X ω) (fun ω ↦ B *ᵥ Y ω) = 0 := by
    rw [crossCovarianceMatrix_mulVec μ hX hY, hXY, Matrix.mul_zero, Matrix.zero_mul]
  change crossCovarianceMatrix μ
    ((fun ω ↦ A *ᵥ X ω) + fun ω ↦ B *ᵥ Y ω)
    ((fun ω ↦ A *ᵥ X ω) + fun ω ↦ B *ᵥ Y ω) = _
  rw [covarianceMatrix_add_of_crossCovarianceMatrix_eq_zero μ
    (memLp_mulVec_coordinate hX A) (memLp_mulVec_coordinate hY B) h0,
    crossCovarianceMatrix_mulVec μ hX hX, crossCovarianceMatrix_mulVec μ hY hY]

private theorem mean_mulVec_coordinate_eq_zero
    {μ : Measure Ω} [IsFiniteMeasure μ] {a b : Type*} [Fintype b]
    {X : Ω → b → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hmean : ∀ i, ∫ ω, X ω i ∂μ = 0) (A : Matrix a b ℝ) (i : a) :
    ∫ ω, (A *ᵥ X ω) i ∂μ = 0 := by
  change (∫ ω, ∑ j, A i j * X ω j ∂μ) = 0
  rw [integral_finsetSum]
  · simp [integral_const_mul, hmean]
  · intro j _
    exact ((hX j).const_mul _).integrable (by norm_num)

private theorem mean_sum_mulVec_coordinate_eq_zero
    {μ : Measure Ω} [IsFiniteMeasure μ] {a b k : Type*} [Fintype a] [Fintype b]
    {X : Ω → a → ℝ} {Y : Ω → b → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (hx : ∀ i, ∫ ω, X ω i ∂μ = 0) (hy : ∀ j, ∫ ω, Y ω j ∂μ = 0)
    (A : Matrix k a ℝ) (B : Matrix k b ℝ) (i : k) :
    ∫ ω, (A *ᵥ X ω + B *ᵥ Y ω) i ∂μ = 0 := by
  simp only [Pi.add_apply]
  rw [integral_add ((memLp_mulVec_coordinate hX A i).integrable (by norm_num))
      ((memLp_mulVec_coordinate hY B i).integrable (by norm_num)),
    mean_mulVec_coordinate_eq_zero hX hx A i, mean_mulVec_coordinate_eq_zero hY hy B i, add_zero]

/-- Centered square-integrable prior error and measurement noise produce centered
innovation and posterior error for every deterministic gain. -/
theorem linearMeasurement_centered_errors (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (x prior : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ)
    (he : ∀ i, MemLp (fun ω ↦ (x ω - prior ω) i) 2 μ)
    (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 μ)
    (he₀ : ∀ i, ∫ ω, (x ω - prior ω) i ∂μ = 0)
    (hv₀ : ∀ i, ∫ ω, v ω i ∂μ = 0) :
    (∀ i, ∫ ω, measurementInnovation C prior (linearMeasurement C x v) ω i ∂μ = 0) ∧
    (∀ i, ∫ ω, (x - measurementCorrection C K prior (linearMeasurement C x v)) ω i ∂μ = 0) := by
  rw [measurementInnovation_linearMeasurement, error_measurementCorrection]
  exact ⟨fun i ↦ by
    simpa only [Matrix.one_mulVec] using mean_sum_mulVec_coordinate_eq_zero he hv he₀ hv₀ C 1 i,
    mean_sum_mulVec_coordinate_eq_zero he hv he₀ hv₀ (1 - K * C) (-K)⟩

/-- Innovation covariance derived from the actual noisy measurement. -/
theorem covarianceMatrix_measurementInnovation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Matrix (Fin m) (Fin n) ℝ) (x prior : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ)
    (he : ∀ i, MemLp (fun ω ↦ (x ω - prior ω) i) 2 μ) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 μ)
    (hev : crossCovarianceMatrix μ (x - prior) v = 0) :
    crossCovarianceMatrix μ (measurementInnovation C prior (linearMeasurement C x v))
      (measurementInnovation C prior (linearMeasurement C x v)) =
      innovationCovariance C (crossCovarianceMatrix μ (x - prior) (x - prior))
        (crossCovarianceMatrix μ v v) := by
  rw [measurementInnovation_linearMeasurement, innovationCovariance, add_comm]
  simpa only [Pi.sub_apply, Matrix.one_mulVec, transpose_one, Matrix.one_mul, Matrix.mul_one] using
    covarianceMatrix_sum_of_uncorrelated_mulVec (X := x - prior) he hv hev C 1

/-- Joseph's expression for the covariance of the actual corrected estimation error. -/
theorem covarianceMatrix_measurementCorrection_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (x prior : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ)
    (he : ∀ i, MemLp (fun ω ↦ (x ω - prior ω) i) 2 μ) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 μ)
    (hev : crossCovarianceMatrix μ (x - prior) v = 0) :
    crossCovarianceMatrix μ (x - measurementCorrection C K prior (linearMeasurement C x v))
      (x - measurementCorrection C K prior (linearMeasurement C x v)) =
      josephCovariance C (crossCovarianceMatrix μ (x - prior) (x - prior))
        (crossCovarianceMatrix μ v v) K := by
  rw [error_measurementCorrection, josephCovariance]
  simpa only [Pi.sub_apply, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using
    covarianceMatrix_sum_of_uncorrelated_mulVec (X := x - prior) he hv hev (1 - K * C) (-K)

/-- Exact covariance optimality of the Kalman correction on the noisy measurement model.
The cost is the covariance of the true posterior error for each deterministic linear gain. -/
theorem kalmanMeasurementCorrection_covariance_optimal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Matrix (Fin m) (Fin n) ℝ) (x prior : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ)
    (he : ∀ i, MemLp (fun ω ↦ (x ω - prior ω) i) 2 μ) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 μ)
    (hev : crossCovarianceMatrix μ (x - prior) v = 0)
    (hS : (innovationCovariance C (crossCovarianceMatrix μ (x - prior) (x - prior))
      (crossCovarianceMatrix μ v v)).PosDef) :
    let P := crossCovarianceMatrix μ (x - prior) (x - prior)
    let R := crossCovarianceMatrix μ v v
    let S := innovationCovariance C P R
    let G := kalmanMeasurementGain C P R
    let posterior := fun K ↦
      crossCovarianceMatrix μ (x - measurementCorrection C K prior (linearMeasurement C x v))
        (x - measurementCorrection C K prior (linearMeasurement C x v))
    ∀ K, posterior K - posterior G = (K - G) * S * (K - G)ᵀ ∧
      (posterior K - posterior G).PosSemidef := by
  dsimp only
  intro K
  have hP := covarianceMatrix_posSemidef μ he
  rw [covarianceMatrix_measurementCorrection_error μ C K x prior v he hv hev,
    covarianceMatrix_measurementCorrection_error μ C _ x prior v he hv hev]
  exact ⟨josephCovariance_sub_kalmanMeasurementGain C _ _ K hP.isHermitian hS,
    kalmanMeasurementGain_covariance_optimal C _ _ K hP.isHermitian hS⟩

end MeasurementModel

end DynamicalSystems.Estimation

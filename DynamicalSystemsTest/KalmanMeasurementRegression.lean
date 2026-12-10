/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Estimation.KalmanFiltering
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

open Matrix MeasureTheory ProbabilityTheory Filter

namespace KalmanScalarRegression

open DynamicalSystems.Estimation

private abbrev Sample := Fin 2 × Fin 2

private noncomputable def sampleMeasure : Measure Sample := (1 / 4 : ENNReal) • Measure.count

private instance : IsProbabilityMeasure sampleMeasure where
  measure_univ := by
    rw [sampleMeasure, Measure.smul_apply, ← Finset.coe_univ, Measure.count_apply_finset]
    norm_num [Fintype.card_prod]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private def signal (ω : Sample) (_ : Fin 1) : ℝ := sign ω.1

private def noise (ω : Sample) (_ : Fin 1) : ℝ := sign ω.2

private theorem average_samples (f : Sample → ℝ) :
    (∫ ω, f ω ∂sampleMeasure) = (f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1)) / 4 := by
  rw [sampleMeasure, integral_smul_measure, integral_count, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, ENNReal.toReal_div, smul_eq_mul]
  ring

private theorem signal_l2 (i : Fin 1) : MemLp (fun ω ↦ signal ω i) 2 sampleMeasure :=
  MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1 <|
    Eventually.of_forall fun ω ↦ by
      unfold signal sign
      split <;> norm_num

private theorem noise_l2 (i : Fin 1) : MemLp (fun ω ↦ noise ω i) 2 sampleMeasure :=
  MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1 <|
    Eventually.of_forall fun ω ↦ by
      unfold noise sign
      split <;> norm_num

private theorem signal_covariance : crossCovarianceMatrix sampleMeasure signal signal = 1 := by
  ext i j
  have hc := covariance_eq_sub (signal_l2 i) (signal_l2 j)
  change covariance (fun ω ↦ signal ω i) (fun ω ↦ signal ω j) sampleMeasure = _
  rw [hc]
  simp only [Pi.mul_apply, average_samples]
  norm_num [signal, sign, Matrix.one_apply, Subsingleton.elim i j]

private theorem noise_covariance : crossCovarianceMatrix sampleMeasure noise noise = 1 := by
  ext i j
  have hc := covariance_eq_sub (noise_l2 i) (noise_l2 j)
  change covariance (fun ω ↦ noise ω i) (fun ω ↦ noise ω j) sampleMeasure = _
  rw [hc]
  simp only [Pi.mul_apply, average_samples]
  norm_num [noise, sign, Matrix.one_apply, Subsingleton.elim i j]

private theorem cross_covariance : crossCovarianceMatrix sampleMeasure signal noise = 0 := by
  ext i j
  have hc := covariance_eq_sub (signal_l2 i) (noise_l2 j)
  change covariance (fun ω ↦ signal ω i) (fun ω ↦ noise ω j) sampleMeasure = _
  rw [hc]
  simp only [Pi.mul_apply, average_samples]
  norm_num [signal, noise, sign]

private abbrev ScalarMatrix := Matrix (Fin 1) (Fin 1) ℝ

private theorem unit_gain (i j : Fin 1) :
    kalmanMeasurementGain (1 : ScalarMatrix) 1 1 i j = 1 / 2 := by
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  norm_num [hi, hj, kalmanMeasurementGain, innovationCovariance, Matrix.mul_apply,
    Matrix.one_apply, Matrix.ofNat_apply, Matrix.inv_subsingleton, Ring.inverse_eq_inv]

/-- On four equally likely samples, centered sign-valued prior error and
measurement noise have unit variances. With unit measurement coefficient, the actual
Kalman correction has gain one half and posterior error variance one half. -/
private theorem half_gain_and_posterior_variance :
    let P := crossCovarianceMatrix sampleMeasure signal signal
    let R := crossCovarianceMatrix sampleMeasure noise noise
    let K := kalmanMeasurementGain (1 : ScalarMatrix) P R
    let error := signal - measurementCorrection 1 K 0 (linearMeasurement 1 signal noise)
    P = 1 ∧ R = 1 ∧ K 0 0 = 1 / 2 ∧
      variance (fun ω ↦ error ω 0) sampleMeasure = 1 / 2 := by
  dsimp only
  rw [signal_covariance, noise_covariance]
  refine ⟨rfl, rfl, unit_gain 0 0, ?_⟩
  rw [← covariance_self (measurable_of_finite _).aemeasurable]
  have h := covarianceMatrix_measurementCorrection_error sampleMeasure
    (1 : ScalarMatrix) (kalmanMeasurementGain (1 : ScalarMatrix) 1 1) signal 0 noise
    (fun i ↦ by simpa only [Pi.zero_apply, sub_zero] using signal_l2 i)
    noise_l2 (by simpa only [sub_zero] using cross_covariance)
  rw [sub_zero, signal_covariance, noise_covariance] at h
  let error := signal - measurementCorrection 1 (kalmanMeasurementGain (1 : ScalarMatrix) 1 1)
    0 (linearMeasurement 1 signal noise)
  change crossCovarianceMatrix sampleMeasure error error 0 0 = 1 / 2
  rw [show crossCovarianceMatrix sampleMeasure error error = _ from h]
  norm_num [josephCovariance, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.transpose_apply, unit_gain]

#print axioms covarianceMatrix_measurementInnovation
#print axioms covarianceMatrix_measurementCorrection_error
#print axioms kalmanMeasurementCorrection_covariance_optimal
#print axioms half_gain_and_posterior_variance

private noncomputable abbrev standardNormal := gaussianReal 0 1

private noncomputable abbrev gaussianSample := standardNormal.prod standardNormal

private abbrev gaussianSignal (ω : ℝ × ℝ) (_ : Fin 1) : ℝ := ω.1

private abbrev gaussianNoise (ω : ℝ × ℝ) (_ : Fin 1) : ℝ := ω.2

/-- In the product of two standard Gaussian laws the correction of one coordinate from
their sum recovers half the observed sum as a conditional mean. -/
private theorem gaussian_half_observation_conditionalMean :
    let y := linearMeasurement (1 : ScalarMatrix) gaussianSignal gaussianNoise
    gaussianSample[Prod.fst | MeasurableSpace.comap y inferInstance] =ᵐ[gaussianSample]
      fun ω ↦ (ω.1 + ω.2) / 2 := by
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) standardNormal gaussianSample :=
    ⟨measurable_fst.aemeasurable, (measurePreserving_fst (μ := standardNormal)
      (ν := standardNormal)).map_eq⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) standardNormal gaussianSample :=
    ⟨measurable_snd.aemeasurable, (measurePreserving_snd (μ := standardNormal)
      (ν := standardNormal)).map_eq⟩
  have hindep : IndepFun Prod.fst Prod.snd gaussianSample :=
    indepFun_prod measurable_id measurable_id
  have hjoint := hindep.hasGaussianLaw hfst.hasGaussianLaw hsnd.hasGaussianLaw
  let embed : ℝ →L[ℝ] Fin 1 → ℝ :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let L : (ℝ × ℝ) →L[ℝ] (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    (embed.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (embed.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hlaw : HasGaussianLaw (fun ω ↦ (gaussianSignal ω, gaussianNoise ω)) gaussianSample :=
    hjoint.map L
  have hmeanX : ∫ ω : ℝ × ℝ, ω.1 ∂gaussianSample = 0 := by
    simpa using hfst.integral_eq
  have hmeanV : ∫ ω : ℝ × ℝ, ω.2 ∂gaussianSample = 0 := by
    simpa using hsnd.integral_eq
  have hP : crossCovarianceMatrix gaussianSample gaussianSignal gaussianSignal = 1 := by
    ext i j
    change covariance Prod.fst Prod.fst gaussianSample = _
    rw [covariance_self measurable_fst.aemeasurable, hfst.variance_eq]
    simp [Matrix.one_apply, Subsingleton.elim i j]
  have hR : crossCovarianceMatrix gaussianSample gaussianNoise gaussianNoise = 1 := by
    ext i j
    change covariance Prod.snd Prod.snd gaussianSample = _
    rw [covariance_self measurable_snd.aemeasurable, hsnd.variance_eq]
    simp [Matrix.one_apply, Subsingleton.elim i j]
  have hcross : crossCovarianceMatrix gaussianSample gaussianSignal gaussianNoise = 0 := by
    ext i j
    exact hindep.covariance_eq_zero hfst.hasGaussianLaw.memLp_two hsnd.hasGaussianLaw.memLp_two
  have hS : (innovationCovariance (1 : ScalarMatrix) 1 1).PosDef :=
    innovationCovariance_posDef 1 PosSemidef.one PosDef.one
  have h := kalmanMeasurementCorrection_eq_condExp gaussianSample (1 : ScalarMatrix)
    gaussianSignal 0 gaussianNoise (by fun_prop) (by fun_prop)
    (by simpa only [sub_zero] using hlaw) (by simpa only [sub_zero] using fun _ ↦ hmeanX)
    (fun _ ↦ hmeanV) (by simpa only [sub_zero] using hcross)
    (by simpa only [sub_zero, hP, hR] using hS) 0
  dsimp only at h ⊢
  simp only [sub_zero, hP, hR] at h
  refine h.trans (Eventually.of_forall fun ω ↦ ?_)
  norm_num [measurementCorrection, measurementInnovation, linearMeasurement, Matrix.mulVec,
    dotProduct, Matrix.one_apply, unit_gain]
  ring

#print axioms gaussian_half_observation_conditionalMean
#print axioms kalmanMeasurementCorrection_eq_condExp_of_history
#print axioms conditionalMean_squaredError_decomposition
#print axioms conditionalMean_error_covariance_le
#print axioms linearPrediction_eq_condExp
#print axioms kalmanFilter_eq_condExp

end KalmanScalarRegression

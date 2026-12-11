/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.LQG
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.InfinitePi

/-! # Measurement, filtering, smoothing and noisy feedback examples -/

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

private abbrev WalkSample := KalmanInputIndex → ℝ

private def walkMean : KalmanInputIndex → ℝ
  | .initial => 2
  | .process _ | .measurement _ => 0

private noncomputable abbrev walkMarginal (tag : KalmanInputIndex) :=
  gaussianReal (walkMean tag) 1

private noncomputable abbrev walkMeasure : Measure WalkSample :=
  Measure.infinitePi walkMarginal

private abbrev walkInput (tag : KalmanInputIndex) (ω : WalkSample) (_ : Fin 1) : ℝ := ω tag

private def walkState : ℕ → WalkSample → Fin 1 → ℝ
  | 0 => walkInput .initial
  | k + 1 => linearMeasurement (1 : ScalarMatrix) (walkState k) (walkInput (.process k))

private def walkObservation (k : ℕ) : WalkSample → Fin 1 → ℝ :=
  linearMeasurement (1 : ScalarMatrix) (walkState k) (walkInput (.measurement k))

private noncomputable def walkCovariance :=
  kalmanPriorCovariance (1 : ScalarMatrix) 1 1 (1 : ScalarMatrix) 1

private noncomputable def walkPrior : ℕ → WalkSample → Fin 1 → ℝ
  | 0 => fun _ _ ↦ walkMean .initial
  | k + 1 => fun ω ↦ (1 : ScalarMatrix) *ᵥ measurementCorrection 1
      (kalmanMeasurementGain (1 : ScalarMatrix) (walkCovariance k) 1)
      (walkPrior k) (walkObservation k) ω

private def control : LQG.Problem := ⟨1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩

private def walkSignal (k : ℕ) (ω : WalkSample) := walkState k ω 0

private noncomputable def estimate (k : ℕ) (ω : WalkSample) :=
  measurementCorrection (1 : ScalarMatrix)
    (kalmanMeasurementGain (1 : ScalarMatrix) (walkCovariance k) 1)
    (walkPrior k) (walkObservation k) ω 0

/-- Filtering and fixed-interval smoothing of a Gaussian random walk with
initial mean two and independent unit-variance noises. -/
private theorem gaussian_randomWalk_two_observations :
    LQG.FilterModel control walkMeasure walkObservation walkSignal estimate ∧
    (walkMeasure[fun ω ↦ walkState 1 ω 0 | observationHistorySpace walkObservation 1]
      =ᵐ[walkMeasure]
      fun ω ↦ 1 + walkObservation 0 ω 0 / 2) ∧
    (walkMeasure[fun ω ↦ walkState 1 ω 0 | observationHistorySpace walkObservation 2]
      =ᵐ[walkMeasure]
      fun ω ↦ (2 + walkObservation 0 ω 0 + 3 * walkObservation 1 ω 0) / 5) ∧
    (walkMeasure[fun ω ↦ walkState 0 ω 0 | observationHistorySpace walkObservation 2]
      =ᵐ[walkMeasure]
      fun ω ↦ (4 + 2 * walkObservation 0 ω 0 + walkObservation 1 ω 0) / 5) ∧
    (let e := walkState 0 - fun ω _ ↦
      (4 + 2 * walkObservation 0 ω 0 + walkObservation 1 ω 0) / 5
    crossCovarianceMatrix walkMeasure e e 0 0 = 2 / 5) := by
  let embed : ℝ →L[ℝ] Fin 1 → ℝ :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hlaw (tag : KalmanInputIndex) : HasLaw (fun ω : WalkSample ↦ ω tag)
      (walkMarginal tag) walkMeasure :=
    (measurePreserving_eval_infinitePi walkMarginal tag).hasLaw
  have hmeas (tag : KalmanInputIndex) : Measurable (walkInput tag) :=
    embed.continuous.measurable.comp (measurable_pi_apply tag)
  have hGaussian (tag : KalmanInputIndex) : HasGaussianLaw (walkInput tag) walkMeasure :=
    (hlaw tag).hasGaussianLaw.map_fun embed
  have hmean (tag : KalmanInputIndex) (i : Fin 1) :
      (∫ ω, walkInput tag ω i ∂walkMeasure) = walkMean tag := by
    simpa using (hlaw tag).integral_eq
  have hcov (tag : KalmanInputIndex) :
      crossCovarianceMatrix walkMeasure (walkInput tag) (walkInput tag) = 1 := by
    ext i j
    change covariance (fun ω : WalkSample ↦ ω tag) (fun ω : WalkSample ↦ ω tag) walkMeasure = _
    rw [covariance_self (measurable_pi_apply tag).aemeasurable, (hlaw tag).variance_eq]
    simp [Matrix.one_apply, Subsingleton.elim i j]
  have hinitCov : crossCovarianceMatrix walkMeasure (walkState 0 - walkPrior 0)
      (walkState 0 - walkPrior 0) = 1 := by
    ext i j
    let X := fun ω : WalkSample ↦ ω KalmanInputIndex.initial
    have hX : Measurable X := measurable_pi_apply _
    change covariance (fun ω ↦ X ω - 2) (fun ω ↦ X ω - 2) walkMeasure = _
    rw [covariance_self (hX.sub_const _).aemeasurable, variance_sub_const hX.aestronglyMeasurable,
      (hlaw .initial).variance_eq]
    simp [Matrix.one_apply, Subsingleton.elim i j]
  let sample (tag : KalmanInputIndex) (r : ℝ) : KalmanInputSpace 1 1 tag := by
    cases tag <;> exact embed r
  have hsample (tag : KalmanInputIndex) : Measurable (sample tag) := by
    cases tag <;> exact embed.continuous.measurable
  have hindep : iIndepFun (kalmanInputFamily (walkState 0)
      (fun k ↦ walkInput (.process k)) (fun k ↦ walkInput (.measurement k))) walkMeasure := by
    convert iIndepFun_infinitePi (P := walkMarginal) hsample using 1
    funext tag ω
    cases tag <;> rfl
  have hfilter := kalmanFilter_eq_condExp_of_independentGaussianInputs walkMeasure
    (1 : ScalarMatrix) 1 1 (1 : ScalarMatrix) 1 PosDef.one
    walkState walkPrior (fun k ↦ walkInput (.process k)) (fun k ↦ walkInput (.measurement k))
    hindep (hmeas .initial) (fun k ↦ hmeas (.process k)) (fun k ↦ hmeas (.measurement k))
    (hGaussian .initial) (fun k ↦ hGaussian (.process k)) (fun k ↦ hGaussian (.measurement k))
    (fun k ↦ hmean (.process k)) (fun k ↦ hmean (.measurement k))
    (by
      funext ω i
      exact (hmean .initial i).symm)
    hinitCov
    (fun k ↦ hcov (.process k)) (fun k ↦ hcov (.measurement k))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h := hfilter 1 0
  constructor
  · have hs (k : ℕ) : Measurable (walkState k) ∧ MemLp (walkSignal k) 2 walkMeasure := by
      induction k with
      | zero => exact ⟨hmeas .initial, (hlaw .initial).hasGaussianLaw.memLp_two⟩
      | succ k ih =>
        have he : walkState (k + 1) = walkState k + walkInput (.process k) := by
          funext ω
          simp [walkState, linearMeasurement]
        constructor
        · rw [he]
          exact ih.1.add (hmeas _)
        · unfold walkSignal
          rw [he]
          exact ih.2.add (hlaw (.process k)).hasGaussianLaw.memLp_two
    apply LQG.of_filter control walkMeasure (prior := fun k ω ↦ walkPrior k ω 0)
    · intro k
      have hy : walkObservation k = walkState k + walkInput (.measurement k) := by
        funext ω
        simp [walkObservation, linearMeasurement]
      rw [hy]
      exact (hs k).1.add (hmeas _)
    · exact fun k ↦ (hs k).2
    · intro k
      have hm := kalmanEstimate_measurable (1 : ScalarMatrix) 1
        (fun i ↦ kalmanMeasurementGain 1 (walkCovariance i) 1) (fun _ ↦ 2)
        walkObservation walkPrior rfl (fun _ ↦ rfl) k
      exact (measurable_pi_apply 0).comp hm.2
    · intro k
      funext ω
      simp only [walkPrior, one_mulVec, control, one_smul]
      rfl
    · exact fun k ↦ hfilter k 0
  have hP1 : walkCovariance 1 = (3 / 2 : ℝ) • (1 : ScalarMatrix) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    norm_num [hi, hj, walkCovariance, kalmanPriorCovariance, kalmanCovarianceStep,
      kalmanPredictionCovariance, josephCovariance, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, unit_gain]
  have hgain1 (i j : Fin 1) : kalmanMeasurementGain (1 : ScalarMatrix) (walkCovariance 1) 1
      i j = 3 / 5 := by
    rw [hP1]
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    norm_num [hi, hj, kalmanMeasurementGain, innovationCovariance, Matrix.mul_apply,
      Matrix.one_apply, Matrix.inv_subsingleton, Ring.inverse_eq_inv]
  have hprior1 (ω : WalkSample) : walkPrior 1 ω 0 = 1 + walkObservation 0 ω 0 / 2 := by
    simp only [walkPrior, one_mulVec, measurementCorrection, Pi.add_apply, measurementInnovation]
    change 2 + ((kalmanMeasurementGain (1 : ScalarMatrix) 1 1) *ᵥ
      (walkObservation 0 ω - fun _ ↦ 2)) 0 = _
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, unit_gain, Pi.sub_apply]
    ring
  let K := fun k ↦ kalmanMeasurementGain (1 : ScalarMatrix) (walkCovariance k) 1
  let f := fun k ↦ measurementCorrection (1 : ScalarMatrix) (K k)
    (walkPrior k) (walkObservation k)
  let Pf := fun k ↦ josephCovariance (1 : ScalarMatrix) (walkCovariance k) 1 (K k)
  let G := fun k ↦ rtsGain (1 : ScalarMatrix) (Pf k) (walkCovariance (k + 1))
  have hpost1 (ω) : f 1 ω 0 = (2 + walkObservation 0 ω 0 + 3 * walkObservation 1 ω 0) / 5 := by
    change measurementCorrection (1 : ScalarMatrix)
      (kalmanMeasurementGain (1 : ScalarMatrix) (walkCovariance 1) 1)
      (walkPrior 1) (walkObservation 1) ω 0 = _
    simp only [measurementCorrection, measurementInnovation, one_mulVec, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, hgain1, Pi.sub_apply, hprior1]
    ring
  have hPD : (walkCovariance 1).PosDef := by
    have hdiag : (3 / 2 : ℝ) • (1 : ScalarMatrix) = diagonal (fun _ ↦ 3 / 2) := by
      ext i j
      simp [Subsingleton.elim i j]
    rw [hP1, hdiag]
    exact PosDef.diagonal (fun _ ↦ by norm_num)
  have hs := rtsSmoother_eq_condExp_of_independentGaussianInputs walkMeasure
    (1 : ScalarMatrix) 1 1 (1 : ScalarMatrix) 1 PosDef.one
    walkState walkPrior (fun k ↦ walkInput (.process k)) (fun k ↦ walkInput (.measurement k))
    hindep (hmeas .initial) (fun k ↦ hmeas (.process k)) (fun k ↦ hmeas (.measurement k))
    (hGaussian .initial) (fun k ↦ hGaussian (.process k)) (fun k ↦ hGaussian (.measurement k))
    (fun k ↦ hmean (.process k)) (fun k ↦ hmean (.measurement k))
    (by
      funext ω i
      exact (hmean .initial i).symm)
    hinitCov (fun k ↦ hcov (.process k)) (fun k ↦ hcov (.measurement k)) 1
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun k hk ↦ by
      have heq : k = 0 := by omega
      subst k
      exact hPD) 0 (by decide)
  have hPf0 : Pf 0 0 0 = 1 / 2 := by
    norm_num [Pf, K, walkCovariance, kalmanPriorCovariance, josephCovariance, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, unit_gain]
  have hPf1 : Pf 1 0 0 = 3 / 5 := by
    simp only [Pf, K, josephCovariance, Matrix.mul_apply, Fin.sum_univ_one, Matrix.sub_apply,
      Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, hgain1]
    norm_num [hP1]
  have hG0 : G 0 0 0 = 1 / 3 := by
    norm_num [G, rtsGain, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.inv_subsingleton, Ring.inverse_eq_inv, hP1, hPf0]
  have hSmooth : rtsEstimate G f walkPrior 1 0 (by decide) =
      fun ω _ ↦ (4 + 2 * walkObservation 0 ω 0 + walkObservation 1 ω 0) / 5 := by
    rw [rtsEstimate_of_lt G f walkPrior (by decide : 0 < 1), rtsEstimate_terminal]
    funext ω i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hf0 : f 0 ω 0 = walkPrior 1 ω 0 := by
      simp only [walkPrior, one_mulVec]
      rfl
    simp only [rtsEstimateStep, Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, hG0, hpost1, hf0, hprior1]
    ring
  have hSmoothCov : rtsCovariance G Pf walkCovariance 1 0 (by decide) 0 0 = 2 / 5 := by
    rw [rtsCovariance_of_lt G Pf walkCovariance (by decide : 0 < 1), rtsCovariance_terminal]
    norm_num [rtsCovarianceStep, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.one_apply, hP1, hPf0, hPf1, hG0]
  change (∀ i, _ =ᵐ[walkMeasure] fun ω ↦ rtsEstimate G f walkPrior 1 0 (by decide) ω i) ∧
    crossCovarianceMatrix walkMeasure
      (walkState 0 - rtsEstimate G f walkPrior 1 0 (by decide))
      (walkState 0 - rtsEstimate G f walkPrior 1 0 (by decide)) =
      rtsCovariance G Pf walkCovariance 1 0 (by decide) at hs
  rw [hSmooth] at hs
  exact ⟨h.1.trans (Eventually.of_forall hprior1), h.2.trans (Eventually.of_forall hpost1),
    hs.1 0, (congrFun (congrFun hs.2 0) 0).trans hSmoothCov⟩

/-- The measured random walk with noisy observations is regulated over two
stages. The first input uses the first Kalman correction, with gain 3/5. -/
private theorem two_stage_optimal :
    let v := LQG.feedback control estimate 2
    LQG.Causal walkMeasure walkObservation v ∧
    (∀ ω, v 0 ω = -(3/5) * (1 + walkObservation 0 ω 0 / 2)) ∧
    (∀ u, LQG.Causal walkMeasure (LQG.readings control (fun _ ↦ 1) walkObservation u) u →
      LQG.cost control walkMeasure walkSignal v 2 ≤ LQG.cost control walkMeasure walkSignal u 2) ∧
    (v 1 =ᵐ[walkMeasure] -((1/2 : ℝ) • walkMeasure[LQG.state control walkSignal v 1 |
      LQG.info (LQG.readings control (fun _ ↦ 1) walkObservation v) 1])) := by
  intro v
  have H := gaussian_randomWalk_two_observations.1
  have h := H.separation 2
  refine ⟨h.1, ?_, (H.optimal_readings 2 (fun _ ↦ 1)).2, ?_⟩
  · intro ω
    have hg : LQG.gain control 1 = 3/5 := by
      norm_num [LQG.gain, LQG.weight, control, LQG.riccati]
    change -(LQG.gain control 1 * (estimate 0 ω + 0)) = _
    rw [hg]
    norm_num [estimate, measurementCorrection, measurementInnovation, walkPrior, walkMean,
      one_mulVec, Matrix.mulVec, dotProduct, walkCovariance, kalmanPriorCovariance, unit_gain]
    ring
  · have hg : LQG.gain control (2 - (1 + 1)) = 1/2 := by
      norm_num [LQG.gain, LQG.weight, control, LQG.riccati]
    have he := H.feedback_eq 2 1 (fun _ ↦ 1)
    rw [hg] at he
    exact he

#print axioms two_stage_optimal
#print axioms kalmanFilter_eq_condExp_of_independentGaussianInputs
#print axioms rtsSmoother_eq_condExp_of_independentGaussianInputs
#print axioms gaussian_randomWalk_two_observations

end KalmanScalarRegression

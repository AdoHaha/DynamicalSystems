/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Estimation.KalmanGaussianInputs
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.InfinitePi

/-! # Smoothing a partially observed random walk with singular predictions -/

open Matrix MeasureTheory ProbabilityTheory Filter DynamicalSystems.Estimation

noncomputable section
namespace SingularPrediction

abbrev Sample := KalmanInputIndex → ℝ
abbrev law (_ : KalmanInputIndex) := gaussianReal 0 1
abbrev μ : Measure Sample := Measure.infinitePi law
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def D : Mat := !![1, 0; 0, 0]
def C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
def embed : ℝ →L[ℝ] Fin 2 → ℝ :=
  ContinuousLinearMap.pi fun i ↦ if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0
def readout : ℝ →L[ℝ] Fin 1 → ℝ := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
def signal (t : KalmanInputIndex) (ω : Sample) := embed (ω t)
def noise (k : ℕ) (ω : Sample) := readout (ω (.measurement k))
def state : ℕ → Sample → Fin 2 → ℝ
  | 0 => signal .initial
  | k + 1 => linearMeasurement (1 : Mat) (state k) (signal (.process k))
def y (k : ℕ) := linearMeasurement C (state k) (noise k)
def P := kalmanPriorCovariance 1 D D C 1
def K (k : ℕ) := kalmanMeasurementGain C (P k) 1
def prior : ℕ → Sample → Fin 2 → ℝ
  | 0 => 0
  | k + 1 => fun ω ↦ (1 : Mat) *ᵥ measurementCorrection C (K k) (prior k) (y k) ω
def filtered (k : ℕ) := measurementCorrection C (K k) (prior k) (y k)
def Pf (k : ℕ) := josephCovariance C (P k) 1 (K k)
def G (k : ℕ) := rtsSupportedGain 1 (Pf k) (P (k + 1))

/-- The measured coordinate has strictly positive prediction variance. The other
coordinate is deterministic, so the usual inverse does not exist. -/
theorem rank_one : P 1 = !![3/2, 0; 0, 0] ∧ (P 1).det = 0 := by
  suffices h : P 1 = !![3/2, 0; 0, 0] by
    exact ⟨h, by rw [h, Matrix.det_fin_two]; norm_num⟩
  have hk : K 0 = !![1/2; 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, P, kalmanPriorCovariance, kalmanMeasurementGain, innovationCovariance,
        Matrix.mul_apply, Matrix.one_apply, Matrix.inv_subsingleton, Ring.inverse_eq_inv,
        Fin.sum_univ_two, Matrix.vecMul, dotProduct, D, C]
  change kalmanPredictionCovariance 1 D (josephCovariance C D 1 (K 0)) = _
  rw [hk]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kalmanPredictionCovariance, josephCovariance, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, D, C]

/-- A random walk in the first coordinate, observed with unit Gaussian noise.
The smoother uses both measurements to recover the initial conditional mean. -/
theorem smooth :
    let out := rtsEstimate G filtered prior 1 0 (by decide)
    (∀ i, μ[fun ω ↦ state 0 ω i | observationHistorySpace y 2] =ᵐ[μ] fun ω ↦ out ω i) ∧
    crossCovarianceMatrix μ (state 0 - out) (state 0 - out) =
      rtsCovariance G Pf P 1 0 (by decide) := by
  have hl (t) : HasLaw (fun ω : Sample ↦ ω t) (law t) μ :=
    (measurePreserving_eval_infinitePi law t).hasLaw
  have hm (t) : (∫ ω : Sample, ω t ∂μ) = 0 := by simpa [law] using (hl t).integral_eq
  have hs (t) (i) : (∫ ω, signal t ω i ∂μ) = 0 := by
    fin_cases i
    · exact hm t
    · exact integral_zero _ _
  have hc (t) : crossCovarianceMatrix μ (signal t) (signal t) = D := by
    ext i j
    fin_cases i <;> fin_cases j
    · change covariance (fun ω : Sample ↦ ω t) (fun ω : Sample ↦ ω t) μ = 1
      rw [covariance_self (measurable_pi_apply t).aemeasurable, (hl t).variance_eq]
      simp [law]
    all_goals simp [crossCovarianceMatrix, signal, embed, D, covariance]
  have hn (k) : crossCovarianceMatrix μ (noise k) (noise k) = 1 := by
    ext i j
    let t := KalmanInputIndex.measurement k
    change covariance (fun ω : Sample ↦ ω t) (fun ω : Sample ↦ ω t) μ = _
    rw [covariance_self (measurable_pi_apply t).aemeasurable, (hl t).variance_eq]
    simp [law, Matrix.one_apply, Subsingleton.elim i j]
  let sample (t : KalmanInputIndex) (r : ℝ) : KalmanInputSpace 2 1 t := by
    cases t with
    | initial | process _ => exact embed r
    | measurement _ => exact readout r
  have hsample (t) : Measurable (sample t) := by
    cases t with
    | initial | process _ => exact embed.continuous.measurable
    | measurement _ => exact readout.continuous.measurable
  have hi : iIndepFun (kalmanInputFamily (state 0) (fun k ↦ signal (.process k)) noise) μ := by
    convert iIndepFun_infinitePi (P := law) hsample using 1
    funext t ω
    cases t <;> rfl
  have hsm (t) : Measurable (signal t) :=
    embed.continuous.measurable.comp (measurable_pi_apply t)
  exact rtsSupportedSmoother_eq_condExp_of_independentGaussianInputs μ 1 D D C 1 PosDef.one
    state prior (fun k ↦ signal (.process k)) noise hi (hsm .initial)
    (fun k ↦ hsm (.process k)) (fun k ↦ readout.continuous.measurable.comp
      (measurable_pi_apply (KalmanInputIndex.measurement k)))
    ((hl .initial).hasGaussianLaw.map_fun embed)
    (fun k ↦ (hl (.process k)).hasGaussianLaw.map_fun embed)
    (fun k ↦ (hl (.measurement k)).hasGaussianLaw.map_fun readout)
    (fun k ↦ hs (.process k)) (fun k _ ↦ hm (.measurement k))
    (by funext ω i; exact (hs .initial i).symm)
    (by rw [prior, sub_zero]; exact hc .initial) (fun k ↦ hc (.process k)) hn 1
    (fun _ ↦ rfl) (fun _ ↦ rfl) 0 (by decide)

example : rtsSupportedGain 1 D 1 = rtsGain 1 D 1 :=
  rtsSupportedGain_eq_rtsGain _ _ _ PosDef.one

end SingularPrediction

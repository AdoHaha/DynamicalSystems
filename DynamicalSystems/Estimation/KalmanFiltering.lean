/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Estimation.KalmanConditionalMean
public import DynamicalSystems.Estimation.KalmanRecursion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Kalman filtering on the observation history

The correction and prediction steps give conditional means at every finite
time under the stated joint Gaussian laws and noise orthogonality conditions.
The gains are computed from the deterministic covariance recursion.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace DynamicalSystems.Estimation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n m : ℕ}

/-- The first `k` observations, with time and sensor as coordinate indices. -/
def observationHistory (y : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) (j : Fin k × Fin m) : ℝ :=
  y j.1 ω j.2

/-- The information available before observation `k`. -/
abbrev observationHistorySpace (y : ℕ → Ω → Fin m → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (observationHistory y k) inferInstance

omit [MeasurableSpace Ω] in
theorem observationHistorySpace_zero (y : ℕ → Ω → Fin m → ℝ) :
    observationHistorySpace y 0 = ⊥ := by
  have h : observationHistory y 0 = fun _ ↦ 0 := by
    funext ω j
    exact Fin.elim0 j.1
  simp only [observationHistorySpace, h, MeasurableSpace.comap_const]

omit [MeasurableSpace Ω] in
theorem observationHistorySpace_succ (y : ℕ → Ω → Fin m → ℝ) (k : ℕ) :
    observationHistorySpace y (k + 1) =
      observationHistorySpace y k ⊔ MeasurableSpace.comap (y k) inferInstance := by
  have expand (l : ℕ) : observationHistorySpace y l = ⨆ j : Fin l × Fin m,
      MeasurableSpace.comap (fun ω ↦ y j.1 ω j.2) inferInstance :=
    MeasurableSpace.comap_process_pi (fun (j : Fin l × Fin m) ω ↦ y j.1 ω j.2)
  rw [expand (k + 1), expand k, MeasurableSpace.comap_process_pi (fun j ω ↦ y k ω j)]
  let g (j : Fin k × Fin m) := MeasurableSpace.comap (fun ω ↦ y j.1 ω j.2) inferInstance
  let gNext (j : Fin (k + 1) × Fin m) := MeasurableSpace.comap
    (fun ω ↦ y j.1 ω j.2) inferInstance
  let gCurrent (j : Fin m) := MeasurableSpace.comap (fun ω ↦ y k ω j) inferInstance
  change (⨆ j, gNext j) = (⨆ j, g j) ⊔ ⨆ j, gCurrent j
  apply le_antisymm
  · apply iSup_le
    rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · exact le_sup_of_le_right (le_iSup gCurrent j)
    · exact le_sup_of_le_left (le_iSup g (a, j))
  · apply sup_le
    · exact iSup_le fun j ↦ le_iSup gNext (j.1.castSucc, j.2)
    · exact iSup_le fun j ↦ le_iSup gNext (Fin.last k, j)

omit mΩ in
theorem observationHistorySpace_mono (y : ℕ → Ω → Fin m → ℝ) :
    Monotone (observationHistorySpace y) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [observationHistorySpace_succ]
    exact le_sup_left

omit mΩ in
/-- Deterministic Kalman estimates are measurable from the observations that
are available respectively before and after the current measurement. -/
theorem kalmanEstimate_measurable
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin n) (Fin m) ℝ) (initialMean : Fin n → ℝ)
    (y : ℕ → Ω → Fin m → ℝ) (prior : ℕ → Ω → Fin n → ℝ)
    (hinit : prior 0 = fun _ ↦ initialMean)
    (hstep : ∀ k, prior (k + 1) = fun ω ↦ A *ᵥ measurementCorrection C (K k) (prior k) (y k) ω) :
    ∀ k, Measurable[observationHistorySpace y k] (prior k) ∧
      Measurable[observationHistorySpace y (k + 1)]
        (measurementCorrection C (K k) (prior k) (y k)) :=
  fun k ↦ by
    have hpost (j) (hp : Measurable[observationHistorySpace y j] (prior j)) :
        Measurable[observationHistorySpace y (j + 1)]
          (measurementCorrection C (K j) (prior j) (y j)) := by
      rw [observationHistorySpace_succ]
      let g := observationHistorySpace y j ⊔ MeasurableSpace.comap (y j) inferInstance
      have hpr : Measurable[g] (prior j) := hp.mono le_sup_left le_rfl
      have hy : Measurable[g] (y j) := (comap_measurable (y j)).mono le_sup_right le_rfl
      let CL := C.mulVecLin.toContinuousLinearMap
      let KL := (K j).mulVecLin.toContinuousLinearMap
      change Measurable[g] (fun ω ↦ prior j ω + KL (y j ω - CL (prior j ω)))
      exact hpr.add (KL.continuous.measurable.comp (hy.sub (CL.continuous.measurable.comp hpr)))
    have hp : ∀ j, Measurable[observationHistorySpace y j] (prior j) := by
      intro j
      induction j with
      | zero => rw [hinit]; exact measurable_const
      | succ j ih =>
        rw [hstep j]
        exact A.mulVecLin.toContinuousLinearMap.continuous.measurable.comp (hpost j ih)
    exact ⟨hp k, hpost k (hp k)⟩

/-- The prior and posterior means given the actual finite observation history,
using the Kalman gains computed by the covariance recursion. The joint Gaussian
law at each step includes the entire past. The process noise has zero conditional
mean given the observations through that step. -/
theorem kalmanFilter_eq_condExp
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A Q P₀ : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (x prior w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin m → ℝ)
    (hx : ∀ k, Measurable (x k)) (hv : ∀ k, Measurable (v k))
    (hxLp : ∀ k i, MemLp (fun ω ↦ x k ω i) 2 μ)
    (hwLp : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hinit : prior 0 = fun _ i ↦ ∫ ω, x 0 ω i ∂μ)
    (hP₀ : crossCovarianceMatrix μ (x 0 - prior 0) (x 0 - prior 0) = P₀)
    (hwCov : ∀ k, crossCovarianceMatrix μ (w k) (w k) = Q)
    (hvCov : ∀ k, crossCovarianceMatrix μ (v k) (v k) = R) :
    let y := fun k ↦ linearMeasurement C (x k) (v k)
    let P := kalmanPriorCovariance A Q P₀ C R
    let posterior := fun k ↦
      measurementCorrection C (kalmanMeasurementGain C (P k) R) (prior k) (y k)
    (∀ k, x (k + 1) = linearMeasurement A (x k) (w k)) →
    (∀ k, prior (k + 1) = fun ω ↦ A *ᵥ posterior k ω) →
    (∀ k, HasGaussianLaw (fun ω ↦ (((x k - prior k) ω, v k ω), observationHistory y k ω)) μ) →
    (∀ k j, ∫ ω, v k ω j ∂μ = 0) →
    (∀ k, crossCovarianceMatrix μ (x k - prior k) (v k) = 0) →
    (∀ k, crossCovarianceMatrix μ (v k) (observationHistory y k) = 0) →
    (∀ k, crossCovarianceMatrix μ (x k - posterior k) (w k) = 0) →
    (∀ k i, μ[fun ω ↦ w k ω i | observationHistorySpace y (k + 1)] =ᵐ[μ] 0) →
    ∀ k i, (μ[fun ω ↦ x k ω i | observationHistorySpace y k] =ᵐ[μ] fun ω ↦ prior k ω i) ∧
      (μ[fun ω ↦ x k ω i | observationHistorySpace y (k + 1)] =ᵐ[μ] fun ω ↦ posterior k ω i) := by
  intro y P posterior hxStep hpStep hLaw hv₀ hev hvPast hew hwCond
  have hpriorErrorLp (k i) : MemLp (fun ω ↦ (x k - prior k) ω i) 2 μ :=
    ((hLaw k).fst.fst.eval i).memLp_two
  have hvLp (k j) : MemLp (fun ω ↦ v k ω j) 2 μ := ((hLaw k).fst.snd.eval j).memLp_two
  have hpLp (k i) : MemLp (fun ω ↦ prior k ω i) 2 μ := by
    convert (hxLp k i).sub (hpriorErrorLp k i) using 1
    funext ω
    change prior k ω i = x k ω i - (x k ω i - prior k ω i)
    abel
  have hcov (k) : crossCovarianceMatrix μ (x k - prior k) (x k - prior k) = P k :=
    covarianceMatrix_prior_eq_kalmanPriorCovariance μ A Q P₀ C R x prior w v
      (hpriorErrorLp 0) hP₀ hwLp hvLp hwCov hvCov hxStep hpStep hev hew k
  have hyMeas (k) : Measurable (y k) := by
    change Measurable (fun ω ↦ C.mulVecLin.toContinuousLinearMap (x k ω) + v k ω)
    exact (C.mulVecLin.toContinuousLinearMap.continuous.measurable.comp (hx k)).add (hv k)
  have hpastMeas (k) : Measurable (observationHistory y k) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j.2).comp (hyMeas j.1)
  have hestimateMeas := kalmanEstimate_measurable A C (fun k ↦ kalmanMeasurementGain C (P k) R)
    (fun i ↦ ∫ ω, x 0 ω i ∂μ) y prior hinit hpStep
  have hupdate (k) (hprior : Measurable[observationHistorySpace y k] (prior k))
      (hcond : ∀ i, μ[fun ω ↦ x k ω i | observationHistorySpace y k] =ᵐ[μ]
        fun ω ↦ prior k ω i) :
      ∀ i, μ[fun ω ↦ x k ω i | observationHistorySpace y (k + 1)] =ᵐ[μ]
        fun ω ↦ posterior k ω i := by
    have hZ (j) : MemLp (fun ω ↦ observationHistory y k ω j) 2 μ :=
      ((hLaw k).snd.eval j).memLp_two
    obtain ⟨he₀, hePast⟩ := conditionalMean_error_orthogonality μ (hpastMeas k).comap_le
      (hxLp k) (hpLp k) hZ hprior (comap_measurable (observationHistory y k)) hcond
    have hS : (innovationCovariance C (crossCovarianceMatrix μ (x k - prior k) (x k - prior k))
        (crossCovarianceMatrix μ (v k) (v k))).PosDef := by
      rw [hvCov]
      exact innovationCovariance_posDef C (covarianceMatrix_posSemidef μ (hpriorErrorLp k)) hR
    have h := kalmanMeasurementCorrection_eq_condExp_of_history μ C (x k) (prior k) (v k)
      (observationHistory y k) (hx k) (hv k) (hpastMeas k) hprior
      (fun i ↦ (hpLp k i).integrable (by norm_num)) (hLaw k) he₀ (hv₀ k) (hev k)
      hePast (hvPast k) hS
    dsimp only at h
    rw [hcov k, hvCov] at h
    rw [observationHistorySpace_succ]
    exact h
  have hall (k) : ∀ i, μ[fun ω ↦ x k ω i | observationHistorySpace y k] =ᵐ[μ]
      fun ω ↦ prior k ω i := by
    induction k with
    | zero =>
      rw [hinit, observationHistorySpace_zero]
      exact fun _ ↦ Filter.EventuallyEq.of_eq (condExp_bot _)
    | succ k ih =>
      intro i
      rw [hxStep, hpStep]
      exact linearPrediction_eq_condExp μ A (x k) (posterior k) (w k)
        (fun i ↦ (hxLp k i).integrable (by norm_num))
        (fun i ↦ (hwLp k i).integrable (by norm_num))
        (hupdate k (hestimateMeas k).1 ih) (hwCond k) i
  exact fun k i ↦ ⟨hall k i, hupdate k (hestimateMeas k).1 (hall k) i⟩

end DynamicalSystems.Estimation

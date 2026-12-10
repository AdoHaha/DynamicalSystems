/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Estimation.KalmanMeasurement
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional estimation under a Gaussian law

An observation-measurable estimate with a centered, jointly Gaussian error is a
conditional mean when its error has zero cross covariance with the observation.
For a noisy linear measurement the Kalman gain gives precisely this cancellation.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace DynamicalSystems.Estimation

variable {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]

private theorem condExp_error_eq_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : MeasurableSpace Ω} (hg : g ≤ mΩ) {x estimate : Ω → ℝ}
    (hx : Integrable x μ) (he : Integrable estimate μ) (hm : StronglyMeasurable[g] estimate)
    (hcond : μ[x | g] =ᵐ[μ] estimate) : μ[x - estimate | g] =ᵐ[μ] 0 := by
  have hsub := condExp_sub hx he g
  rw [condExp_of_stronglyMeasurable hg hm he] at hsub
  refine hsub.trans ?_
  filter_upwards [hcond] with ω hω
  simp [hω]

private theorem integral_mul_eq_zero_of_condExp_eq_zero
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : MeasurableSpace Ω} (hg : g ≤ mΩ)
    {e z : Ω → ℝ} (he : MemLp e 2 μ) (hz : MemLp z 2 μ)
    (hm : StronglyMeasurable[g] z) (hc : μ[e | g] =ᵐ[μ] 0) :
    (∫ ω, e ω * z ω ∂μ) = 0 := by
  have h := condExp_mul_of_stronglyMeasurable_right hm (he.integrable_mul hz)
    (he.integrable (by norm_num))
  rw [← integral_condExp hg]
  refine integral_eq_zero_of_ae ?_
  change μ[e * z | g] =ᵐ[μ] 0
  filter_upwards [h, hc] with ω hω heω
  change μ[e * z | g] ω = μ[e | g] ω * z ω at hω
  rw [hω, heω]
  exact zero_mul _

/-- The mean-square loss of an observation-measurable competitor exceeds the conditional
mean's loss by the squared distance between the two estimates. -/
theorem conditionalMean_squaredError_decomposition
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : MeasurableSpace Ω} (hg : g ≤ mΩ)
    {x estimate competitor : Ω → ℝ} (hx : MemLp x 2 μ) (he : MemLp estimate 2 μ)
    (hc : MemLp competitor 2 μ) (hme : StronglyMeasurable[g] estimate)
    (hmc : StronglyMeasurable[g] competitor) (hcond : μ[x | g] =ᵐ[μ] estimate) :
    (∫ ω, (x ω - competitor ω) ^ 2 ∂μ) =
      (∫ ω, (x ω - estimate ω) ^ 2 ∂μ) + (∫ ω, (estimate ω - competitor ω) ^ 2 ∂μ) := by
  let e := x - estimate
  let d := estimate - competitor
  have hel2 : MemLp e 2 μ := hx.sub he
  have hdl2 : MemLp d 2 μ := he.sub hc
  have hecond := condExp_error_eq_zero (mΩ := mΩ) hg (hx.integrable (by norm_num))
    (he.integrable (by norm_num)) hme hcond
  have hzero := integral_mul_eq_zero_of_condExp_eq_zero (mΩ := mΩ) hg hel2 hdl2
    (hme.sub hmc) hecond
  calc
    _ = ∫ ω, e ω ^ 2 + d ω ^ 2 + 2 * (e ω * d ω) ∂μ := by
      congr 1
      funext ω
      simp only [e, d, Pi.sub_apply]
      ring
    _ = (∫ ω, e ω ^ 2 + d ω ^ 2 ∂μ) + (∫ ω, 2 * (e ω * d ω) ∂μ) :=
      integral_add (hel2.integrable_sq.add hdl2.integrable_sq)
        ((hel2.integrable_mul hdl2).const_mul (2 : ℝ))
    _ = _ := by
      have hsum : (∫ ω, e ω ^ 2 + d ω ^ 2 ∂μ) =
          (∫ ω, e ω ^ 2 ∂μ) + (∫ ω, d ω ^ 2 ∂μ) :=
        integral_add hel2.integrable_sq hdl2.integrable_sq
      rw [hsum, integral_const_mul, hzero, mul_zero, add_zero]
      rfl

/-- Every square-integrable observation-measurable vector is uncorrelated with
the error of a conditional-mean estimate. That error also has zero mean. -/
theorem conditionalMean_error_orthogonality
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : MeasurableSpace Ω} (hg : g ≤ mΩ)
    {x estimate : Ω → ι → ℝ} {z : Ω → κ → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 μ) (he : ∀ i, MemLp (fun ω ↦ estimate ω i) 2 μ)
    (hz : ∀ j, MemLp (fun ω ↦ z ω j) 2 μ)
    (hme : Measurable[g] estimate) (hmz : Measurable[g] z)
    (hcond : ∀ i, μ[fun ω ↦ x ω i | g] =ᵐ[μ] fun ω ↦ estimate ω i) :
    (∀ i, ∫ ω, (x - estimate) ω i ∂μ = 0) ∧
      @crossCovarianceMatrix Ω ι κ mΩ μ (x - estimate) z = 0 := by
  have hzero (i) : μ[fun ω ↦ (x - estimate) ω i | g] =ᵐ[μ] 0 :=
    condExp_error_eq_zero (mΩ := mΩ) hg ((hx i).integrable (by norm_num))
      ((he i).integrable (by norm_num)) ((measurable_pi_apply i).comp hme).stronglyMeasurable
      (hcond i)
  have hmean (i) : (∫ ω, (x - estimate) ω i ∂μ) = 0 := by
    rw [← integral_condExp hg]
    exact integral_eq_zero_of_ae (hzero i)
  refine ⟨hmean, ?_⟩
  apply Matrix.ext
  intro i j
  have hError : MemLp (fun ω ↦ (x - estimate) ω i) 2 μ := (hx i).sub (he i)
  change covariance (fun ω ↦ (x - estimate) ω i) (fun ω ↦ z ω j) μ = 0
  rw [covariance_eq_sub hError (hz j), hmean, zero_mul, sub_zero]
  exact integral_mul_eq_zero_of_condExp_eq_zero (mΩ := mΩ) hg hError (hz j)
    ((measurable_pi_apply j).comp hmz).stronglyMeasurable (hzero i)

open scoped MatrixOrder in
/-- The conditional mean minimizes the error covariance in Loewner order among all
square-integrable observation-measurable estimates. -/
theorem conditionalMean_error_covariance_le [Finite ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : MeasurableSpace Ω} (hg : g ≤ mΩ)
    {x estimate competitor : Ω → ι → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 μ) (he : ∀ i, MemLp (fun ω ↦ estimate ω i) 2 μ)
    (hc : ∀ i, MemLp (fun ω ↦ competitor ω i) 2 μ)
    (hme : Measurable[g] estimate) (hmc : Measurable[g] competitor)
    (hcond : ∀ i, μ[fun ω ↦ x ω i | g] =ᵐ[μ] fun ω ↦ estimate ω i) :
    @crossCovarianceMatrix Ω ι ι mΩ μ (x - estimate) (x - estimate) ≤
      @crossCovarianceMatrix Ω ι ι mΩ μ (x - competitor) (x - competitor) := by
  let _ := mΩ
  have hd (i) : MemLp (fun ω ↦ (estimate - competitor) ω i) 2 μ := (he i).sub (hc i)
  have hcros := (conditionalMean_error_orthogonality (mΩ := mΩ) μ hg hx he hd hme
    (hme.sub hmc) hcond).2
  have hsum : (x - estimate) + (estimate - competitor) = x - competitor := by abel
  have hadd := covarianceMatrix_add_of_crossCovarianceMatrix_eq_zero μ
    (X := x - estimate) (Y := estimate - competitor) (fun i ↦ (hx i).sub (he i)) hd hcros
  rw [hsum] at hadd
  rw [hadd]
  exact le_add_of_nonneg_right (covarianceMatrix_posSemidef μ hd).nonneg

/-- A centered Gaussian error uncorrelated with the observations has zero conditional mean.
Consequently an observation-measurable estimate with this error is the conditional mean. -/
theorem gaussianConditionalMean_of_uncorrelated_error
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Finite ι] [Finite κ]
    {x estimate : Ω → ι → ℝ} {y : Ω → κ → ℝ}
    (he : Measurable (x - estimate)) (hy : Measurable y)
    (hgauss : HasGaussianLaw (fun ω ↦ ((x - estimate) ω, y ω)) μ)
    (hest : Measurable[MeasurableSpace.comap y inferInstance] estimate)
    (hestInt : ∀ i, Integrable (fun ω ↦ estimate ω i) μ)
    (hmean : ∀ i, ∫ ω, (x - estimate) ω i ∂μ = 0)
    (hcov : crossCovarianceMatrix μ (x - estimate) y = 0) (i : ι) :
    μ[fun ω ↦ x ω i | MeasurableSpace.comap y inferInstance] =ᵐ[μ] fun ω ↦ estimate ω i := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let e := x - estimate
  let my : MeasurableSpace Ω := MeasurableSpace.comap y inferInstance
  have hindep : IndepFun e y μ :=
    hgauss.indepFun_of_covariance_eval fun j k ↦ congrFun (congrFun hcov j) k
  have herr :
      μ[fun ω ↦ e ω i | my] =ᵐ[μ] 0 := by
    have hme : Measurable[MeasurableSpace.comap e inferInstance] (fun ω ↦ e ω i) :=
      (measurable_pi_apply i).comp (comap_measurable e)
    have h := condExp_indep_eq he.comap_le hy.comap_le hme.stronglyMeasurable
      ((IndepFun_iff_Indep e y μ).mp hindep)
    have hzero : (∫ ω, e ω i ∂μ) = 0 := hmean i
    rw [hzero] at h
    exact h
  have hestMeas : Measurable[my] (fun ω ↦ estimate ω i) :=
    (measurable_pi_apply i).comp hest
  have h := condExp_add (hestInt i) (hgauss.fst.eval i).integrable my
  have hx : (fun ω ↦ estimate ω i) + (fun ω ↦ e ω i) = fun ω ↦ x ω i := by
    funext ω
    simp [e]
  rw [hx, condExp_of_stronglyMeasurable hy.comap_le hestMeas.stronglyMeasurable (hestInt i)] at h
  refine h.trans ?_
  filter_upwards [herr] with ω hω
  change estimate ω i + μ[fun ω ↦ e ω i | my] ω = estimate ω i
  rw [hω]
  exact add_zero _

variable {n m : ℕ}

/-- The conditional mean of a noisy linear prediction is the prediction of the conditional
mean whenever the process noise has zero conditional mean given the available data. -/
theorem linearPrediction_eq_condExp
    (μ : Measure Ω) {g : MeasurableSpace Ω}
    (A : Matrix (Fin m) (Fin n) ℝ) (x estimate : Ω → Fin n → ℝ) (w : Ω → Fin m → ℝ)
    (hx : ∀ i, Integrable (fun ω ↦ x ω i) μ) (hw : ∀ j, Integrable (fun ω ↦ w ω j) μ)
    (hcond : ∀ i, μ[fun ω ↦ x ω i | g] =ᵐ[μ] fun ω ↦ estimate ω i)
    (hnoise : ∀ j, μ[fun ω ↦ w ω j | g] =ᵐ[μ] 0) (j : Fin m) :
    μ[fun ω ↦ linearMeasurement A x w ω j | g] =ᵐ[μ] fun ω ↦ (A *ᵥ estimate ω) j := by
  let term (i : Fin n) : Ω → ℝ := A j i • fun ω ↦ x ω i
  have hterm (i : Fin n) : Integrable (term i) μ := (hx i).smul (A j i)
  have hstep (i : Fin n) :
      μ[term i | g] =ᵐ[μ] A j i • fun ω ↦ estimate ω i :=
    (condExp_smul (A j i) (fun ω ↦ x ω i) g).trans ((hcond i).const_smul _)
  have hsum : (fun ω ↦ (A *ᵥ x ω) j) = ∑ i, term i := by
    funext ω
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, term, Pi.smul_apply, smul_eq_mul]
  have hadd := condExp_add (integrable_finsetSum' Finset.univ fun i _ ↦ hterm i) (hw j) g
  change μ[(fun ω ↦ (A *ᵥ x ω) j) + (fun ω ↦ w ω j) | g] =ᵐ[μ] _
  rw [hsum]
  refine (hadd.trans ((condExp_finsetSum (s := Finset.univ) (fun i _ ↦ hterm i) g).add
    (hnoise j))).trans ?_
  filter_upwards [Filter.eventually_all.mpr hstep] with ω hω
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hω i

private theorem covariance_prior_innovation (μ : Measure Ω) [IsProbabilityMeasure μ]
    {e : Ω → Fin n → ℝ} {v : Ω → Fin m → ℝ}
    (C : Matrix (Fin m) (Fin n) ℝ)
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 μ) (hv : ∀ j, MemLp (fun ω ↦ v ω j) 2 μ)
    (hev : crossCovarianceMatrix μ e v = 0) :
    crossCovarianceMatrix μ e (fun ω ↦ C *ᵥ e ω + v ω) =
      crossCovarianceMatrix μ e e * Cᵀ := by
  have hC (j : Fin m) : MemLp (fun ω ↦ (C *ᵥ e ω) j) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ ↦ (he k).const_mul _
  have hmul := crossCovarianceMatrix_mulVec μ he he (1 : Matrix (Fin n) (Fin n) ℝ) C
  simp only [one_mulVec, Matrix.one_mul] at hmul
  ext i j
  have hij := congrFun (congrFun hev i) j
  change covariance (fun ω ↦ e ω i) (fun ω ↦ v ω j) μ = 0 at hij
  change covariance (fun ω ↦ e ω i) ((fun ω ↦ (C *ᵥ e ω) j) + fun ω ↦ v ω j) μ = _
  rw [covariance_add_right (he i) (hC j) (hv j), hij, add_zero]
  exact congrFun (congrFun hmul i) j

/-- Given a Gaussian prior error and noise orthogonal to the observation history, the
Kalman correction is the conditional mean given the history and the current measurement.
The prior is history-measurable, and only the innovation covariance must be positive definite. -/
theorem kalmanMeasurementCorrection_eq_condExp_of_history
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {κ : Type*} [Finite κ] (C : Matrix (Fin m) (Fin n) ℝ) (x prior : Ω → Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (past : Ω → κ → ℝ)
    (hx : Measurable x) (hv : Measurable v) (hpast : Measurable past)
    (hprior : Measurable[MeasurableSpace.comap past inferInstance] prior)
    (hpriorInt : ∀ i, Integrable (fun ω ↦ prior ω i) μ)
    (hgauss : HasGaussianLaw (fun ω ↦ (((x - prior) ω, v ω), past ω)) μ)
    (he₀ : ∀ i, ∫ ω, (x - prior) ω i ∂μ = 0) (hv₀ : ∀ j, ∫ ω, v ω j ∂μ = 0)
    (hev : crossCovarianceMatrix μ (x - prior) v = 0)
    (hepast : crossCovarianceMatrix μ (x - prior) past = 0)
    (hvpast : crossCovarianceMatrix μ v past = 0)
    (hS : (innovationCovariance C (crossCovarianceMatrix μ (x - prior) (x - prior))
      (crossCovarianceMatrix μ v v)).PosDef) :
    let P := crossCovarianceMatrix μ (x - prior) (x - prior)
    let R := crossCovarianceMatrix μ v v
    let y := linearMeasurement C x v
    ∀ i, μ[fun ω ↦ x ω i |
        MeasurableSpace.comap past inferInstance ⊔ MeasurableSpace.comap y inferInstance] =ᵐ[μ]
      fun ω ↦ measurementCorrection C (kalmanMeasurementGain C P R) prior y ω i := by
  classical
  let _ := Fintype.ofFinite κ
  dsimp only
  let e := x - prior
  let P := crossCovarianceMatrix μ e e
  let R := crossCovarianceMatrix μ v v
  let K := kalmanMeasurementGain C P R
  let y := linearMeasurement C x v
  let I := measurementInnovation C prior y
  let estimate := measurementCorrection C K prior y
  let history : Ω → κ ⊕ Fin m → ℝ := fun ω ↦ Sum.elim (past ω) (I ω)
  let CL := C.mulVecLin.toContinuousLinearMap
  let KL := K.mulVecLin.toContinuousLinearMap
  have he (i) : MemLp (fun ω ↦ e ω i) 2 μ := (hgauss.fst.fst.eval i).memLp_two
  have hvLp (j) : MemLp (fun ω ↦ v ω j) 2 μ := (hgauss.fst.snd.eval j).memLp_two
  have hI : I = fun ω ↦ C *ᵥ e ω + v ω :=
    measurementInnovation_linearMeasurement C x prior v
  let fst := ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)
  let snd := ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)
  let innov := CL.comp fst + snd
  let old := ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × (Fin m → ℝ)) (κ → ℝ)
  let hist := ContinuousLinearMap.snd ℝ ((Fin n → ℝ) × (Fin m → ℝ)) (κ → ℝ)
  let flatten := (LinearEquiv.sumPiEquivProdPi ℝ κ (Fin m) (fun _ ↦ ℝ)).symm
    |>.toContinuousLinearEquiv.toContinuousLinearMap
  have hLaw : HasGaussianLaw (fun ω ↦ ((x - estimate) ω, history ω)) μ := by
    convert hgauss.map (((fst - KL.comp innov).comp old).prod
      (flatten.comp (hist.prod (innov.comp old)))) using 1
    funext ω
    apply Prod.ext
    · change x ω - (prior ω + K *ᵥ I ω) = (x ω - prior ω) - K *ᵥ (C *ᵥ e ω + v ω)
      rw [hI]
      abel
    · change Sum.elim (past ω) (I ω) = Sum.elim (past ω) (C *ᵥ e ω + v ω)
      rw [hI]
  have hIC (j) : MemLp (fun ω ↦ I ω j) 2 μ := (hLaw.snd.eval (Sum.inr j)).memLp_two
  have hKI (i) : MemLp (fun ω ↦ (K *ᵥ I ω) i) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ ↦ (hIC k).const_mul _
  have herror : x - estimate = e - fun ω ↦ K *ᵥ I ω := by
    funext ω
    change x ω - (prior ω + K *ᵥ I ω) = (x ω - prior ω) - K *ᵥ I ω
    abel
  have hcross : crossCovarianceMatrix μ (x - estimate) I = 0 := by
    have hleft : crossCovarianceMatrix μ e I = P * Cᵀ := by
      rw [hI]
      exact covariance_prior_innovation μ C he hvLp hev
    have hright : crossCovarianceMatrix μ (fun ω ↦ K *ᵥ I ω) I = P * Cᵀ := by
      have h := crossCovarianceMatrix_mulVec μ hIC hIC K (1 : Matrix (Fin m) (Fin m) ℝ)
      simp only [one_mulVec, transpose_one, Matrix.mul_one] at h
      rw [h, covarianceMatrix_measurementInnovation μ C x prior v he hvLp hev]
      exact kalmanMeasurementGain_mul_innovationCovariance C P R hS
    rw [herror]
    ext i j
    change covariance ((fun ω ↦ e ω i) - fun ω ↦ (K *ᵥ I ω) i) (fun ω ↦ I ω j) μ = 0
    rw [covariance_sub_left (he i) (hKI i) (hIC j)]
    exact sub_eq_zero.mpr (congrFun (congrFun (hleft.trans hright.symm) i) j)
  have hcrossPast : crossCovarianceMatrix μ (x - estimate) past = 0 := by
    have hZ (j) : MemLp (fun ω ↦ past ω j) 2 μ := (hgauss.snd.eval j).memLp_two
    have hCe (j : Fin m) : MemLp (fun ω ↦ (C *ᵥ e ω) j) 2 μ :=
      memLp_finsetSum Finset.univ fun k _ ↦ (he k).const_mul _
    have hCeZ := crossCovarianceMatrix_mulVec μ he hZ C (1 : Matrix κ κ ℝ)
    simp only [one_mulVec, transpose_one, Matrix.mul_one] at hCeZ
    change crossCovarianceMatrix μ (fun ω ↦ C *ᵥ e ω) past =
      C * crossCovarianceMatrix μ (x - prior) past at hCeZ
    rw [hepast, Matrix.mul_zero] at hCeZ
    have hIZ : crossCovarianceMatrix μ I past = 0 := by
      rw [hI]
      ext i j
      change covariance ((fun ω ↦ (C *ᵥ e ω) i) + fun ω ↦ v ω i) (fun ω ↦ past ω j) μ = 0
      rw [covariance_add_left (hCe i) (hvLp i) (hZ j)]
      rw [show covariance (fun ω ↦ (C *ᵥ e ω) i) (fun ω ↦ past ω j) μ = 0 from
        congrFun (congrFun hCeZ i) j,
        show covariance (fun ω ↦ v ω i) (fun ω ↦ past ω j) μ = 0 from
          congrFun (congrFun hvpast i) j, add_zero]
    have hKIZ := crossCovarianceMatrix_mulVec μ hIC hZ K (1 : Matrix κ κ ℝ)
    simp only [one_mulVec, transpose_one, Matrix.mul_one, hIZ, Matrix.mul_zero] at hKIZ
    rw [herror]
    ext i j
    change covariance ((fun ω ↦ e ω i) - fun ω ↦ (K *ᵥ I ω) i) (fun ω ↦ past ω j) μ = 0
    rw [covariance_sub_left (he i) (hKI i) (hZ j),
      show covariance (fun ω ↦ e ω i) (fun ω ↦ past ω j) μ = 0 from
        congrFun (congrFun hepast i) j,
      show covariance (fun ω ↦ (K *ᵥ I ω) i) (fun ω ↦ past ω j) μ = 0 from
        congrFun (congrFun hKIZ i) j, sub_zero]
  have hcrossHistory : crossCovarianceMatrix μ (x - estimate) history = 0 := by
    ext i j
    cases j with
    | inl j => exact congrFun (congrFun hcrossPast i) j
    | inr j => exact congrFun (congrFun hcross i) j
  have hmeasPrior := hprior.mono hpast.comap_le le_rfl
  have hmeasI : Measurable I := by
    change Measurable (fun ω ↦ CL (x ω) + v ω - CL (prior ω))
    fun_prop
  let equiv := MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ Fin m ↦ ℝ)
  have hmeasHistory : Measurable history :=
    equiv.symm.measurable.comp (hpast.prodMk hmeasI)
  have hpair : Measurable[MeasurableSpace.comap history inferInstance] (fun ω ↦ (past ω, I ω)) :=
    equiv.measurable.comp (comap_measurable history)
  have hpriorHist := hprior.mono hpair.fst.comap_le le_rfl
  have hest : Measurable[MeasurableSpace.comap history inferInstance] estimate := by
    change Measurable[MeasurableSpace.comap history inferInstance] (fun ω ↦ prior ω + KL (I ω))
    exact hpriorHist.add (KL.continuous.measurable.comp hpair.snd)
  have hmeasErr : Measurable (x - estimate) := hx.sub (hest.mono hmeasHistory.comap_le le_rfl)
  have hmean := (linearMeasurement_centered_errors μ C K x prior v he hvLp he₀ hv₀).2
  have hestInt (i) : Integrable (fun ω ↦ estimate ω i) μ :=
    (hpriorInt i).add ((hKI i).integrable (by norm_num))
  let observations := fun ω ↦ (past ω, y ω)
  have hcomap : MeasurableSpace.comap observations inferInstance =
      MeasurableSpace.comap history inferInstance := by
    apply le_antisymm
    · apply Measurable.comap_le
      have hy : y = fun ω ↦ I ω + CL (prior ω) := by
        funext ω
        change y ω = y ω - C *ᵥ prior ω + C *ᵥ prior ω
        abel
      have hyHist : Measurable[MeasurableSpace.comap history inferInstance] y := by
        rw [hy]
        exact hpair.snd.add (CL.continuous.measurable.comp hpriorHist)
      exact hpair.fst.prodMk hyHist
    · apply Measurable.comap_le
      have hob : Measurable[MeasurableSpace.comap observations inferInstance] observations :=
        comap_measurable observations
      have hpriorObs := hprior.mono hob.fst.comap_le le_rfl
      exact equiv.symm.measurable.comp
        (hob.fst.prodMk (hob.snd.sub (CL.continuous.measurable.comp hpriorObs)))
  change ∀ i, μ[fun ω ↦ x ω i |
      MeasurableSpace.comap past inferInstance ⊔ MeasurableSpace.comap y inferInstance] =ᵐ[μ]
    fun ω ↦ estimate ω i
  rw [← MeasurableSpace.comap_prodMk past y]
  change ∀ i, μ[fun ω ↦ x ω i | MeasurableSpace.comap observations inferInstance] =ᵐ[μ]
    fun ω ↦ estimate ω i
  rw [hcomap]
  exact gaussianConditionalMean_of_uncorrelated_error μ hmeasErr hmeasHistory hLaw hest hestInt
    hmean hcrossHistory

/-- With a deterministic prior mean and jointly Gaussian prior error and measurement noise,
the Kalman measurement correction is the conditional mean given the noisy measurement. -/
theorem kalmanMeasurementCorrection_eq_condExp
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Matrix (Fin m) (Fin n) ℝ) (x : Ω → Fin n → ℝ) (prior : Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (hx : Measurable x) (hv : Measurable v)
    (hgauss : HasGaussianLaw (fun ω ↦ (x ω - prior, v ω)) μ)
    (he₀ : ∀ i, ∫ ω, (x ω - prior) i ∂μ = 0) (hv₀ : ∀ j, ∫ ω, v ω j ∂μ = 0)
    (hev : crossCovarianceMatrix μ (fun ω ↦ x ω - prior) v = 0)
    (hS : (innovationCovariance C (crossCovarianceMatrix μ (fun ω ↦ x ω - prior)
      (fun ω ↦ x ω - prior)) (crossCovarianceMatrix μ v v)).PosDef) :
    let P := crossCovarianceMatrix μ (fun ω ↦ x ω - prior) (fun ω ↦ x ω - prior)
    let R := crossCovarianceMatrix μ v v
    let y := linearMeasurement C x v
    ∀ i, μ[fun ω ↦ x ω i | MeasurableSpace.comap y inferInstance] =ᵐ[μ]
      fun ω ↦ measurementCorrection C (kalmanMeasurementGain C P R) (fun _ ↦ prior) y ω i := by
  let past : Ω → Fin 0 → ℝ := 0
  let data := (Fin n → ℝ) × (Fin m → ℝ)
  let L : data →L[ℝ] data × (Fin 0 → ℝ) := (ContinuousLinearMap.id ℝ data).prod 0
  have hlaw : HasGaussianLaw (fun ω ↦ ((x ω - prior, v ω), past ω)) μ := hgauss.map L
  have hePast : crossCovarianceMatrix μ (x - (fun _ ↦ prior)) past = 0 := by
    ext i j
    exact Fin.elim0 j
  have hvPast : crossCovarianceMatrix μ v past = 0 := by
    ext i j
    exact Fin.elim0 j
  have h := kalmanMeasurementCorrection_eq_condExp_of_history μ C x (fun _ ↦ prior) v past
    hx hv measurable_const measurable_const (fun i ↦ integrable_const (prior i)) hlaw
    he₀ hv₀ hev hePast hvPast hS
  dsimp only at h ⊢
  have herr : x - (fun _ ↦ prior) = fun ω ↦ x ω - prior := by
    funext ω
    rw [Pi.sub_apply]
  rw [← herr]
  simpa only [show past = (fun _ ↦ 0) from rfl, MeasurableSpace.comap_const, bot_sup_eq] using h

end DynamicalSystems.Estimation

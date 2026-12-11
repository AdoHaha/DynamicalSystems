/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Estimation.KalmanFiltering

/-!
# Rauch–Tung–Striebel fixed-interval smoothing

The backward gain subtracts a multiple of the next prediction error from
the current filtering error. Orthogonality of this residual gives the
covariance recursion. Its conditional mean given the full observations gives
the corresponding recursion for the estimate.

The backward updates are equations (5.51)–(5.53) in Crassidis and Junkins,
*Optimal Estimation of Dynamic Systems*, 2nd edition, §5.1.1.2.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter

namespace DynamicalSystems.Estimation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}

/-- The RTS gain formed from the filtered covariance and the next predicted covariance. -/
def rtsGain (A filtered predicted : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  filtered * Aᵀ * predicted⁻¹

/-- One backward RTS update of the state estimate. -/
def rtsEstimateStep (G : Matrix (Fin n) (Fin n) ℝ)
    (filtered predicted smoothNext : Ω → Fin n → ℝ) : Ω → Fin n → ℝ :=
  fun ω ↦ filtered ω + G *ᵥ (smoothNext ω - predicted ω)

/-- One backward RTS covariance update. -/
def rtsCovarianceStep (G filtered predicted smoothNext : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  filtered + G * (smoothNext - predicted) * Gᵀ

/-- The RTS estimate at time `k` given all measurements through time `N`. -/
def rtsEstimate (G : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (filtered predicted : ℕ → Ω → Fin n → ℝ) (N k : ℕ) (hk : k ≤ N) : Ω → Fin n → ℝ :=
  Nat.decreasingInduction (motive := fun _ _ ↦ Ω → Fin n → ℝ)
    (fun j _ next ↦ rtsEstimateStep (G j) (filtered j) (predicted (j + 1)) next)
    (filtered N) hk

/-- The RTS covariance at time `k` given all measurements through time `N`. -/
def rtsCovariance (G filtered predicted : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (N k : ℕ) (hk : k ≤ N) : Matrix (Fin n) (Fin n) ℝ :=
  Nat.decreasingInduction (motive := fun _ _ ↦ Matrix (Fin n) (Fin n) ℝ)
    (fun j _ next ↦ rtsCovarianceStep (G j) (filtered j) (predicted (j + 1)) next)
    (filtered N) hk

omit mΩ in
@[simp]
theorem rtsEstimate_terminal (G : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (filtered predicted : ℕ → Ω → Fin n → ℝ) (N : ℕ) :
    rtsEstimate G filtered predicted N N le_rfl = filtered N :=
  Nat.decreasingInduction_self _ _

@[simp]
theorem rtsCovariance_terminal (G filtered predicted : ℕ → Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    rtsCovariance G filtered predicted N N le_rfl = filtered N :=
  Nat.decreasingInduction_self _ _

omit mΩ in
theorem rtsEstimate_of_lt (G : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (filtered predicted : ℕ → Ω → Fin n → ℝ) {k N : ℕ} (hk : k < N) :
    rtsEstimate G filtered predicted N k hk.le =
      rtsEstimateStep (G k) (filtered k) (predicted (k + 1))
        (rtsEstimate G filtered predicted N (k + 1) hk) :=
  Nat.decreasingInduction_succ_left _ _ hk hk.le

theorem rtsCovariance_of_lt (G filtered predicted : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {k N : ℕ} (hk : k < N) :
    rtsCovariance G filtered predicted N k hk.le =
      rtsCovarianceStep (G k) (filtered k) (predicted (k + 1))
        (rtsCovariance G filtered predicted N (k + 1) hk) :=
  Nat.decreasingInduction_succ_left _ _ hk hk.le

/-- The RTS gain solves the backward regression normal equation. -/
theorem rtsGain_mul_prediction (A P S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    rtsGain A P S * S = P * Aᵀ := by
  have hd := (isUnit_iff_isUnit_det S).mp hS.isUnit
  rw [rtsGain, Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]

/-- The backward residual removes the component of the filtered error
that is linearly explained by the next prediction error. -/
def rtsResidual (G : Matrix (Fin n) (Fin n) ℝ) (filteredError predictionError : Ω → Fin n → ℝ) :
    Ω → Fin n → ℝ :=
  filteredError - fun ω ↦ G *ᵥ predictionError ω

/-- The backward residual is uncorrelated with the next prediction error,
and its covariance is the corresponding Schur complement. -/
theorem rtsResidual_covariance_of_normal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A P S G : Matrix (Fin n) (Fin n) ℝ) (hn : G * S = P * Aᵀ)
    {E F : Ω → Fin n → ℝ}
    (hE : ∀ i, MemLp (fun ω ↦ E ω i) 2 μ) (hF : ∀ i, MemLp (fun ω ↦ F ω i) 2 μ)
    (hP : crossCovarianceMatrix μ E E = P) (hpred : crossCovarianceMatrix μ F F = S)
    (hEF : crossCovarianceMatrix μ E F = P * Aᵀ) :
    let r := rtsResidual G E F
    crossCovarianceMatrix μ r F = 0 ∧
      crossCovarianceMatrix μ r r = P - G * S * Gᵀ := by
  intro r
  let GF := fun ω ↦ G *ᵥ F ω
  have hGF := memLp_mulVec_coordinate hF G
  have hr (i) : MemLp (fun ω ↦ r ω i) 2 μ := (hE i).sub (hGF i)
  have hcross : crossCovarianceMatrix μ r F = 0 := by
    change crossCovarianceMatrix μ (E - GF) F = 0
    rw [crossCovarianceMatrix_sub_left μ (X := E) (Y := GF) hE hGF hF,
      crossCovarianceMatrix_mulVec_left μ hF hF, hEF, hpred, hn,
      sub_self]
  have hrGF : crossCovarianceMatrix μ r GF = 0 := by
    rw [crossCovarianceMatrix_mulVec_right μ hr hF, hcross, Matrix.zero_mul]
  have hsum : r + GF = E := by
    change E - GF + GF = E
    abel
  have hc := covarianceMatrix_add_of_crossCovarianceMatrix_eq_zero μ hr hGF hrGF
  rw [hsum, hP, crossCovarianceMatrix_mulVec μ hF hF G G, hpred] at hc
  exact ⟨hcross, eq_sub_of_add_eq hc.symm⟩

/-- The backward residual is uncorrelated with the next prediction error,
and its covariance is the corresponding Schur complement. -/
theorem rtsResidual_covariance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A P S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    {E F : Ω → Fin n → ℝ}
    (hE : ∀ i, MemLp (fun ω ↦ E ω i) 2 μ) (hF : ∀ i, MemLp (fun ω ↦ F ω i) 2 μ)
    (hP : crossCovarianceMatrix μ E E = P) (hpred : crossCovarianceMatrix μ F F = S)
    (hEF : crossCovarianceMatrix μ E F = P * Aᵀ) :
    let G := rtsGain A P S
    let r := rtsResidual G E F
    crossCovarianceMatrix μ r F = 0 ∧
      crossCovarianceMatrix μ r r = P - G * S * Gᵀ := by
  exact rtsResidual_covariance_of_normal μ A P S _ (rtsGain_mul_prediction A P S hS)
    hE hF hP hpred hEF

/-- One backward RTS step preserves the conditional-mean and error-covariance
interpretations when its residual has zero conditional mean given all the data
and is uncorrelated with the next state. -/
theorem rtsEstimateStep_condExp_and_covariance
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : MeasurableSpace Ω} (hg : g ≤ mΩ)
    (G P S T : Matrix (Fin n) (Fin n) ℝ)
    (x xNext filtered predicted smoothNext : Ω → Fin n → ℝ)
    (hxNext : ∀ i, MemLp (fun ω ↦ xNext ω i) 2 μ)
    (hfiltered : ∀ i, MemLp (fun ω ↦ filtered ω i) 2 μ)
    (hpredicted : ∀ i, MemLp (fun ω ↦ predicted ω i) 2 μ)
    (hsmooth : ∀ i, MemLp (fun ω ↦ smoothNext ω i) 2 μ)
    (hmf : Measurable[g] filtered) (hmp : Measurable[g] predicted)
    (hms : Measurable[g] smoothNext)
    (hnext : ∀ i, μ[fun ω ↦ xNext ω i | g] =ᵐ[μ] fun ω ↦ smoothNext ω i)
    (hT : @crossCovarianceMatrix Ω (Fin n) (Fin n) mΩ μ
      (xNext - smoothNext) (xNext - smoothNext) = T) :
    let r := rtsResidual G (x - filtered) (xNext - predicted)
    (∀ i, MemLp (fun ω ↦ r ω i) 2 μ) →
    (∀ i, μ[fun ω ↦ r ω i | g] =ᵐ[μ] 0) →
    @crossCovarianceMatrix Ω (Fin n) (Fin n) mΩ μ r xNext = 0 →
    @crossCovarianceMatrix Ω (Fin n) (Fin n) mΩ μ r r = P - G * S * Gᵀ →
    let out := rtsEstimateStep G filtered predicted smoothNext
    Measurable[g] out ∧ (∀ i, MemLp (fun ω ↦ out ω i) 2 μ) ∧
      (∀ i, μ[fun ω ↦ x ω i | g] =ᵐ[μ] fun ω ↦ out ω i) ∧
      @crossCovarianceMatrix Ω (Fin n) (Fin n) mΩ μ (x - out) (x - out) =
        rtsCovarianceStep G P S T := by
  intro r hr hrCond hrNext hrCov out
  let _ := mΩ
  have hG : Measurable (fun u : Fin n → ℝ ↦ G *ᵥ u) :=
    G.mulVecLin.toContinuousLinearMap.continuous.measurable
  have hmo : Measurable[g] out :=
    hmf.add (hG.comp (hms.sub hmp))
  have hoLp (i) : MemLp (fun ω ↦ out ω i) 2 μ :=
    (hfiltered i).add (memLp_mulVec_coordinate (X := smoothNext - predicted)
      (fun j ↦ (hsmooth j).sub (hpredicted j)) G i)
  let b := filtered - fun ω ↦ G *ᵥ predicted ω
  have hmb : Measurable[g] b := hmf.sub (hG.comp hmp)
  have hb (i) : Integrable (fun ω ↦ b ω i) μ :=
    ((hfiltered i).sub (memLp_mulVec_coordinate hpredicted G i)).integrable (by norm_num)
  have hbCond (i) : μ[fun ω ↦ b ω i | g] = fun ω ↦ b ω i :=
    condExp_of_stronglyMeasurable hg ((measurable_pi_apply i).comp hmb).stronglyMeasurable (hb i)
  have hlin := linearPrediction_eq_condExp (mΩ := mΩ) μ G xNext smoothNext r
    (fun i ↦ (hxNext i).integrable (by norm_num)) (fun i ↦ (hr i).integrable (by norm_num))
    hnext hrCond
  have hout (i) : μ[fun ω ↦ x ω i | g] =ᵐ[μ] fun ω ↦ out ω i := by
    have hsplit : (fun ω ↦ x ω i) = (fun ω ↦ b ω i) +
        fun ω ↦ linearMeasurement G xNext r ω i := by
      funext ω
      change x ω i = (filtered ω - G *ᵥ predicted ω) i +
        (G *ᵥ xNext ω + (x ω - filtered ω - G *ᵥ (xNext ω - predicted ω))) i
      simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
      abel
    have hlp : Integrable (fun ω ↦ linearMeasurement G xNext r ω i) μ :=
      ((memLp_mulVec_coordinate hxNext G i).add (hr i)).integrable (by norm_num)
    rw [hsplit]
    refine (condExp_add (hb i) hlp g).trans ?_
    rw [hbCond]
    filter_upwards [hlin i] with ω hω
    change (filtered ω - G *ᵥ predicted ω) i +
      μ[fun ω ↦ linearMeasurement G xNext r ω i | g] ω = out ω i
    rw [hω]
    simp only [out, rtsEstimateStep, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
    abel
  have hrSmooth : crossCovarianceMatrix μ r smoothNext = 0 := by
    have h := conditionalMean_error_orthogonality (mΩ := mΩ) μ hg (x := r)
      (estimate := 0) (z := smoothNext) hr (fun i ↦ MemLp.zero) hsmooth measurable_const hms hrCond
    simpa only [sub_zero] using h.2
  let E := xNext - smoothNext
  have hE (i) : MemLp (fun ω ↦ E ω i) 2 μ := (hxNext i).sub (hsmooth i)
  have hrE : crossCovarianceMatrix μ r E = 0 := by
    change crossCovarianceMatrix μ r (xNext - smoothNext) = 0
    rw [crossCovarianceMatrix_sub_right μ hr hxNext hsmooth, hrNext, hrSmooth, sub_zero]
  let GE := fun ω ↦ G *ᵥ E ω
  have hGE := memLp_mulVec_coordinate hE G
  have hrGE : crossCovarianceMatrix μ r GE = 0 := by
    rw [crossCovarianceMatrix_mulVec_right μ hr hE, hrE, Matrix.zero_mul]
  have heq : x - out = r + GE := by
    funext ω
    change x ω - (filtered ω + G *ᵥ (smoothNext ω - predicted ω)) =
      x ω - filtered ω - G *ᵥ (xNext ω - predicted ω) + G *ᵥ (xNext ω - smoothNext ω)
    simp only [Matrix.mulVec_sub]
    abel
  refine ⟨hmo, hoLp, hout, ?_⟩
  rw [heq, covarianceMatrix_add_of_crossCovarianceMatrix_eq_zero μ hr hGE hrGE,
    crossCovarianceMatrix_mulVec μ hE hE, hrCov, show crossCovarianceMatrix μ E E = T from hT,
    rtsCovarianceStep, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Backward induction identifies each RTS estimate and covariance with the
conditional mean and its actual error covariance over the fixed interval. -/
theorem rtsSmoother_eq_condExp_and_covariance
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : MeasurableSpace Ω} (hg : g ≤ mΩ)
    (G P S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x filtered predicted : ℕ → Ω → Fin n → ℝ) (N : ℕ)
    (hx : ∀ k i, MemLp (fun ω ↦ x k ω i) 2 μ)
    (hf : ∀ k i, MemLp (fun ω ↦ filtered k ω i) 2 μ)
    (hp : ∀ k i, MemLp (fun ω ↦ predicted k ω i) 2 μ)
    (hmf : ∀ k ≤ N, Measurable[g] (filtered k))
    (hmp : ∀ k < N, Measurable[g] (predicted (k + 1)))
    (hterm : ∀ i, μ[fun ω ↦ x N ω i | g] =ᵐ[μ] fun ω ↦ filtered N ω i)
    (hP : @crossCovarianceMatrix Ω (Fin n) (Fin n) mΩ μ
      (x N - filtered N) (x N - filtered N) = P N)
    (hr : ∀ k < N,
      let r := rtsResidual (G k) (x k - filtered k) (x (k + 1) - predicted (k + 1))
      (∀ i, MemLp (fun ω ↦ r ω i) 2 μ) ∧ (∀ i, μ[fun ω ↦ r ω i | g] =ᵐ[μ] 0) ∧
      @crossCovarianceMatrix Ω (Fin n) (Fin n) mΩ μ r (x (k + 1)) = 0 ∧
      @crossCovarianceMatrix Ω (Fin n) (Fin n) mΩ μ r r = P k - G k * S (k + 1) * (G k)ᵀ)
    (k : ℕ) (hk : k ≤ N) :
    let out := rtsEstimate G filtered predicted N k hk
    Measurable[g] out ∧ (∀ i, MemLp (fun ω ↦ out ω i) 2 μ) ∧
      (∀ i, μ[fun ω ↦ x k ω i | g] =ᵐ[μ] fun ω ↦ out ω i) ∧
      @crossCovarianceMatrix Ω (Fin n) (Fin n) mΩ μ (x k - out) (x k - out) =
        rtsCovariance G P S N k hk := by
  induction hk using Nat.decreasingInduction with
  | self =>
    simpa only [rtsEstimate_terminal, rtsCovariance_terminal] using
      (show _ from ⟨hmf N le_rfl, hf N, hterm, hP⟩)
  | of_succ j hj ih =>
    obtain ⟨hm, hlp, hc, hcov⟩ := ih
    obtain ⟨hrLp, hrCond, hrNext, hrCov⟩ := hr j hj
    dsimp only
    rw [rtsEstimate_of_lt G filtered predicted hj, rtsCovariance_of_lt G P S hj]
    exact rtsEstimateStep_condExp_and_covariance (mΩ := mΩ) μ hg (G j) (P j) (S (j + 1))
      (rtsCovariance G P S N (j + 1) hj) (x j) (x (j + 1)) (filtered j) (predicted (j + 1))
      (rtsEstimate G filtered predicted N (j + 1) hj) (hx (j + 1)) (hf j) (hp (j + 1)) hlp
      (hmf j hj.le) (hmp j hj) hm hc hcov hrLp hrCond hrNext hrCov

end DynamicalSystems.Estimation

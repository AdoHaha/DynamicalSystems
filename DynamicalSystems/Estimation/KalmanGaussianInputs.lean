/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Estimation.KalmanSupportedGain
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# Kalman filtering from independent Gaussian inputs

The state, prior estimate, and observation history are affine functions of
finite prefixes of the primitive inputs. This gives their joint Gaussian laws
and independence from each unused noise block.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace DynamicalSystems.Estimation

/-- The mutually independent vector inputs of a linear Gaussian state-space model. -/
inductive KalmanInputIndex
  | initial
  | process (k : ℕ)
  | measurement (k : ℕ)
  deriving DecidableEq

/-- The initial state and process noise have state dimension, and the measurement noise
has sensor dimension. -/
abbrev KalmanInputSpace (n m : ℕ) (i : KalmanInputIndex) :=
  Fin (match i with
    | .initial | .process _ => n
    | .measurement _ => m) → ℝ

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n m : ℕ}

/-- Assemble the primitive random vectors into one family for mutual independence. -/
def kalmanInputFamily (initial : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin m → ℝ) : (i : KalmanInputIndex) → Ω → KalmanInputSpace n m i
  | .initial => initial
  | .process k => w k
  | .measurement k => v k

private def pastInputs (k : ℕ) : Finset KalmanInputIndex :=
  { .initial } ∪ (Finset.range k).image .process ∪ (Finset.range k).image .measurement

private theorem mem_pastInputs_initial (k : ℕ) : KalmanInputIndex.initial ∈ pastInputs k := by
  simp [pastInputs]

private theorem mem_pastInputs_process {j k : ℕ} (h : j < k) :
    KalmanInputIndex.process j ∈ pastInputs k := by
  simp [pastInputs, h]

private theorem mem_pastInputs_measurement {j k : ℕ} (h : j < k) :
    KalmanInputIndex.measurement j ∈ pastInputs k := by
  simp [pastInputs, h]

private theorem pastInputs_mono : Monotone pastInputs := by
  intro j k hjk
  exact Finset.union_subset_union
    (Finset.union_subset_union (fun _ h ↦ h) (Finset.image_subset_image (Finset.range_mono hjk)))
    (Finset.image_subset_image (Finset.range_mono hjk))

private theorem measurement_not_mem_pastInputs (k : ℕ) :
    KalmanInputIndex.measurement k ∉ pastInputs k := by
  simp [pastInputs]

private theorem process_not_mem_through_measurement (k : ℕ) :
    KalmanInputIndex.process k ∉ insert (.measurement k) (pastInputs k) := by
  simp [pastInputs]

private theorem future_process_not_mem {k j : ℕ} (h : k ≤ j) :
    KalmanInputIndex.process j ∉ pastInputs k := by
  simp [pastInputs, Nat.not_lt_of_ge h]

private theorem future_measurement_not_mem {k j : ℕ} (h : k ≤ j) :
    KalmanInputIndex.measurement j ∉ pastInputs k := by
  simp [pastInputs, Nat.not_lt_of_ge h]

private abbrev InputBlock (n m : ℕ) (s : Finset KalmanInputIndex) :=
  (i : s) → KalmanInputSpace n m i.1

private def inputBlock (inputs : (i : KalmanInputIndex) → Ω → KalmanInputSpace n m i)
    (s : Finset KalmanInputIndex) (ω : Ω) : InputBlock n m s :=
  fun i ↦ inputs i.1 ω

private def inputProjection {s : Finset KalmanInputIndex} {i : KalmanInputIndex} (hi : i ∈ s) :
    InputBlock n m s →ᴬ[ℝ] KalmanInputSpace n m i :=
  (ContinuousLinearMap.proj (R := ℝ) (⟨i, hi⟩ : s)).toContinuousAffineMap

private def matrixAffine {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (Fin b → ℝ) →ᴬ[ℝ] (Fin a → ℝ) :=
  M.mulVecLin.toContinuousLinearMap.toContinuousAffineMap

private def correctionAffine {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (C : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (X Prior : E →ᴬ[ℝ] (Fin n → ℝ)) (V : E →ᴬ[ℝ] (Fin m → ℝ)) :
    E →ᴬ[ℝ] (Fin n → ℝ) :=
  Prior + (matrixAffine K).comp ((matrixAffine C).comp X + V - (matrixAffine C).comp Prior)

private def affinePi {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (f : ι → E →ᴬ[ℝ] ℝ) : E →ᴬ[ℝ] (ι → ℝ) :=
  ⟨AffineMap.pi (fun i ↦ (f i).toAffineMap), continuous_pi (fun i ↦ (f i).continuous)⟩

private theorem hasGaussianLaw_affine {μ : Measure Ω} {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    {X : Ω → E} (hX : HasGaussianLaw X μ) (L : E →ᴬ[ℝ] F) :
    HasGaussianLaw (fun ω ↦ L (X ω)) μ := by
  let Z := fun ω ↦ L.contLinear (X ω)
  have hZ : HasGaussianLaw Z μ := hX.map_fun L.contLinear
  have := hZ.isGaussian_map
  have hShift : Measurable (fun z : F ↦ z + L 0) :=
    (continuous_id.add continuous_const).measurable
  have hEq : (fun ω ↦ L (X ω)) = (fun z ↦ z + L 0) ∘ Z := by
    funext ω
    exact congrFun L.decomp (X ω)
  rw [hEq]
  refine ⟨hShift.comp_aemeasurable hZ.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hShift.aemeasurable hZ.aemeasurable]
  infer_instance

private theorem hasGaussianLaw_inputBlock {μ : Measure Ω}
    {inputs : (i : KalmanInputIndex) → Ω → KalmanInputSpace n m i}
    (hindep : iIndepFun inputs μ) (hlaw : ∀ i, HasGaussianLaw (inputs i) μ)
    (s : Finset KalmanInputIndex) : HasGaussianLaw (inputBlock inputs s) μ :=
  (hindep.precomp Subtype.val_injective).hasGaussianLaw (fun (i : s) ↦ hlaw i)

private theorem indepFun_inputBlock_of_not_mem {μ : Measure Ω}
    {inputs : (i : KalmanInputIndex) → Ω → KalmanInputSpace n m i}
    (hindep : iIndepFun inputs μ) (hmeas : ∀ i, Measurable (inputs i))
    {s : Finset KalmanInputIndex} {i : KalmanInputIndex} (hi : i ∉ s) :
    IndepFun (inputBlock inputs s) (inputs i) μ := by
  have h := hindep.indepFun_finset s {i} (Finset.disjoint_singleton_right.mpr hi) hmeas
  exact h.comp measurable_id (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} :
    Finset KalmanInputIndex)))

omit [MeasurableSpace Ω] in
private theorem affine_state_prior
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin n) (Fin m) ℝ) (initialMean : Fin n → ℝ)
    (x prior w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin m → ℝ)
    (hinit : prior 0 = fun _ ↦ initialMean)
    (hx : ∀ k, x (k + 1) = linearMeasurement A (x k) (w k))
    (hp : ∀ k, prior (k + 1) = fun ω ↦ A *ᵥ measurementCorrection C (K k) (prior k)
      (linearMeasurement C (x k) (v k)) ω)
    (s : Finset KalmanInputIndex) :
    ∀ k, pastInputs k ⊆ s →
      ∃ (X Prior : InputBlock n m s →ᴬ[ℝ] (Fin n → ℝ)),
        (∀ ω, X (inputBlock (kalmanInputFamily (x 0) w v) s ω) = x k ω) ∧
        (∀ ω, Prior (inputBlock (kalmanInputFamily (x 0) w v) s ω) = prior k ω) := by
  intro k
  induction k with
  | zero =>
    intro hs
    exact ⟨inputProjection (hs (mem_pastInputs_initial 0)), .const ℝ _ initialMean,
      fun _ ↦ rfl, fun ω ↦ congrFun hinit.symm ω⟩
  | succ k ih =>
    intro hs
    obtain ⟨X, Prior, hX, hPrior⟩ := ih ((pastInputs_mono (Nat.le_succ k)).trans hs)
    let W := inputProjection (n := n) (m := m)
      (hs (mem_pastInputs_process (Nat.lt_succ_self k)))
    let V := inputProjection (n := n) (m := m)
      (hs (mem_pastInputs_measurement (Nat.lt_succ_self k)))
    let Posterior := correctionAffine C (K k) X Prior V
    refine ⟨(matrixAffine A).comp X + W, (matrixAffine A).comp Posterior, ?_, ?_⟩
    · intro ω
      rw [hx k]
      change A *ᵥ X _ + w k ω = A *ᵥ x k ω + w k ω
      rw [hX]
    · intro ω
      rw [hp k]
      change A *ᵥ (Prior _ + (K k) *ᵥ (C *ᵥ X _ + v k ω - C *ᵥ Prior _)) =
        A *ᵥ (prior k ω + (K k) *ᵥ (C *ᵥ x k ω + v k ω - C *ᵥ prior k ω))
      rw [hX, hPrior]

omit [MeasurableSpace Ω] in
private theorem affine_observation_history
    (C : Matrix (Fin m) (Fin n) ℝ) (x w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin m → ℝ) (s : Finset KalmanInputIndex) (k : ℕ)
    (hs : ∀ j : Fin k, pastInputs j ⊆ s ∧ KalmanInputIndex.measurement j ∈ s)
    (hstate : ∀ j, pastInputs j ⊆ s → ∃ X : InputBlock n m s →ᴬ[ℝ] (Fin n → ℝ),
      ∀ ω, X (inputBlock (kalmanInputFamily (x 0) w v) s ω) = x j ω) :
    ∃ H : InputBlock n m s →ᴬ[ℝ] (Fin k × Fin m → ℝ),
      ∀ ω, H (inputBlock (kalmanInputFamily (x 0) w v) s ω) =
        observationHistory (fun j ↦ linearMeasurement C (x j) (v j)) k ω := by
  let data := inputBlock (kalmanInputFamily (x 0) w v) s
  have hcoord (j : Fin k × Fin m) : ∃ f : InputBlock n m s →ᴬ[ℝ] ℝ,
      ∀ ω, f (data ω) = (linearMeasurement C (x j.1) (v j.1) ω) j.2 := by
    obtain ⟨X, hX⟩ := hstate j.1 (hs j.1).1
    let V := inputProjection (n := n) (m := m) (hs j.1).2
    let eval : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j.2
    refine ⟨eval.toContinuousAffineMap.comp ((matrixAffine C).comp X + V), fun ω ↦ ?_⟩
    change (C *ᵥ X (data ω) + v j.1 ω) j.2 = (C *ᵥ x j.1 ω + v j.1 ω) j.2
    rw [hX]
  choose F hF using hcoord
  exact ⟨affinePi F, fun ω ↦ funext fun j ↦ hF j ω⟩

private theorem crossCovarianceMatrix_eq_zero_of_indepFun
    {μ : Measure Ω} {ι κ : Type*} {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (h : IndepFun X Y μ) (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) : crossCovarianceMatrix μ X Y = 0 := by
  apply Matrix.ext
  intro i j
  exact (h.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero (hX i) (hY j)

/-- In the linear Gaussian model, mutual independence of the initial state, all process
noises, and all measurement noises supplies the finite-history laws and noise orthogonality
of the recursive Kalman filter. The prior and posterior are conditional means given their
respective observation histories. -/
theorem kalmanFilter_eq_condExp_of_independentGaussianInputs
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A Q P₀ : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (x prior w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin m → ℝ)
    (hindep : iIndepFun (kalmanInputFamily (x 0) w v) μ)
    (hx₀ : Measurable (x 0)) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (hx₀Gaussian : HasGaussianLaw (x 0) μ)
    (hwGaussian : ∀ k, HasGaussianLaw (w k) μ)
    (hvGaussian : ∀ k, HasGaussianLaw (v k) μ)
    (hw₀ : ∀ k i, ∫ ω, w k ω i ∂μ = 0) (hv₀ : ∀ k j, ∫ ω, v k ω j ∂μ = 0)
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
    ∀ k i, (μ[fun ω ↦ x k ω i | observationHistorySpace y k] =ᵐ[μ] fun ω ↦ prior k ω i) ∧
      (μ[fun ω ↦ x k ω i | observationHistorySpace y (k + 1)] =ᵐ[μ] fun ω ↦ posterior k ω i) := by
  intro y P posterior hxStep hpStep
  let K := fun k ↦ kalmanMeasurementGain C (P k) R
  let inputs := kalmanInputFamily (x 0) w v
  let data := inputBlock inputs
  have hm (i : KalmanInputIndex) : Measurable (inputs i) := by
    cases i with
    | initial => exact hx₀
    | process k => exact hw k
    | measurement k => exact hv k
  have hlaw (i : KalmanInputIndex) : HasGaussianLaw (inputs i) μ := by
    cases i with
    | initial => exact hx₀Gaussian
    | process k => exact hwGaussian k
    | measurement k => exact hvGaussian k
  have hdata (s : Finset KalmanInputIndex) : Measurable (data s) :=
    Measurable.of_eval fun i ↦ hm i.1
  have hdataLaw (s : Finset KalmanInputIndex) : HasGaussianLaw (data s) μ :=
    hasGaussianLaw_inputBlock hindep hlaw s
  have hstate := affine_state_prior A C K (fun i ↦ ∫ ω, x 0 ω i ∂μ)
    x prior w v hinit hxStep hpStep
  have hhistory (s : Finset KalmanInputIndex) (k : ℕ)
      (hs : ∀ j : Fin k, pastInputs j ⊆ s ∧ KalmanInputIndex.measurement j ∈ s) :
      ∃ H : InputBlock n m s →ᴬ[ℝ] (Fin k × Fin m → ℝ),
        ∀ ω, H (data s ω) = observationHistory y k ω :=
    affine_observation_history C x w v s k hs fun j hj ↦ by
      obtain ⟨X, _, hX, _⟩ := hstate s j hj
      exact ⟨X, hX⟩
  have hpast (k) (s) (hs : pastInputs k ⊆ s) :
      ∃ H : InputBlock n m s →ᴬ[ℝ] (Fin k × Fin m → ℝ),
        ∀ ω, H (data s ω) = observationHistory y k ω :=
    hhistory s k fun j ↦ ⟨(pastInputs_mono j.isLt.le).trans hs,
      hs (mem_pastInputs_measurement j.isLt)⟩
  have hxData (k) : Measurable (x k) ∧ HasGaussianLaw (x k) μ := by
    obtain ⟨X, _, hX, _⟩ := hstate (pastInputs k) k (fun _ h ↦ h)
    have hEq : (fun ω ↦ X (data (pastInputs k) ω)) = x k := funext hX
    rw [← hEq]
    exact ⟨X.continuous.measurable.comp (hdata _), hasGaussianLaw_affine (hdataLaw _) X⟩
  have hwLp (k i) : MemLp (fun ω ↦ w k ω i) 2 μ := ((hwGaussian k).eval i).memLp_two
  have hvLp (k j) : MemLp (fun ω ↦ v k ω j) 2 μ := ((hvGaussian k).eval j).memLp_two
  have hstepLaw (k) :
      HasGaussianLaw (fun ω ↦ (((x k - prior k) ω, v k ω), observationHistory y k ω)) μ := by
    let s := insert (.measurement k) (pastInputs k)
    have hs : pastInputs k ⊆ s := Finset.subset_insert _ _
    obtain ⟨X, Prior, hX, hPrior⟩ := hstate s k hs
    obtain ⟨H, hH⟩ := hpast k s hs
    let V := inputProjection (n := n) (m := m)
      (show KalmanInputIndex.measurement k ∈ s from Finset.mem_insert_self _ _)
    have h := hasGaussianLaw_affine (hdataLaw s) (((X - Prior).prod V).prod H)
    refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    change ((X (data s ω) - Prior (data s ω), v k ω), H (data s ω)) =
      ((x k ω - prior k ω, v k ω), observationHistory y k ω)
    rw [hX, hPrior, hH]
  have hmeasurement (k) :
      crossCovarianceMatrix μ (x k - prior k) (v k) = 0 ∧
      crossCovarianceMatrix μ (v k) (observationHistory y k) = 0 := by
    let s := pastInputs k
    obtain ⟨X, Prior, hX, hPrior⟩ := hstate s k (fun _ h ↦ h)
    obtain ⟨H, hH⟩ := hpast k s (fun _ h ↦ h)
    have hfresh : IndepFun (data s) (v k) μ :=
      indepFun_inputBlock_of_not_mem hindep hm (measurement_not_mem_pastInputs k)
    have hE : (X - Prior) ∘ data s = x k - prior k := by
      funext ω
      change X (data s ω) - Prior (data s ω) = x k ω - prior k ω
      rw [hX, hPrior]
    have hErrV := hfresh.comp (X - Prior).continuous.measurable measurable_id
    have hPastV := hfresh.comp H.continuous.measurable measurable_id
    rw [hE, Function.id_comp] at hErrV
    rw [show H ∘ data s = observationHistory y k from funext hH, Function.id_comp] at hPastV
    exact ⟨crossCovarianceMatrix_eq_zero_of_indepFun hErrV
      (fun i ↦ ((hstepLaw k).fst.fst.eval i).memLp_two) (hvLp k),
      crossCovarianceMatrix_eq_zero_of_indepFun hPastV.symm (hvLp k)
        (fun j ↦ ((hstepLaw k).snd.eval j).memLp_two)⟩
  have hprocess (k) :
      crossCovarianceMatrix μ (x k - posterior k) (w k) = 0 ∧
      ∀ i, μ[fun ω ↦ w k ω i | observationHistorySpace y (k + 1)] =ᵐ[μ] 0 := by
    let s := insert (.measurement k) (pastInputs k)
    have hs : pastInputs k ⊆ s := Finset.subset_insert _ _
    obtain ⟨X, Prior, hX, hPrior⟩ := hstate s k hs
    obtain ⟨H, hH⟩ := hhistory s (k + 1) (fun j ↦ by
      have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
      refine ⟨(pastInputs_mono hj).trans hs, ?_⟩
      rcases hj.eq_or_lt with heq | hlt
      · rw [heq]
        exact Finset.mem_insert_self _ _
      · exact hs (mem_pastInputs_measurement hlt))
    let V := inputProjection (n := n) (m := m)
      (show KalmanInputIndex.measurement k ∈ s from Finset.mem_insert_self _ _)
    let Posterior := correctionAffine C (K k) X Prior V
    let Error := X - Posterior
    have hE : Error ∘ data s = x k - posterior k := by
      funext ω
      change X (data s ω) -
        (Prior (data s ω) + (K k) *ᵥ (C *ᵥ X (data s ω) + v k ω - C *ᵥ Prior (data s ω))) =
        x k ω - (prior k ω + (K k) *ᵥ (C *ᵥ x k ω + v k ω - C *ᵥ prior k ω))
      rw [hX, hPrior]
    have hfresh : IndepFun (data s) (w k) μ :=
      indepFun_inputBlock_of_not_mem hindep hm (process_not_mem_through_measurement k)
    have hErrW := hfresh.comp Error.continuous.measurable measurable_id
    rw [hE, Function.id_comp] at hErrW
    have hErrorLaw := hasGaussianLaw_affine (hdataLaw s) Error
    change HasGaussianLaw (Error ∘ data s) μ at hErrorLaw
    rw [hE] at hErrorLaw
    refine ⟨crossCovarianceMatrix_eq_zero_of_indepFun hErrW
      (fun i ↦ (hErrorLaw.eval i).memLp_two) (hwLp k), fun i ↦ ?_⟩
    have hHistW := hfresh.comp H.continuous.measurable measurable_id
    rw [show H ∘ data s = observationHistory y (k + 1) from funext hH,
      Function.id_comp] at hHistW
    have hmeasH : Measurable (observationHistory y (k + 1)) := by
      rw [← show H ∘ data s = observationHistory y (k + 1) from funext hH]
      exact H.continuous.measurable.comp (hdata s)
    have hcoord := ((measurable_pi_apply i).comp (comap_measurable (w k))).stronglyMeasurable
    have h := condExp_indep_eq (hw k).comap_le hmeasH.comap_le hcoord
      ((IndepFun_iff_Indep (w k) (observationHistory y (k + 1)) μ).mp hHistW.symm)
    change μ[fun ω ↦ w k ω i | observationHistorySpace y (k + 1)] =ᵐ[μ]
      fun _ ↦ ∫ ω, w k ω i ∂μ at h
    rw [hw₀] at h
    exact h
  exact kalmanFilter_eq_condExp μ A Q P₀ C R hR x prior w v
    (fun k ↦ (hxData k).1) hv (fun k i ↦ ((hxData k).2.eval i).memLp_two)
    hwLp hinit hP₀ hwCov hvCov hxStep hpStep hstepLaw hv₀
    (fun k ↦ (hmeasurement k).1) (fun k ↦ (hmeasurement k).2)
    (fun k ↦ (hprocess k).1) (fun k ↦ (hprocess k).2)

/-- The RTS fixed-interval smoother yields the conditional mean of every state
given all observations through time `N`, and the backward covariance recursion
gives its actual error covariance. The joint laws and orthogonality are derived
from the independent Gaussian primitive inputs. Any solution of the backward
normal equations works, even for singular predictions. -/
theorem rtsSmoother_eq_condExp_of_normal
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A Q P₀ : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (x prior w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin m → ℝ)
    (hindep : iIndepFun (kalmanInputFamily (x 0) w v) μ)
    (hx₀ : Measurable (x 0)) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (hx₀Gaussian : HasGaussianLaw (x 0) μ)
    (hwGaussian : ∀ k, HasGaussianLaw (w k) μ)
    (hvGaussian : ∀ k, HasGaussianLaw (v k) μ)
    (hw₀ : ∀ k i, ∫ ω, w k ω i ∂μ = 0) (hv₀ : ∀ k j, ∫ ω, v k ω j ∂μ = 0)
    (hinit : prior 0 = fun _ i ↦ ∫ ω, x 0 ω i ∂μ)
    (hP₀ : crossCovarianceMatrix μ (x 0 - prior 0) (x 0 - prior 0) = P₀)
    (hwCov : ∀ k, crossCovarianceMatrix μ (w k) (w k) = Q)
    (hvCov : ∀ k, crossCovarianceMatrix μ (v k) (v k) = R) (N : ℕ)
    (G : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    let y := fun k ↦ linearMeasurement C (x k) (v k)
    let P := kalmanPriorCovariance A Q P₀ C R
    let K := fun k ↦ kalmanMeasurementGain C (P k) R
    let filtered := fun k ↦ measurementCorrection C (K k) (prior k) (y k)
    let Pf := fun k ↦ josephCovariance C (P k) R (K k)
    (∀ k, x (k + 1) = linearMeasurement A (x k) (w k)) →
    (∀ k, prior (k + 1) = fun ω ↦ A *ᵥ filtered k ω) →
    (∀ k < N, (Pf k).PosSemidef → Q.PosSemidef → G k * P (k + 1) = Pf k * Aᵀ) →
    ∀ k (hk : k ≤ N),
      let out := rtsEstimate G filtered prior N k hk
      (∀ i, μ[fun ω ↦ x k ω i | observationHistorySpace y (N + 1)] =ᵐ[μ]
        fun ω ↦ out ω i) ∧
      crossCovarianceMatrix μ (x k - out) (x k - out) = rtsCovariance G Pf P N k hk := by
  intro y P K filtered Pf hxStep hpStep hnormal
  let inputs := kalmanInputFamily (x 0) w v
  let data := inputBlock inputs
  have hm (i : KalmanInputIndex) : Measurable (inputs i) := by
    cases i with
    | initial => exact hx₀
    | process k => exact hw k
    | measurement k => exact hv k
  have hLaw (i : KalmanInputIndex) : HasGaussianLaw (inputs i) μ := by
    cases i with
    | initial => exact hx₀Gaussian
    | process k => exact hwGaussian k
    | measurement k => exact hvGaussian k
  have hDataMeas (s) : Measurable (data s) := Measurable.of_eval fun i ↦ hm i.1
  have hDataLaw (s) : HasGaussianLaw (data s) μ := hasGaussianLaw_inputBlock hindep hLaw s
  have hState := affine_state_prior A C K (fun i ↦ ∫ ω, x 0 ω i ∂μ)
    x prior w v hinit hxStep hpStep
  have hHistory (s) (k) (hs : pastInputs k ⊆ s) :
      ∃ H : InputBlock n m s →ᴬ[ℝ] (Fin k × Fin m → ℝ),
        ∀ ω, H (data s ω) = observationHistory y k ω :=
    affine_observation_history C x w v s k
      (fun j ↦ ⟨(pastInputs_mono j.isLt.le).trans hs, hs (mem_pastInputs_measurement j.isLt)⟩)
      fun j hj ↦ by
        obtain ⟨X, _, hX, _⟩ := hState s j hj
        exact ⟨X, hX⟩
  have hFiltered (s) (k) (hs : pastInputs k ⊆ s) (hvS : KalmanInputIndex.measurement k ∈ s) :
      ∃ L : InputBlock n m s →ᴬ[ℝ] (Fin n → ℝ), ∀ ω, L (data s ω) = filtered k ω := by
    obtain ⟨X, Prior, hX, hPrior⟩ := hState s k hs
    refine ⟨correctionAffine C (K k) X Prior (inputProjection hvS), fun ω ↦ ?_⟩
    change Prior (data s ω) + K k *ᵥ
      (C *ᵥ X (data s ω) + v k ω - C *ᵥ Prior (data s ω)) =
      prior k ω + K k *ᵥ (C *ᵥ x k ω + v k ω - C *ᵥ prior k ω)
    rw [hX, hPrior]
  have hStateData (k) : Measurable (x k) ∧ HasGaussianLaw (x k) μ ∧
      HasGaussianLaw (prior k) μ := by
    let s := pastInputs k
    obtain ⟨X, Prior, hX, hPrior⟩ := hState s k (fun _ h ↦ h)
    rw [← funext hX, ← funext hPrior]
    exact ⟨X.continuous.measurable.comp (hDataMeas s), hasGaussianLaw_affine (hDataLaw s) X,
      hasGaussianLaw_affine (hDataLaw s) Prior⟩
  have hX (k i) : MemLp (fun ω ↦ x k ω i) 2 μ := ((hStateData k).2.1.eval i).memLp_two
  have hPrior (k i) : MemLp (fun ω ↦ prior k ω i) 2 μ := ((hStateData k).2.2.eval i).memLp_two
  have hF (k i) : MemLp (fun ω ↦ filtered k ω i) 2 μ := by
    let s := pastInputs (k + 1)
    obtain ⟨L, hL⟩ := hFiltered s k (pastInputs_mono (Nat.le_succ k))
      (mem_pastInputs_measurement (Nat.lt_succ_self k))
    rw [← funext hL]
    exact ((hasGaussianLaw_affine (hDataLaw s) L).eval i).memLp_two
  have hW (k i) : MemLp (fun ω ↦ w k ω i) 2 μ := ((hwGaussian k).eval i).memLp_two
  have hV (k j) : MemLp (fun ω ↦ v k ω j) 2 μ := ((hvGaussian k).eval j).memLp_two
  have hZ (k j) : MemLp (fun ω ↦ observationHistory y k ω j) 2 μ := by
    change MemLp (fun ω ↦ (C *ᵥ x j.1 ω + v j.1 ω) j.2) 2 μ
    exact (memLp_mulVec_coordinate (hX j.1) C j.2).add (hV j.1 j.2)
  have hZm (k) : Measurable (observationHistory y k) := by
    obtain ⟨L, hL⟩ := hHistory (pastInputs k) k (fun _ h ↦ h)
    rw [← funext hL]
    exact L.continuous.measurable.comp (hDataMeas _)
  have hFilterCond := kalmanFilter_eq_condExp_of_independentGaussianInputs μ A Q P₀ C R hR
    x prior w v hindep hx₀ hw hv hx₀Gaussian hwGaussian hvGaussian hw₀ hv₀ hinit hP₀
    hwCov hvCov hxStep hpStep
  have hFilterMeas := kalmanEstimate_measurable A C K (fun i ↦ ∫ ω, x 0 ω i ∂μ)
    y prior hinit hpStep
  have hAffineNoise {ι : Type} [Fintype ι] {s} {tag : KalmanInputIndex} (htag : tag ∉ s)
      (L : InputBlock n m s →ᴬ[ℝ] (ι → ℝ)) :
      IndepFun (L ∘ data s) (inputs tag) μ := by
    have hfresh := indepFun_inputBlock_of_not_mem hindep hm htag
    simpa only [Function.id_comp] using hfresh.comp L.continuous.measurable measurable_id
  have hev (k) : crossCovarianceMatrix μ (x k - prior k) (v k) = 0 := by
    let s := pastInputs k
    obtain ⟨X, Prior, hXeq, hPeq⟩ := hState s k (fun _ h ↦ h)
    have h := hAffineNoise (measurement_not_mem_pastInputs k) (X - Prior)
    have heq : (X - Prior) ∘ data s = x k - prior k := by
      funext ω
      change X (data s ω) - Prior (data s ω) = x k ω - prior k ω
      rw [hXeq, hPeq]
    rw [heq] at h
    exact crossCovarianceMatrix_eq_zero_of_indepFun h
      (fun i ↦ (hX k i).sub (hPrior k i)) (hV k)
  have hew (k) : crossCovarianceMatrix μ (x k - filtered k) (w k) = 0 := by
    let s := insert (.measurement k) (pastInputs k)
    have hs : pastInputs k ⊆ s := Finset.subset_insert _ _
    obtain ⟨X, _, hXeq, _⟩ := hState s k hs
    obtain ⟨Post, hPostEq⟩ := hFiltered s k hs (Finset.mem_insert_self _ _)
    have h := hAffineNoise (process_not_mem_through_measurement k) (X - Post)
    have heq : (X - Post) ∘ data s = x k - filtered k := by
      funext ω
      change X (data s ω) - Post (data s ω) = x k ω - filtered k ω
      rw [hXeq, hPostEq]
    rw [heq] at h
    exact crossCovarianceMatrix_eq_zero_of_indepFun h (fun i ↦ (hX k i).sub (hF k i)) (hW k)
  have hCovP (k) : crossCovarianceMatrix μ (x k - prior k) (x k - prior k) = P k :=
    covarianceMatrix_prior_eq_kalmanPriorCovariance μ A Q P₀ C R x prior w v
      (fun i ↦ (hX 0 i).sub (hPrior 0 i)) hP₀ hW hV hwCov hvCov hxStep hpStep hev hew k
  have hCovF (k) : crossCovarianceMatrix μ (x k - filtered k) (x k - filtered k) = Pf k := by
    have h := covarianceMatrix_measurementCorrection_error μ C (K k) (x k) (prior k) (v k)
      (fun i ↦ (hX k i).sub (hPrior k i)) (hV k) (hev k)
    simpa only [hCovP k, hvCov k] using h
  let g := observationHistorySpace y (N + 1)
  let _ := mΩ
  have hg : g ≤ mΩ := (hZm (N + 1)).comap_le
  suffices hResidual : ∀ k < N,
      let r := rtsResidual (G k) (x k - filtered k) (x (k + 1) - prior (k + 1))
      (∀ i, MemLp (fun ω ↦ r ω i) 2 μ) ∧ (∀ i, μ[fun ω ↦ r ω i | g] =ᵐ[μ] 0) ∧
      crossCovarianceMatrix μ r (x (k + 1)) = 0 ∧
      crossCovarianceMatrix μ r r = Pf k - G k * P (k + 1) * (G k)ᵀ by
    intro k hk
    have hmF (j) (hj : j ≤ N) : Measurable[g] (filtered j) :=
      (hFilterMeas j).2.mono (observationHistorySpace_mono y (Nat.succ_le_succ hj)) le_rfl
    have hmP (j) (hj : j < N) : Measurable[g] (prior (j + 1)) :=
      (hFilterMeas (j + 1)).1.mono (observationHistorySpace_mono y (Nat.succ_le_succ hj.le)) le_rfl
    have h := rtsSmoother_eq_condExp_and_covariance μ hg G Pf P x filtered prior N hX hF hPrior
      hmF hmP (fun i ↦ (hFilterCond N i).2) (hCovF N) hResidual k hk
    exact ⟨h.2.2.1, h.2.2.2⟩
  intro k hk r
  let E := x k - filtered k
  let F := x (k + 1) - prior (k + 1)
  have hE (i) : MemLp (fun ω ↦ E ω i) 2 μ := (hX k i).sub (hF k i)
  have hFLp (i) : MemLp (fun ω ↦ F ω i) 2 μ := (hX (k + 1) i).sub (hPrior (k + 1) i)
  let GF := fun ω ↦ G k *ᵥ F ω
  have hGF := memLp_mulVec_coordinate hFLp (G k)
  have hrLp (i) : MemLp (fun ω ↦ r ω i) 2 μ := (hE i).sub (hGF i)
  have hEF : crossCovarianceMatrix μ E F = Pf k * Aᵀ := by
    have hf : F = (fun ω ↦ A *ᵥ E ω) + w k := by
      change x (k + 1) - prior (k + 1) = _
      rw [hxStep k, hpStep k]
      exact measurementInnovation_linearMeasurement A (x k) (filtered k) (w k)
    rw [hf, crossCovarianceMatrix_add_right μ hE (memLp_mulVec_coordinate hE A) (hW k),
      crossCovarianceMatrix_mulVec_right μ hE hE, hCovF k, hew k, add_zero]
  have hpf : (Pf k).PosSemidef := by
    rw [← hCovF k]
    exact covarianceMatrix_posSemidef μ hE
  have hq : Q.PosSemidef := by
    rw [← hwCov k]
    exact covarianceMatrix_posSemidef μ (hW k)
  obtain ⟨hrF, hrCov⟩ := rtsResidual_covariance_of_normal μ A (Pf k) (P (k + 1)) (G k)
    (hnormal k hk hpf hq)
    hE hFLp (hCovF k) (hCovP (k + 1)) hEF
  have hPast (ι : Type) {Z : Ω → ι → ℝ} [Finite ι]
      (hZLp : ∀ j, MemLp (fun ω ↦ Z ω j) 2 μ)
      (hZm' : Measurable[observationHistorySpace y (k + 1)] Z) :
      (∀ i, ∫ ω, E ω i ∂μ = 0) ∧ (∀ i, ∫ ω, F ω i ∂μ = 0) ∧
        crossCovarianceMatrix μ r Z = 0 := by
    have hle := (hZm (k + 1)).comap_le
    obtain ⟨hE₀, hEZ⟩ := conditionalMean_error_orthogonality μ hle (hX k) (hF k) hZLp
      (hFilterMeas k).2 hZm' (fun i ↦ (hFilterCond k i).2)
    obtain ⟨hF₀, hFZ⟩ := conditionalMean_error_orthogonality μ hle (hX (k + 1))
      (hPrior (k + 1)) hZLp (hFilterMeas (k + 1)).1 hZm' (fun i ↦ (hFilterCond (k + 1) i).1)
    refine ⟨hE₀, hF₀, ?_⟩
    change crossCovarianceMatrix μ (E - GF) Z = 0
    rw [crossCovarianceMatrix_sub_left μ hE hGF hZLp,
      crossCovarianceMatrix_mulVec_left μ hFLp hZLp,
      show crossCovarianceMatrix μ E Z = 0 from hEZ,
      show crossCovarianceMatrix μ F Z = 0 from hFZ, Matrix.mul_zero, sub_zero]
  obtain ⟨hE₀, hF₀, hrZ⟩ := hPast (Fin (k + 1) × Fin m) (hZ (k + 1))
    (comap_measurable (observationHistory y (k + 1)))
  have hrXNext : crossCovarianceMatrix μ r (x (k + 1)) = 0 := by
    have hsum : x (k + 1) = F + prior (k + 1) := by
      change _ = x (k + 1) - prior (k + 1) + prior (k + 1)
      abel
    conv_lhs => rw [hsum]
    rw [crossCovarianceMatrix_add_right μ hrLp hFLp (hPrior (k + 1)),
      show crossCovarianceMatrix μ r F = 0 from hrF,
      (hPast (Fin n) (hPrior (k + 1)) (hFilterMeas (k + 1)).1).2.2, add_zero]
  have hResidualAffine (s) (hs : pastInputs (k + 1) ⊆ s) :
      ∃ L : InputBlock n m s →ᴬ[ℝ] (Fin n → ℝ), ∀ ω, L (data s ω) = r ω := by
    have hkS := (pastInputs_mono (Nat.le_succ k)).trans hs
    obtain ⟨X, _, hXeq, _⟩ := hState s k hkS
    obtain ⟨Post, hPostEq⟩ := hFiltered s k hkS
      (hs (mem_pastInputs_measurement (Nat.lt_succ_self k)))
    obtain ⟨XNext, PriorNext, hXNextEq, hPriorNextEq⟩ := hState s (k + 1) hs
    refine ⟨X - Post - (matrixAffine (G k)).comp (XNext - PriorNext), fun ω ↦ ?_⟩
    change X (data s ω) - Post (data s ω) - G k *ᵥ (XNext (data s ω) - PriorNext (data s ω)) =
      x k ω - filtered k ω - G k *ᵥ (x (k + 1) ω - prior (k + 1) ω)
    rw [hXeq, hPostEq, hXNextEq, hPriorNextEq]
  obtain ⟨Res, hRes⟩ := hResidualAffine (pastInputs (k + 1)) (fun _ h ↦ h)
  have hrW (j) (hj : k + 1 ≤ j) : crossCovarianceMatrix μ r (w j) = 0 := by
    have h := hAffineNoise (future_process_not_mem hj) Res
    rw [show Res ∘ data (pastInputs (k + 1)) = r from funext hRes] at h
    exact crossCovarianceMatrix_eq_zero_of_indepFun h hrLp (hW j)
  have hrV (j) (hj : k + 1 ≤ j) : crossCovarianceMatrix μ r (v j) = 0 := by
    have h := hAffineNoise (future_measurement_not_mem hj) Res
    rw [show Res ∘ data (pastInputs (k + 1)) = r from funext hRes] at h
    exact crossCovarianceMatrix_eq_zero_of_indepFun h hrLp (hV j)
  have hrX (j) (hj : k + 1 ≤ j) : crossCovarianceMatrix μ r (x j) = 0 := by
    induction j, hj using Nat.le_induction with
    | base => exact hrXNext
    | succ j hj ih =>
      rw [hxStep j]
      change crossCovarianceMatrix μ r ((fun ω ↦ A *ᵥ x j ω) + w j) = 0
      rw [crossCovarianceMatrix_add_right μ hrLp (memLp_mulVec_coordinate (hX j) A) (hW j),
        crossCovarianceMatrix_mulVec_right μ hrLp (hX j), ih, Matrix.zero_mul, hrW j hj, add_zero]
  have hrAll : crossCovarianceMatrix μ r (observationHistory y (N + 1)) = 0 := by
    apply Matrix.ext
    intro i j
    by_cases hj : (j.1 : ℕ) < k + 1
    · exact congrFun (congrFun hrZ i) (⟨j.1, hj⟩, j.2)
    · have hcy : crossCovarianceMatrix μ r (y j.1) = 0 := by
        change crossCovarianceMatrix μ r ((fun ω ↦ C *ᵥ x j.1 ω) + v j.1) = 0
        rw [crossCovarianceMatrix_add_right μ hrLp (memLp_mulVec_coordinate (hX j.1) C) (hV j.1),
          crossCovarianceMatrix_mulVec_right μ hrLp (hX j.1), hrX j.1 (Nat.le_of_not_gt hj),
          Matrix.zero_mul, hrV j.1 (Nat.le_of_not_gt hj), add_zero]
      exact congrFun (congrFun hcy i) j.2
  let total := pastInputs (N + 1)
  obtain ⟨ResAll, hResAll⟩ := hResidualAffine total (pastInputs_mono (Nat.succ_le_succ hk.le))
  obtain ⟨Hist, hHist⟩ := hHistory total (N + 1) (fun _ h ↦ h)
  have hrJoint : HasGaussianLaw (fun ω ↦ (r ω, observationHistory y (N + 1) ω)) μ := by
    refine (hasGaussianLaw_affine (hDataLaw total) (ResAll.prod Hist)).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact Prod.ext (hResAll ω) (hHist ω)
  have hrMeas : Measurable r := by
    rw [← funext hResAll]
    exact ResAll.continuous.measurable.comp (hDataMeas total)
  have hrMean (i) : (∫ ω, r ω i ∂μ) = 0 := by
    have hm (j) : Integrable (fun ω ↦ F ω j) μ := (hFLp j).integrable (by norm_num)
    have hmul : (∫ ω, GF ω i ∂μ) = 0 := by
      change (∫ ω, ∑ j, G k i j * F ω j ∂μ) = 0
      rw [integral_finsetSum _ (fun j _ ↦ (hm j).const_mul _)]
      simp only [integral_const_mul, hF₀, mul_zero, Finset.sum_const_zero]
    change (∫ ω, E ω i - GF ω i ∂μ) = 0
    rw [integral_sub ((hE i).integrable (by norm_num)) ((hGF i).integrable (by norm_num)),
      hE₀, hmul, sub_zero]
  have hrCond (i) : μ[fun ω ↦ r ω i | g] =ᵐ[μ] 0 := by
    apply gaussianConditionalMean_of_uncorrelated_error μ (x := r) (estimate := 0)
    · simpa only [sub_zero] using hrMeas
    · exact hZm (N + 1)
    · simpa only [sub_zero] using hrJoint
    · exact measurable_const
    · intro j
      exact integrable_zero _ _ _
    · simpa only [sub_zero] using hrMean
    · simpa only [sub_zero] using hrAll
  exact ⟨hrLp, hrCond, hrXNext, hrCov⟩

/-- The RTS fixed-interval smoother yields the conditional mean of every state
given all observations through time `N`, and the backward covariance recursion
gives its actual error covariance. The joint laws and orthogonality are derived
from the independent Gaussian primitive inputs. The prediction covariances to
which the backward gain is applied must be positive definite. -/
theorem rtsSmoother_eq_condExp_of_independentGaussianInputs
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A Q P₀ : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (x prior w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin m → ℝ)
    (hindep : iIndepFun (kalmanInputFamily (x 0) w v) μ)
    (hx₀ : Measurable (x 0)) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (hx₀Gaussian : HasGaussianLaw (x 0) μ)
    (hwGaussian : ∀ k, HasGaussianLaw (w k) μ)
    (hvGaussian : ∀ k, HasGaussianLaw (v k) μ)
    (hw₀ : ∀ k i, ∫ ω, w k ω i ∂μ = 0) (hv₀ : ∀ k j, ∫ ω, v k ω j ∂μ = 0)
    (hinit : prior 0 = fun _ i ↦ ∫ ω, x 0 ω i ∂μ)
    (hP₀ : crossCovarianceMatrix μ (x 0 - prior 0) (x 0 - prior 0) = P₀)
    (hwCov : ∀ k, crossCovarianceMatrix μ (w k) (w k) = Q)
    (hvCov : ∀ k, crossCovarianceMatrix μ (v k) (v k) = R) (N : ℕ) :
    let y := fun k ↦ linearMeasurement C (x k) (v k)
    let P := kalmanPriorCovariance A Q P₀ C R
    let K := fun k ↦ kalmanMeasurementGain C (P k) R
    let filtered := fun k ↦ measurementCorrection C (K k) (prior k) (y k)
    let Pf := fun k ↦ josephCovariance C (P k) R (K k)
    let G := fun k ↦ rtsGain A (Pf k) (P (k + 1))
    (∀ k, x (k + 1) = linearMeasurement A (x k) (w k)) →
    (∀ k, prior (k + 1) = fun ω ↦ A *ᵥ filtered k ω) →
    (∀ k < N, (P (k + 1)).PosDef) →
    ∀ k (hk : k ≤ N),
      let out := rtsEstimate G filtered prior N k hk
      (∀ i, μ[fun ω ↦ x k ω i | observationHistorySpace y (N + 1)] =ᵐ[μ]
        fun ω ↦ out ω i) ∧
      crossCovarianceMatrix μ (x k - out) (x k - out) = rtsCovariance G Pf P N k hk := by
  intro y P K filtered Pf G hxStep hpStep hPD
  exact rtsSmoother_eq_condExp_of_normal μ A Q P₀ C R hR x prior w v hindep hx₀ hw hv
    hx₀Gaussian hwGaussian hvGaussian hw₀ hv₀ hinit hP₀ hwCov hvCov N G hxStep hpStep
    (fun k hk _ _ ↦ rtsGain_mul_prediction A (Pf k) (P (k + 1)) (hPD k hk))

/-- The RTS fixed-interval smoother yields the conditional mean of every state
given all observations through time `N`, and the backward covariance recursion
gives its actual error covariance. The joint laws and orthogonality are derived
from the independent Gaussian primitive inputs. The gain only needs to act on
the support of the prediction. Measurement noise remains positive definite. -/
theorem rtsSupportedSmoother_eq_condExp_of_independentGaussianInputs
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A Q P₀ : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (x prior w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin m → ℝ)
    (hindep : iIndepFun (kalmanInputFamily (x 0) w v) μ)
    (hx₀ : Measurable (x 0)) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (hx₀Gaussian : HasGaussianLaw (x 0) μ)
    (hwGaussian : ∀ k, HasGaussianLaw (w k) μ)
    (hvGaussian : ∀ k, HasGaussianLaw (v k) μ)
    (hw₀ : ∀ k i, ∫ ω, w k ω i ∂μ = 0) (hv₀ : ∀ k j, ∫ ω, v k ω j ∂μ = 0)
    (hinit : prior 0 = fun _ i ↦ ∫ ω, x 0 ω i ∂μ)
    (hP₀ : crossCovarianceMatrix μ (x 0 - prior 0) (x 0 - prior 0) = P₀)
    (hwCov : ∀ k, crossCovarianceMatrix μ (w k) (w k) = Q)
    (hvCov : ∀ k, crossCovarianceMatrix μ (v k) (v k) = R) (N : ℕ) :
    let y := fun k ↦ linearMeasurement C (x k) (v k)
    let P := kalmanPriorCovariance A Q P₀ C R
    let K := fun k ↦ kalmanMeasurementGain C (P k) R
    let filtered := fun k ↦ measurementCorrection C (K k) (prior k) (y k)
    let Pf := fun k ↦ josephCovariance C (P k) R (K k)
    let G := fun k ↦ rtsSupportedGain A (Pf k) (P (k + 1))
    (∀ k, x (k + 1) = linearMeasurement A (x k) (w k)) →
    (∀ k, prior (k + 1) = fun ω ↦ A *ᵥ filtered k ω) →
    ∀ k (hk : k ≤ N),
      let out := rtsEstimate G filtered prior N k hk
      (∀ i, μ[fun ω ↦ x k ω i | observationHistorySpace y (N + 1)] =ᵐ[μ]
        fun ω ↦ out ω i) ∧
      crossCovarianceMatrix μ (x k - out) (x k - out) = rtsCovariance G Pf P N k hk := by
  intro y P K filtered Pf G hxStep hpStep
  exact rtsSmoother_eq_condExp_of_normal μ A Q P₀ C R hR x prior w v hindep hx₀ hw hv
    hx₀Gaussian hwGaussian hvGaussian hw₀ hv₀ hinit hP₀ hwCov hvCov N G hxStep hpStep
    (fun k _ hp hq ↦ rtsSupportedGain_mul_prediction A (Pf k) Q hp hq)

end DynamicalSystems.Estimation

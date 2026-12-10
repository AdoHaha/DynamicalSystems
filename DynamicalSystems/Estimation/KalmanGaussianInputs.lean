/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Estimation.KalmanFiltering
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

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}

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
    let Y := (matrixAffine C).comp X + V
    let Posterior := Prior + (matrixAffine (K k)).comp (Y - (matrixAffine C).comp Prior)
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
        ∀ ω, H (data s ω) = observationHistory y k ω := by
    have hcoord (j : Fin k × Fin m) : ∃ f : InputBlock n m s →ᴬ[ℝ] ℝ,
        ∀ ω, f (data s ω) = y j.1 ω j.2 := by
      obtain ⟨X, _, hX, _⟩ := hstate s j.1 (hs j.1).1
      let V := inputProjection (n := n) (m := m) (hs j.1).2
      let eval : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j.2
      refine ⟨eval.toContinuousAffineMap.comp ((matrixAffine C).comp X + V), fun ω ↦ ?_⟩
      change (C *ᵥ X (data s ω) + v j.1 ω) j.2 = (C *ᵥ x j.1 ω + v j.1 ω) j.2
      rw [hX]
    choose F hF using hcoord
    exact ⟨affinePi F, fun ω ↦ funext fun j ↦ hF j ω⟩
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
    let Y := (matrixAffine C).comp X + V
    let Posterior := Prior + (matrixAffine (K k)).comp (Y - (matrixAffine C).comp Prior)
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

end DynamicalSystems.Estimation

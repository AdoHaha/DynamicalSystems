/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.ParameterAdaptation.RLSIteration
public import DynamicalSystems.ParameterAdaptation.LyapunovAlgebra
public import DynamicalSystems.ParameterAdaptation.PolynomialPlantExcitation
import DynamicalSystems.ParameterAdaptation.Stability

/-!
# Deterministic convergence of recursive least squares

The Lyapunov decrease gives posterior prediction-error decay for arbitrary regressors.
A positive information increment on each disjoint block gives parameter convergence
without any upper bound on the regressors. The information lower bound is evaluated
on the current parameter error, held fixed over the entire history.
-/

@[expose] public noncomputable section

open Filter Matrix Polynomial
open scoped Topology

namespace ParameterAdaptation

variable {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ} {φ : ℕ → Fin n → ℝ} {y : ℕ → ℝ}
  {θ : Fin n → ℝ} (initial : Fin n → ℝ)

/-- Noiseless RLS Lyapunov sequence, based on the computed information matrix. -/
def rlsEnergy (F : Matrix (Fin n) (Fin n) ℝ) (φ : ℕ → Fin n → ℝ)
    (y : ℕ → ℝ) (θ initial : Fin n → ℝ) (k : ℕ) : ℝ :=
  paaV (rlsGain F φ k)⁻¹ (paramError θ (rlsEstimate F φ y initial k))

variable (hF : F.PosDef) (hy : ∀ k, y k = predictedOutput θ (φ k))

include hF

private theorem information_nonneg (φ : ℕ → Fin n → ℝ) (k : ℕ) (v : Fin n → ℝ) :
    0 ≤ paaV (rlsGain F φ k)⁻¹ v := by
  simpa [paaV] using (rlsGain_posDef hF φ k).inv.posSemidef.dotProduct_mulVec_nonneg v

include hy in
/-- Each observation dissipates at least the squared posterior prediction error. -/
theorem rlsEnergy_decrease (k : ℕ) :
    rlsEnergy F φ y θ initial (k + 1) ≤ rlsEnergy F φ y θ initial k -
      aposterioriError (y k) (rlsEstimate F φ y initial (k + 1)) (φ k) ^ 2 := by
  let G := rlsGain F φ k
  let e := paramError θ (rlsEstimate F φ y initial k)
  have hg : G.PosDef := rlsGain_posDef hF φ k
  have hsym : Gᵀ = G := (conjTranspose_eq_transpose_of_trivial G).symm.trans hg.isHermitian
  have hd := rlsGain_denominator_pos hF φ k
  have he := paaV_rls_step G G⁻¹
    (mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hg.isUnit)) hsym e (φ k) hd.ne'
  have hu := rlsEstimate_error_succ (F₀ := F) φ y θ initial hy k
  have herr : aprioriError (y k) (rlsEstimate F φ y initial k) (φ k) = e ⬝ᵥ φ k := by
    rw [aprioriError, hy]
    simp only [predictedOutput, e, paramError, sub_dotProduct]
  dsimp only at hu he
  rw [rlsEstimate_normalization hF, herr]
  unfold rlsEnergy
  rw [rlsGain_inverse_succ hF, hu, le_sub_comm, ← neg_sub, he]
  have h := rlsDenominator_ge_one hg (φ k)
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ((e ⬝ᵥ φ k) *
    (1 + φ k ⬝ᵥ (G *ᵥ φ k))⁻¹))]

include hy in
/-- Posterior prediction errors vanish without excitation or boundedness assumptions. -/
theorem rls_posterior_tendsto_zero :
    Tendsto (fun k ↦ aposterioriError (y k) (rlsEstimate F φ y initial (k + 1)) (φ k))
      atTop (𝓝 0) :=
  paa_adaptation_error_tendsto_zero
    (V := rlsEnergy F φ y θ initial) (fun k ↦ information_nonneg hF φ k _)
    (fun _ ↦ sq_nonneg _) (rlsEnergy_decrease initial hF hy) (fun _ ↦ le_rfl)

private theorem information_formula (φ : ℕ → Fin n → ℝ) (k : ℕ) (v : Fin n → ℝ) :
    paaV (rlsGain F φ k)⁻¹ v =
      paaV F⁻¹ v + ∑ j ∈ Finset.range k, (φ j ⬝ᵥ v) ^ 2 := by
  induction k with
  | zero => simp [rlsGain]
  | succ k ih =>
    rw [rlsGain_inverse_succ hF, paaV_add_vecMulVec, ih, Finset.sum_range_succ,
      dotProduct_comm v, add_assoc]

omit hF in
/-- Disjoint windows suffice. All the accumulated information is evaluated at a single
test vector, so the estimate need not vary slowly within a block. -/
theorem information_blocks {N : ℕ} {α : ℝ}
    (hpe : ∀ m : ℕ, ∀ v : Fin n → ℝ,
      α * ∑ i, v i ^ 2 ≤ ∑ j : Fin N, (φ (m * N + j.val) ⬝ᵥ v) ^ 2)
    (m k : ℕ) (hm : m * N ≤ k) (v : Fin n → ℝ) :
    m * (α * ∑ i, v i ^ 2) ≤ ∑ j ∈ Finset.range k, (φ j ⬝ᵥ v) ^ 2 := by
  refine le_trans (b := ∑ j ∈ Finset.range (m * N), (φ j ⬝ᵥ v) ^ 2) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ ↦ sq_nonneg _))
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    have h := hpe m v
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (φ (m * N + j) ⬝ᵥ v) ^ 2)] at h
    rw [Nat.succ_mul, Finset.sum_range_add, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih h

include hy in
/-- Evaluate all past observations on the current estimation error. -/
theorem rls_information_bound (k : ℕ) :
    ∑ j ∈ Finset.range k, (φ j ⬝ᵥ paramError θ (rlsEstimate F φ y initial k)) ^ 2 ≤
      paaV F⁻¹ (paramError θ initial) := by
  have hmono : Antitone (rlsEnergy F φ y θ initial) :=
    antitone_nat_of_succ_le fun j ↦ (rlsEnergy_decrease initial hF hy j).trans
      (sub_le_self _ (sq_nonneg _))
  let v := paramError θ (rlsEstimate F φ y initial k)
  have h := hmono (Nat.zero_le k)
  unfold rlsEnergy at h
  rw [information_formula hF φ k, rlsGain, rlsEstimate] at h
  have hp : 0 ≤ paaV F⁻¹ v := information_nonneg hF φ 0 v
  exact (le_add_of_nonneg_left hp).trans h

include hy in
/-- Quantitative error bound after any number of complete exciting windows. -/
theorem rls_block_bound {N : ℕ} {α : ℝ}
    (hpe : ∀ m : ℕ, ∀ v : Fin n → ℝ,
      α * ∑ i, v i ^ 2 ≤ ∑ j : Fin N, (φ (m * N + j.val) ⬝ᵥ v) ^ 2)
    (m k : ℕ) (hm : m * N ≤ k) :
    m * (α * ∑ i, (θ i - rlsEstimate F φ y initial k i) ^ 2) ≤
      paaV F⁻¹ (paramError θ initial) := by
  exact (information_blocks hpe m k hm _).trans (rls_information_bound initial hF hy k)

include hy in
/-- Recovery needs only unbounded cumulative information in every direction
with a common prefix for each threshold. Gaps between informative samples
may grow arbitrarily long. -/
theorem rlsEstimate_of_unbounded_information
    (hg : ∀ B : ℝ, 0 < B → ∃ K : ℕ, ∀ v : Fin n → ℝ,
      B * ∑ i, v i ^ 2 ≤ ∑ j ∈ Finset.range K, (φ j ⬝ᵥ v) ^ 2) :
    Tendsto (rlsEstimate F φ y initial) atTop (𝓝 θ) := by
  rw [tendsto_pi_nhds]
  intro i
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨B, hB⟩ := exists_gt (max 0 (paaV F⁻¹ (paramError θ initial) / ε ^ 2))
  obtain ⟨hpos, hbound⟩ := max_lt_iff.mp hB
  rw [div_lt_iff₀ (by positivity)] at hbound
  obtain ⟨K, hK⟩ := hg B hpos
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dist_comm, Real.dist_eq]
  by_contra! h
  have hs : ε ^ 2 ≤ ∑ j, (θ j - rlsEstimate F φ y initial k j) ^ 2 := by
    have hsq := pow_le_pow_left₀ hε.le h 2
    rw [sq_abs] at hsq
    exact hsq.trans (Finset.single_le_sum (f := fun j ↦ (θ j - rlsEstimate F φ y initial k j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  apply hbound.not_ge
  refine (mul_le_mul_of_nonneg_left hs hpos.le).trans ?_
  refine (hK (paramError θ (rlsEstimate F φ y initial k))).trans ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun _ _ _ ↦ sq_nonneg _)).trans (rls_information_bound initial hF hy k)

include hy in
/-- Excitation of disjoint blocks implies convergence of the generated estimates. -/
theorem rlsEstimate_converges {N : ℕ} {α : ℝ} (hα : 0 < α)
    (hpe : ∀ m : ℕ, ∀ v : Fin n → ℝ,
      α * ∑ i, v i ^ 2 ≤ ∑ j : Fin N, (φ (m * N + j.val) ⬝ᵥ v) ^ 2) :
    Tendsto (rlsEstimate F φ y initial) atTop (𝓝 θ) := by
  apply rlsEstimate_of_unbounded_information initial hF hy
  intro B _
  obtain ⟨m, hm⟩ := exists_nat_gt (B / α)
  rw [div_lt_iff₀ hα] at hm
  refine ⟨m * N, fun v ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right hm.le (by positivity)).trans
    (by rw [mul_assoc]; exact information_blocks hpe m _ le_rfl v)

omit hF in
/-- A priori prediction errors also vanish when each regressor coordinate is bounded. -/
theorem apriori_of_convergence (estimate : ℕ → Fin n → ℝ)
    (ht : Tendsto estimate atTop (𝓝 θ)) (hy : ∀ k, y k = predictedOutput θ (φ k))
    {M : ℝ} (hb : ∀ k i, |φ k i| ≤ M) :
    Tendsto (fun k ↦ aprioriError (y k) (estimate k) (φ k)) atTop (𝓝 0) := by
  have hh (i : Fin n) :
      Tendsto (fun k ↦ (θ i - estimate k i) * φ k i) atTop (𝓝 0) := by
    have hz : Tendsto (fun k ↦ θ i - estimate k i) atTop (𝓝 0) := by
      simpa using (tendsto_pi_nhds.mp ht i).const_sub (θ i)
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (fun k ↦ abs_nonneg _) (fun k ↦ ?_)
      (show Tendsto (fun k ↦ |θ i - estimate k i| * M) atTop (𝓝 0) by
        simpa using hz.abs.mul_const M)
    rw [Function.comp_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb k i) (abs_nonneg _)
  have he (k : ℕ) : aprioriError (y k) (estimate k) (φ k) =
      ∑ i, (θ i - estimate k i) * φ k i := by
    rw [aprioriError, hy]
    simp only [predictedOutput, dotProduct, sub_mul, Finset.sum_sub_distrib]
  simpa only [he, Finset.sum_const_zero] using
    (tendsto_finsetSum (a := fun _ ↦ (0 : ℝ)) Finset.univ (fun i _ ↦ hh i))

end ParameterAdaptation

namespace ParameterAdaptation

variable {na nb N : ℕ} {A B : ℝ[X]} {u y : ℤ → ℝ} {α : ℝ}

/-- Coefficients in lag order, excluding the fixed constant terms A(0)=1 and B(0)=0. -/
def plantParameters (A B : ℝ[X]) (na nb : ℕ) : Fin (na + nb) → ℝ :=
  Fin.addCases (fun i ↦ A.coeff (i.val + 1)) (fun i ↦ B.coeff (i.val + 1))

/-- The measured next sample follows the linear regression law by the delay equation. -/
theorem plant_next_sample (ha : A.degree = na) (hb : B.degree ≤ nb)
    (ha₀ : A.coeff 0 = 1) (hb₀ : B.coeff 0 = 0)
    (hp : ∀ t : ℤ, 0 ≤ t → polynomialDelay A y t = polynomialDelay B u t) (k : ℕ) :
    y (k + 1 : ℤ) = predictedOutput (plantParameters A B na nb)
      (polynomialPlantRegressor na nb y u k) := by
  have h := hp (k + 1) (by omega)
  rw [polynomialDelay_eq_sum (Nat.lt_succ_of_le (natDegree_le_of_degree_le ha.le)),
    polynomialDelay_eq_sum (Nat.lt_succ_of_le (natDegree_le_of_degree_le hb)),
    Fin.sum_univ_succ, Fin.sum_univ_succ (n := nb)] at h
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, ha₀, hb₀, zero_mul, one_mul, zero_add,
    Fin.val_succ, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub] at h
  simp only [predictedOutput, dotProduct, Fin.sum_univ_add, plantParameters,
    polynomialPlantRegressor, Fin.addCases_left, Fin.addCases_right, mul_neg,
    Finset.sum_neg_distrib]
  linarith

/-- Input excitation alone supplies the information growth for noiseless polynomial
identification. Estimation uses the measured next outputs and an arbitrary initial estimate.
No upper bound on the regressors is needed for these three limits. -/
theorem polynomial_rls_convergence (ha : A.degree = na) (hb : B.degree ≤ nb)
    (ha₀ : A.coeff 0 = 1) (hb₀ : B.coeff 0 = 0) (hcoprime : IsCoprime A B)
    (hp : ∀ t : ℤ, 0 ≤ t → polynomialDelay A y t = polynomialDelay B u t)
    (hα : 0 < α) (hexc : DelayedInputExcitation u (na + nb) N α)
    {F : Matrix (Fin (na + nb)) (Fin (na + nb)) ℝ} (hF : F.PosDef)
    (initial : Fin (na + nb) → ℝ) :
    let ψ := fun k : ℕ ↦ polynomialPlantRegressor na nb y u k
    let obs := fun k : ℕ ↦ y (k + 1 : ℤ)
    let estimate := rlsEstimate F ψ obs initial
    Tendsto estimate atTop (𝓝 (plantParameters A B na nb)) ∧
      Tendsto (fun k ↦ estimate (k + 1) - estimate k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ aposterioriError (obs k) (estimate (k + 1)) (ψ k)) atTop (𝓝 0) := by
  intro ψ obs estimate
  obtain ⟨β, hβ, hpe⟩ := polynomialPlantRegressorExcitation ha hb hcoprime hp hα hexc
  have hy : ∀ k, obs k = predictedOutput (plantParameters A B na nb) (ψ k) :=
    plant_next_sample ha hb ha₀ hb₀ hp
  have ht := rlsEstimate_converges initial hF hy (N := N + na) hβ
    (fun m ↦ hpe (m * (N + na)))
  exact ⟨ht, by simpa using ((tendsto_add_atTop_iff_nat 1).mpr ht).sub ht,
    rls_posterior_tendsto_zero initial hF hy⟩

end ParameterAdaptation

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.ParameterAdaptation.RLSIteration
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Order

/-!
# Almost sure recovery by recursive least squares

The recursion is exactly the one used for noiseless observations. An information
identity separates the deterministic prior error from the accumulated noise.
The strong law applies here to independent identically distributed sample pairs.
This is a special case of the stochastic identification problem discussed by
Landau et al., Adaptive Control, second edition, §5.3.1. In particular it does
not cover dependent regressors constructed from past outputs.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology

namespace ParameterAdaptation

variable {n : ℕ}

local notation "Vec" => Fin n → ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

variable {F : Matrix (Fin n) (Fin n) ℝ} (hF : F.PosDef)
  (φ : ℕ → Fin n → ℝ) (e : ℕ → ℝ) (θ initial : Fin n → ℝ)

/-- The observation consists of a linear response and additive perturbation. -/
def noisyOutput (k : ℕ) := predictedOutput θ (φ k) + e k

include hF in
/-- Pathwise information error identity for the actual measured-output recursion. -/
theorem rls_information_error (k : ℕ) :
    (rlsGain F φ k)⁻¹ *ᵥ (rlsEstimate F φ (noisyOutput φ e θ) initial k - θ) =
    F⁻¹ *ᵥ (initial - θ) + ∑ j ∈ Finset.range k, e j • φ j := by
  let y := noisyOutput φ e θ
  let a := rlsEstimate F φ y initial
  induction k with
  | zero => simp [rlsGain, rlsEstimate]
  | succ k ih =>
    let G := rlsGain F φ k
    have hu : a (k + 1) = a k + G *ᵥ (aposterioriError (y k) (a (k + 1)) (φ k) • φ k) := by
      rw [show aposterioriError (y k) (a (k + 1)) (φ k) = _ from
        rlsEstimate_normalization hF φ y initial k]
      rfl
    have hg : G.PosDef := rlsGain_posDef hF φ k
    have hinv := Matrix.nonsing_inv_mul G ((isUnit_iff_isUnit_det G).mp hg.isUnit)
    rw [rlsGain_inverse_succ hF, Finset.sum_range_succ, ← add_assoc, ← ih]
    change (G⁻¹ + vecMulVec (φ k) (φ k)) *ᵥ (a (k + 1) - θ) =
      G⁻¹ *ᵥ (a k - θ) + e k • φ k
    rw [add_mulVec, vecMulVec_mulVec]
    conv_lhs =>
      lhs
      rw [hu, add_sub_right_comm, mulVec_add, mulVec_mulVec, hinv, one_mulVec]
    rw [add_assoc, dotProduct_sub, dotProduct_comm (φ k), dotProduct_comm (φ k)]
    congr 1
    ext i
    simp [aposterioriError, y, noisyOutput, predictedOutput, mul_comm]
    ring

include hF in
/-- A pathwise consistency criterion. The inverse scale can vanish arbitrarily
slowly provided the scaled Gram matrix tends to a positive definite limit
and the scaled sum of regressor times noise vanishes. -/
theorem rls_consistent_of_limits {c : ℕ → ℝ} {M : Mat} (hM : M.PosDef)
    (hc : Tendsto c atTop (𝓝 0))
    (hgram : Tendsto (fun k ↦ c k • ∑ j ∈ Finset.range k, vecMulVec (φ j) (φ j))
      atTop (𝓝 M))
    (hnoise : Tendsto (fun k ↦ c k • ∑ j ∈ Finset.range k, e j • φ j) atTop (𝓝 0)) :
    Tendsto (rlsEstimate F φ (noisyOutput φ e θ) initial) atTop (𝓝 θ) := by
  let A := fun k ↦ c k • (rlsGain F φ k)⁻¹
  let b := fun k ↦ c k • (F⁻¹ *ᵥ (initial - θ) + ∑ j ∈ Finset.range k, e j • φ j)
  have ha : Tendsto A atTop (𝓝 M) := by
    simpa only [A, rlsGain_inverse hF, smul_add, zero_smul, zero_add] using
      (hc.smul_const F⁻¹).add hgram
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, smul_add, zero_smul, zero_add] using
      (hc.smul_const (F⁻¹ *ᵥ (initial - θ))).add hnoise
  have hd : M.det ≠ 0 := ((isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero
  have hi : ContinuousAt (Inv.inv : Mat → Mat) M := by
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hd)
  have hm : Continuous (fun p : Mat × (Fin n → ℝ) ↦ p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have ht : Tendsto (fun k ↦ (A k)⁻¹ *ᵥ b k) atTop (𝓝 (M⁻¹ *ᵥ (0 : Vec))) :=
    (hm.tendsto _).comp ((hi.tendsto.comp ha).prodMk_nhds hb)
  rw [mulVec_zero] at ht
  have hdet : Tendsto (fun k ↦ (A k).det) atTop (𝓝 M.det) :=
    (continuous_id.matrix_det.tendsto M).comp ha
  apply (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  have hn := ht.norm
  rw [norm_zero] at hn
  apply hn.congr'
  filter_upwards [hdet.eventually_ne hd] with k hk
  let r := rlsEstimate F φ (noisyOutput φ e θ) initial k - θ
  have he : b k = A k *ᵥ r := by
    unfold A r b
    rw [smul_mulVec, rls_information_error hF φ e θ initial k]
  rw [he, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk), one_mulVec]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {Z : ℕ → Ω → (Fin n → ℝ) × ℝ}

/-- The filtration records the regressor and disturbance through sample k.
For fixed true parameters this pair determines the observed output and conversely
the regressor and measured output determine the disturbance. -/
def rlsFiltration (hZ : ∀ i, Measurable (Z i)) : Filtration ℕ mΩ :=
  Filtration.natural Z (fun i ↦ (hZ i).stronglyMeasurable)

/-- Independence from the entire observed past follows from joint independence
of the samples. -/
theorem rls_indep_past (hZ : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ) (k : ℕ) :
    Indep (rlsFiltration hZ k) (MeasurableSpace.comap (Z (k + 1)) inferInstance) μ := by
  have hd : Disjoint (Set.Iic k) ({k + 1} : Set ℕ) := by simp
  have h := indep_iSup_of_disjoint (fun i ↦ (hZ i).comap_le) hi.iIndep hd
  simp only [Set.mem_Iic, iSup_singleton] at h
  exact h

/-- Almost sure consistency under i.i.d. sampling. The Gram and noise products
are integrable. The population second moment must excite every direction and
the regressor times noise must have zero expectation. Within a sample, the
regressor and disturbance need not be independent. -/
theorem rls_consistent_ae (hF : F.PosDef) (θ initial : Vec)
    (hi : iIndepFun Z μ) (hl : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (hg : ∀ i j, Integrable (fun ω ↦ (Z 0 ω).1 i * (Z 0 ω).1 j) μ)
    (he : Integrable (fun ω ↦ (Z 0 ω).2 • (Z 0 ω).1) μ)
    (hM : (Matrix.of fun i j ↦ ∫ ω, (Z 0 ω).1 i * (Z 0 ω).1 j ∂μ).PosDef)
    (hzero : (∫ ω, (Z 0 ω).2 • (Z 0 ω).1 ∂μ) = 0) :
    ∀ᵐ ω ∂μ,
      let ψ := fun k ↦ (Z k ω).1
      let noise := fun k ↦ (Z k ω).2
      Tendsto (rlsEstimate F ψ (noisyOutput ψ noise θ) initial) atTop (𝓝 θ) := by
  let gram (i j : Fin n) (z : (Fin n → ℝ) × ℝ) := z.1 i * z.1 j
  let err := fun z : (Fin n → ℝ) × ℝ ↦ z.2 • z.1
  have mg (i j) : Measurable (gram i j) :=
    ((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_fst)
  have me : Measurable err := measurable_snd.smul measurable_fst
  have hgram (i j) := strong_law_ae (fun k ↦ gram i j ∘ Z k) (hg i j)
    (fun _ _ h ↦ (hi.indepFun h).comp (mg i j) (mg i j)) (fun k ↦ (hl k).comp (mg i j))
  have herr := strong_law_ae (fun k ↦ err ∘ Z k) he
    (fun _ _ h ↦ (hi.indepFun h).comp me me) (fun k ↦ (hl k).comp me)
  change (∫ ω, (err ∘ Z 0) ω ∂μ) = 0 at hzero
  rw [hzero] at herr
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hgram i)), herr] with ω hw hv
  refine rls_consistent_of_limits hF _ _ θ initial hM
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_ hv
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [Function.comp_apply, Matrix.smul_apply, Matrix.sum_apply]
  exact hw i j

end ParameterAdaptation

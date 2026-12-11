/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.ParameterAdaptation.RLSNoise
public import Mathlib.Data.Nat.Count
import Mathlib.Analysis.Matrix.Order

/-!
# Noisy scalar identification with arbitrarily sparse measurements

Each unit pulse consumes one disturbance from a sequence indexed by measurement number.
A silent step contributes nothing to either information sum, regardless of its output.
The reciprocal pulse count normalizes both sums even when the fraction of informative
steps tends to zero.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology

namespace ParameterAdaptation

/-- Scalar unit regressor at the times selected by the schedule `p`. -/
def pulseRegressor (p : ℕ → Prop) [DecidablePred p] (k : ℕ) (_ : Fin 1) : ℝ := if p k then 1 else 0

private theorem pulse_count_tendsto {p : ℕ → Prop} [DecidablePred p] (hp : ∀ n, ∃ k ≥ n, p k) :
    Tendsto (Nat.count p) atTop atTop := by
  apply (Nat.count_monotone p).tendsto_atTop_atTop
  intro b
  induction b with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨k, hk, hpk⟩ := hp n
    exact ⟨k + 1, (hn.trans (Nat.count_monotone p hk)).trans_lt
      (Nat.count_lt_count_succ_iff.mpr hpk)⟩

private theorem pulse_gram (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    (∑ j ∈ Finset.range k, vecMulVec (pulseRegressor p j) (pulseRegressor p j)) =
      (Nat.count p k : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.count_succ]
    ext i j
    by_cases h : p k <;> simp [vecMulVec_apply, pulseRegressor, h, Subsingleton.elim i j]

private theorem pulse_error_sum {p : ℕ → Prop} [DecidablePred p] {e η : ℕ → ℝ}
    (he : ∀ k, p k → e k = η (Nat.count p k)) (k : ℕ) :
    (∑ j ∈ Finset.range k, e j • pulseRegressor p j) =
      fun _ : Fin 1 ↦ ∑ i ∈ Finset.range (Nat.count p k), η i := by
  induction k with
  | zero => funext i; simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.count_succ]
    funext i
    by_cases h : p k
    · simp [pulseRegressor, h, he k h, Finset.sum_range_succ]
    · simp [pulseRegressor, h]

variable {F : Matrix (Fin 1) (Fin 1) ℝ}

/-- The scalar RLS estimate converges whenever there are infinitely many pulses and
the disturbances at those pulses have vanishing empirical mean. -/
theorem rls_consistent_of_pulse_mean (hF : F.PosDef) (θ initial : Fin 1 → ℝ)
    {p : ℕ → Prop} [DecidablePred p] (hp : ∀ n, ∃ k ≥ n, p k)
    {e η : ℕ → ℝ} (he : ∀ k, p k → e k = η (Nat.count p k))
    (hη : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, η i) atTop (𝓝 0)) :
    Tendsto (rlsEstimate F (pulseRegressor p) (noisyOutput (pulseRegressor p) e θ) initial)
      atTop (𝓝 θ) := by
  have hc := pulse_count_tendsto hp
  refine rls_consistent_of_limits hF _ _ θ initial PosDef.one
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hc)) ?_ ?_
  · apply tendsto_const_nhds.congr'
    filter_upwards [hc.eventually (eventually_gt_atTop 0)] with k hk
    have hn : (Nat.count p k : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, pulse_gram, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · simp_rw [pulse_error_sum he]
    exact tendsto_pi_nhds.mpr fun _ ↦ hη.comp hc

/-- Centered integrable i.i.d. measurement noise gives one probability-one event on
which *every* infinite schedule succeeds. Pulse times can depend on the sample path,
provided they consume the noise sequence in order without dropping observations. -/
theorem rls_consistent_pulses_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : ℕ → Ω → ℝ} (hF : F.PosDef) (θ initial : Fin 1 → ℝ)
    (hi : iIndepFun η μ) (hl : ∀ i, IdentDistrib (η i) (η 0) μ μ)
    (hint : Integrable (η 0) μ) (hzero : (∫ ω, η 0 ω ∂μ) = 0) :
    ∀ᵐ ω ∂μ, ∀ (p : ℕ → Prop) [DecidablePred p], (∀ n, ∃ k ≥ n, p k) →
      ∀ e : ℕ → ℝ, (∀ k, p k → e k = η (Nat.count p k) ω) →
        Tendsto (rlsEstimate F (pulseRegressor p) (noisyOutput (pulseRegressor p) e θ) initial)
          atTop (𝓝 θ) := by
  have h := strong_law_ae η hint (fun _ _ h ↦ hi.indepFun h) hl
  rw [hzero] at h
  filter_upwards [h] with ω hw
  exact fun _ _ hp _ he ↦ rls_consistent_of_pulse_mean hF θ initial hp he hw

end ParameterAdaptation

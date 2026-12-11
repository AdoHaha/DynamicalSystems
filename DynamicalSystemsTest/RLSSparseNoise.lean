/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.ParameterAdaptation.RLSSparseNoise
import DynamicalSystemsTest.RLSNoise
import DynamicalSystemsTest.RLSSparse

/-! # Gaussian observations at square times and a finite-data obstruction -/

open ParameterAdaptation ProbabilityTheory MeasureTheory Filter Matrix
open NoisyIdentification SparseMeasurements
open scoped Topology

noncomputable section
namespace NoisySparseMeasurements

def square (k : ℕ) : Prop := ∃ m : ℕ, m ^ 2 = k

open Classical in
/-- Each square time supplies the next independent unit-variance Gaussian observation. -/
def observation (a : ℝ) (ω : Sample) (k : ℕ) :=
  if square k then a + ω (Nat.count square k) else 0

/-- All fixed window lengths fail to guarantee excitation, but the estimate still converges. -/
theorem recover (a : ℝ) :
    (∀ N : ℕ, ∃ k, ∀ i < N, pulse (k + i) = 0) ∧
      ∀ᵐ ω ∂μ, Tendsto (rlsEstimate 1 pulse (observation a ω) 0) atTop (𝓝 (fun _ ↦ a)) := by
  classical
  refine ⟨silent_window, ?_⟩
  have hp (n : ℕ) : ∃ k ≥ n, square k := ⟨(n + 1) ^ 2, by nlinarith, n + 1, rfl⟩
  have hi : iIndepFun (fun k (ω : Sample) ↦ ω k) μ :=
    iIndepFun_infinitePi (P := law) (fun _ ↦ measurable_id)
  have hl (k : ℕ) : HasLaw (fun ω : Sample ↦ ω k) (gaussianReal 0 1) μ :=
    (measurePreserving_eval_infinitePi law k).hasLaw
  have h := rls_consistent_pulses_ae PosDef.one (fun _ ↦ a) 0 hi
    (fun k ↦ (hl k).identDistrib (hl 0)) ((hl 0).hasGaussianLaw.memLp_two.integrable
      (by norm_num)) (by simpa using (hl 0).integral_eq)
  filter_upwards [h] with ω hw
  let e (k : ℕ) := if square k then ω (Nat.count square k) else 0
  have hy : observation a ω = noisyOutput (pulseRegressor square) e (fun _ ↦ a) := by
    funext k
    by_cases hk : square k <;>
      simp [observation, noisyOutput, predictedOutput, pulseRegressor, e, dotProduct, hk]
  rw [hy]
  exact hw square hp e (fun _ hk ↦ ite_eq_left hk)

/-- A single noiseless pulse measuring two leaves the regularized estimate stuck at one. -/
theorem one_pulse (k : ℕ) :
    rlsEstimate 1 (pulseRegressor (· = 0)) (fun j ↦ if j = 0 then 2 else 0) 0 (k + 1) =
      fun _ ↦ 1 := by
  induction k with
  | zero =>
    funext i
    norm_num [rlsEstimate, rlsStep, rlsGain, paaStep, aprioriError, predictedOutput, dotProduct,
      pulseRegressor]
  | succ k ih =>
    have hz : pulseRegressor (· = 0) (k + 1) = 0 := by funext i; simp [pulseRegressor]
    rw [rlsEstimate, hz, ih]
    simp [rlsStep, paaStep]

end NoisySparseMeasurements

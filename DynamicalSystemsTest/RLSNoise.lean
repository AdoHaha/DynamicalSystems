/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.ParameterAdaptation.RLSNoise
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.InfinitePi

/-! # Gaussian noise and a systematic offset in scalar recursive least squares -/

open ParameterAdaptation ProbabilityTheory MeasureTheory Filter Matrix
open scoped Topology

noncomputable section
namespace NoisyIdentification

abbrev Sample := ℕ → ℝ
abbrev law (_ : ℕ) := gaussianReal 0 1
abbrev μ : Measure Sample := Measure.infinitePi law
abbrev V := Fin 1 → ℝ
def unit : V := fun _ ↦ 1
def pair (r : ℝ) := (unit, r)
def Z (k : ℕ) (ω : Sample) := pair (ω k)

theorem independent : iIndepFun Z μ :=
  iIndepFun_infinitePi (P := law) (fun _ ↦ (show Measurable pair from
    measurable_const.prodMk measurable_id))

example (k : ℕ) :
    let hm : ∀ i, Measurable (Z i) := fun i ↦
      measurable_const.prodMk (measurable_pi_apply i)
    Indep (rlsFiltration hm k) (MeasurableSpace.comap (Z (k + 1)) inferInstance) μ :=
  rls_indep_past _ independent k

/-- With unit regressor the population Gram matrix is the identity. Starting
from zero the estimator recovers any constant mean from unit-variance noise. -/
theorem recover (a : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (rlsEstimate 1 (fun _ ↦ unit) (fun k ↦ a + ω k) 0)
      atTop (𝓝 (fun _ ↦ a)) := by
  have hl (k : ℕ) : HasLaw (fun ω : Sample ↦ ω k) (gaussianReal 0 1) μ :=
    (measurePreserving_eval_infinitePi law k).hasLaw
  have he : (∫ ω : Sample, ω 0 ∂μ) = 0 := by simpa using (hl 0).integral_eq
  have hd (k) : IdentDistrib (Z k) (Z 0) μ μ :=
    ((hl k).identDistrib (hl 0)).comp (show Measurable pair from
      measurable_const.prodMk measurable_id)
  have hg : (Matrix.of fun i j ↦ ∫ ω, (Z 0 ω).1 i * (Z 0 ω).1 j ∂μ) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    simp [Z, pair, unit, Matrix.one_apply, Subsingleton.elim i j]
  have hs : (∫ ω, (Z 0 ω).2 • (Z 0 ω).1 ∂μ) = 0 := by
    change (∫ ω : Sample, ω 0 • unit ∂μ) = 0
    rw [integral_smul_const, he, zero_smul]
  have h := rls_consistent_ae PosDef.one (fun _ ↦ a) 0 independent hd
    (fun _ _ ↦ integrable_const ((1 : ℝ) * 1)) ((hl 0).hasGaussianLaw.memLp_two.integrable
      (by norm_num) |>.smul_const unit) (by rw [hg]; exact PosDef.one) hs
  have hy (ω : Sample) : noisyOutput (fun _ ↦ unit) ω (fun _ ↦ a) = fun k ↦ a + ω k := by
    funext k
    simp [noisyOutput, predictedOutput, unit, dotProduct]
  simpa only [Z, pair, hy] using h

/-- A unit sensor offset shifts the limit from two to three despite excitation. -/
theorem biased :
    ∀ᵐ ω ∂μ, ¬ Tendsto (rlsEstimate 1 (fun _ ↦ unit) (fun k ↦ 2 + (1 + ω k)) 0)
      atTop (𝓝 (fun _ ↦ 2)) := by
  filter_upwards [recover 3] with ω hw
  intro h
  have he : (fun k ↦ 2 + (1 + ω k)) = fun k ↦ 3 + ω k := by funext k; ring
  rw [he] at h
  have := congrFun (tendsto_nhds_unique hw h) 0
  norm_num at this

end NoisyIdentification

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedControls
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Finite mixtures of occupation controls

Finite convex mixtures preserve the prescribed time marginal and their
averages agree almost everywhere with the mixture of the conditional averages.
-/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OptimalControl.RelaxedControl

variable {τ U I : Type*} [MeasurableSpace τ] [MeasurableSpace U] [Fintype I]
  {ν : ProbabilityMeasure τ}

/-- A finite mixture of relaxed controls with the same time marginal. -/
@[expose] noncomputable def finiteMixture (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ρ : I → RelaxedControl τ U ν) : RelaxedControl τ U ν := by
  let μ : Measure (τ × U) := ∑ i, ENNReal.ofReal (w i) • (ρ i).measure
  have hw' : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hs, ENNReal.ofReal_one]
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
      mul_one, hw']⟩
  refine ⟨⟨μ, hμ⟩, ?_⟩
  apply Subtype.ext
  change Measure.map Prod.fst μ = ν.toMeasure
  unfold μ
  rw [Measure.map_finset_sum measurable_fst.aemeasurable]
  simp_rw [Measure.map_smul _ measurable_fst.aemeasurable,
    show ∀ i, Measure.map Prod.fst (ρ i).measure = ν.toMeasure from fun i ↦ (ρ i).fst_measure]
  rw [← Finset.sum_smul, hw', one_smul]

/-- The probability measure underlying a finite mixture is the weighted sum of
the original occupation measures. -/
theorem finiteMixture_measure (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ρ : I → RelaxedControl τ U ν) :
    (finiteMixture w hw hs ρ).measure = ∑ i, ENNReal.ofReal (w i) • (ρ i).measure := rfl

variable [StandardBorelSpace U] [Nonempty U]

private noncomputable def finiteMixtureKernel (w : I → ℝ)
    (ρ : I → RelaxedControl τ U ν) : Kernel τ U where
  toFun t := ∑ i, ENNReal.ofReal (w i) • (ρ i).kernel t
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun i _ ↦ ((ρ i).kernel.measurable_coe hs).const_mul _

private theorem finiteMixtureKernel_isMarkovKernel (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (ρ : I → RelaxedControl τ U ν) :
    IsMarkovKernel (finiteMixtureKernel w ρ) := by
  constructor
  intro t
  constructor
  change (∑ i, ENNReal.ofReal (w i) • (ρ i).kernel t) univ = 1
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hs, ENNReal.ofReal_one]

/-- The conditional law of a finite mixture agrees almost everywhere with the
weighted finite sum of the component laws. -/
theorem kernel_finiteMixture_ae (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ρ : I → RelaxedControl τ U ν) :
    ∀ᵐ t ∂ν.toMeasure, (finiteMixture w hw hs ρ).kernel t =
      ∑ i, ENNReal.ofReal (w i) • (ρ i).kernel t := by
  let κ := finiteMixtureKernel w ρ
  let : IsMarkovKernel κ := finiteMixtureKernel_isMarkovKernel w hw hs ρ
  have hκ : ν.toMeasure ⊗ₘ κ = (finiteMixture w hw hs ρ).measure := by
    ext s hsm
    rw [Measure.compProd_apply hsm, finiteMixture_measure, Measure.finsetSum_apply]
    have hterm (i : I) := (ρ i).disintegrate
    simp only [κ, finiteMixtureKernel, Kernel.coe_mk, Measure.finsetSum_apply,
      Measure.smul_apply, smul_eq_mul]
    rw [lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hsm), ← hterm i,
        Measure.compProd_apply hsm]
    · exact fun i _ ↦ (Kernel.measurable_kernel_prodMk_left hsm).const_mul _
  exact Kernel.ae_eq_of_compProd_eq ((finiteMixture w hw hs ρ).disintegrate.trans hκ.symm)

/-- Average a field over the actual finite mixture, with time-varying
components and constant weights. -/
theorem average_finiteMixture_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ρ : I → RelaxedControl τ U ν) (F : τ → U → E)
    (hF : ∀ᵐ t ∂ν.toMeasure, ∀ i, Integrable (F t) ((ρ i).kernel t)) :
    ∀ᵐ t ∂ν.toMeasure, ∫ u, F t u ∂(finiteMixture w hw hs ρ).kernel t =
      ∑ i, w i • ∫ u, F t u ∂(ρ i).kernel t := by
  filter_upwards [kernel_finiteMixture_ae w hw hs ρ, hF] with t ht htF
  rw [ht, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (hw _)]
  · exact fun i _ ↦ (htF i).smul_measure ENNReal.ofReal_ne_top

end OptimalControl.RelaxedControl

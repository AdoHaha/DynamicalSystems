/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.CompactGraphHamiltonian
public import DynamicalSystems.OptimalControl.ContinuousTime.CompactRelaxedField
import DynamicalSystems.OptimalControl.ContinuousTime.AffineControlPath
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Integral

/-! Hamiltonian comparisons against all fixed-marginal occupation measures
localize to a common almost-everywhere minimum over compact controls. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Interval

namespace OptimalControl

namespace RelaxedControl

variable {τ U : Type*} [MeasurableSpace τ] [MeasurableSpace U]

/-- A Markov kernel induces the occupation law with the prescribed
time marginal. -/
noncomputable def ofMarkovKernel (ν : ProbabilityMeasure τ) (κ : Kernel τ U)
    [IsMarkovKernel κ] : RelaxedControl τ U ν := by
  refine ⟨⟨ν.toMeasure ⊗ₘ κ, inferInstance⟩, ?_⟩
  apply Subtype.ext
  exact Measure.fst_compProd _ _

/-- The conditional kernel recovers the kernel used to construct the
occupation measure, almost everywhere. -/
theorem kernel_ofMarkovKernel_ae [StandardBorelSpace U] [Nonempty U]
    (ν : ProbabilityMeasure τ) (κ : Kernel τ U) [IsMarkovKernel κ] :
    ∀ᵐ t ∂ν.toMeasure, (ofMarkovKernel ν κ).kernel t = κ t :=
  Kernel.ae_eq_of_compProd_eq (ofMarkovKernel ν κ).disintegrate

end RelaxedControl

/-- The real interval form of integration on the full horizon. -/
theorem integral_horizon_eq_intervalIntegral {T : ℝ} (hT : 0 < T)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : ControlTime T → Y) :
    T • (∫ t, g t ∂horizonProbability T hT) =
      ∫ s in 0..T, g (projIcc 0 T hT.le s) := by
  have ht : (Ioc (timeZero T hT.le) (timeEnd T hT.le) : Set (ControlTime T))
      = {timeZero T hT.le}ᶜ := by
    ext s
    have hl := s.2.1
    have hu := s.2.2
    have he : s = timeZero T hT.le ↔ (s : ℝ) = 0 := Subtype.ext_iff
    change (0 < (s : ℝ) ∧ (s : ℝ) ≤ T) ↔ ¬ s = timeZero T hT.le
    rw [he]
    constructor
    · exact fun hz ↦ ne_of_gt hz.1
    · exact fun hn ↦ ⟨lt_of_le_of_ne hl (Ne.symm hn), hu⟩
  have hm : (horizonProbability T hT).toMeasure {timeZero T hT.le} = 0 := by
    change ((ENNReal.ofReal T)⁻¹ • horizonVolume T) {timeZero T hT.le} = 0
    rw [Measure.smul_apply, horizonVolume,
      comap_subtype_coe_apply measurableSet_Icc, image_singleton, measure_singleton,
      smul_zero]
  have hp := integral_horizon_prefix hT g (timeEnd T hT.le)
  have hres : (horizonProbability T hT).toMeasure.restrict
      ({timeZero T hT.le}ᶜ : Set (ControlTime T)) = (horizonProbability T hT).toMeasure :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]
      simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using hm)
  rw [ht, hres] at hp
  exact hp

private theorem ae_le_of_occupationComparisons {τ U : Type*}
    [MetricSpace τ] [MeasurableSpace τ] [BorelSpace τ] [CompactSpace τ]
    [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]
    (ν : ProbabilityMeasure τ) (ρ : RelaxedControl τ U ν)
    {H : τ → U → ℝ} (hH : Continuous (Function.uncurry H))
    (hmin : ∀ σ : RelaxedControl τ U ν,
      (∫ t, ∫ u, H t u ∂ρ.kernel t ∂ν) ≤ ∫ t, ∫ u, H t u ∂σ.kernel t ∂ν) :
    ∀ᵐ t ∂ν.toMeasure, ∀ u, (∫ v, H t v ∂ρ.kernel t) ≤ H t u := by
  classical
  let h (t : τ) := ∫ u, H t u ∂ρ.kernel t
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  have hi (v : τ → U) (hv : Measurable v) : Integrable (fun t ↦ H t (v t)) ν.toMeasure :=
    Integrable.of_bound (hH.measurable.comp (measurable_id.prodMk hv)).aestronglyMeasurable B
      (Eventually.of_forall fun t ↦ hB (t,v t) (mem_univ _))
  have hh : Integrable h ν.toMeasure :=
    Integrable.of_bound (ρ.stronglyMeasurable_average hH.stronglyMeasurable).aestronglyMeasurable
      B (Eventually.of_forall fun t ↦
        norm_relaxed_average_le (ρ.kernel t) (fun u ↦ hB (t,u) (mem_univ _)))
  let u₀ : τ → U := fun _ ↦ Classical.choice (inferInstance : Nonempty U)
  have he := ae_le_on_compactGraph_of_setIntegral_le univ isCompact_univ H u₀ measurable_const
    (fun _ ↦ mem_univ _) hh (fun v hv _ ↦ hi v hv)
    (Eventually.of_forall fun t ↦ hH.comp (continuous_const.prodMk continuous_id)) ?_
  · exact he.mono fun t ht u ↦ ht u (mem_univ _)
  · intro v hv _ s hs
    let κ := Kernel.piecewise hs (Kernel.deterministic v hv) ρ.kernel
    let σ := RelaxedControl.ofMarkovKernel ν κ
    have hae : ∀ᵐ t ∂ν.toMeasure,
        (∫ u, H t u ∂σ.kernel t) = s.piecewise (fun r ↦ H r (v r)) h t := by
      filter_upwards [RelaxedControl.kernel_ofMarkovKernel_ae ν κ] with t ht
      rw [show σ.kernel t = κ t from ht]
      dsimp only [κ]
      rw [Kernel.integral_piecewise]
      by_cases hm : t ∈ s
      · simp [Set.piecewise, hm, Kernel.deterministic_apply]
      · simp [Set.piecewise, hm, h]
    have hcmp := hmin σ
    rw [integral_congr_ae hae, integral_piecewise hs (hi v hv).integrableOn hh.integrableOn,
      ← integral_add_compl hs hh] at hcmp
    exact (add_le_add_iff_right _).mp hcmp

/-- Integrated optimality over all relaxed comparison laws implies the
pointwise Hamiltonian minimum on one common full-measure set. -/
theorem ae_minimum_of_occupationComparisons
    {U : Type*} [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]
    {T : ℝ} (hT : 0 < T)
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    {H : ControlTime T → U → ℝ} (hH : Continuous (Function.uncurry H))
    (hmin : ∀ σ : RelaxedControl (ControlTime T) U (horizonProbability T hT),
      let proj := projIcc 0 T hT.le
      (∫ s in 0..T, ∫ u, H (proj s) u ∂ρ.kernel (proj s)) ≤
        ∫ s in 0..T, ∫ u, H (proj s) u ∂σ.kernel (proj s)) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ u,
      (∫ v, H (projIcc 0 T hT.le s) v ∂ρ.kernel (projIcc 0 T hT.le s)) ≤
        H (projIcc 0 T hT.le s) u := by
  apply ae_horizonProbability_clamp hT (p := fun s ↦ ∀ u, (∫ v, H s v ∂ρ.kernel s) ≤ H s u)
  apply ae_le_of_occupationComparisons (horizonProbability T hT) ρ hH
  intro σ
  have hσ := hmin σ
  dsimp only at hσ
  rw [← integral_horizon_eq_intervalIntegral hT (fun t ↦ ∫ u, H t u ∂ρ.kernel t),
    ← integral_horizon_eq_intervalIntegral hT (fun t ↦ ∫ u, H t u ∂σ.kernel t)] at hσ
  exact (mul_le_mul_iff_right₀ hT).mp hσ

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedPathConstraintVariation

/-! A positive finite decomposition permits signed perturbations of its mixture weights. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Interval

namespace OptimalControl

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U] {T : ℝ}

set_option maxHeartbeats 450000 in
-- Use one probability mixture for the radial component and the corrected decomposition.
/-- Arbitrary sufficiently small signed perturbations of a strictly positive finite
relaxed decomposition and a nonnegative radial perturbation produce an actual probability
occupation law. The averaged field agrees with the signed combination along every path. -/
theorem eventually_relaxedPathLaw_of_signedInteriorMixture (hT : 0 < T)
    {F : E → U → E} (hF : Continuous (Function.uncurry F)) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ρs : ι → RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) :
    let ρ := RelaxedControl.finiteMixture w (fun i ↦ (hw i).le) hs ρs
    ∀ᶠ z : ℝ × (ι → ℝ) in 𝓝 0, 0 ≤ z.1 →
      ∃ τ : RelaxedControl (ControlTime T) U (horizonProbability T hT),
        ∀ ξ : C(Icc 0 T, E), ∀ᵐ s ∂volume.restrict (Ioc 0 T),
          let x := ξ (projIcc 0 T hT.le s)
          relaxedPathField hT F τ s x = relaxedPathField hT F ρ s x +
            z.1 • (relaxedPathField hT F σ s x - relaxedPathField hT F ρ s x) +
            ∑ i, z.2 i • (relaxedPathField hT F (ρs i) s x - relaxedPathField hT F ρ s x) := by
  intro ρ
  let c (z : ℝ × (ι → ℝ)) := 1 - z.1 - ∑ i, z.2 i
  let w' (z : ℝ × (ι → ℝ)) (i : ι) := c z * w i + z.2 i
  have hc : Continuous c :=
    (continuous_const.sub continuous_fst).sub
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_snd)
  have hwc (i : ι) : Continuous (fun z ↦ w' z i) :=
    (hc.mul continuous_const).add ((continuous_apply i).comp continuous_snd)
  have hw₀ (i : ι) : w' 0 i = w i := by simp [w', c]
  have hpos : ∀ᶠ z in 𝓝 (0 : ℝ × (ι → ℝ)), ∀ i, 0 < w' z i := by
    rw [Filter.eventually_all]
    intro i
    have hi : 0 < w' 0 i := by rw [hw₀]; exact hw i
    exact (hwc i).continuousAt.eventually (Ioi_mem_nhds hi)
  filter_upwards [hpos] with z hz hr
  let weights : Option ι → ℝ := Option.elim' z.1 (w' z)
  let laws := Option.elim' σ ρs
  have hn (i : Option ι) : 0 ≤ weights i := by
    cases i with
    | none => exact hr
    | some i => exact (hz i).le
  have htotal : ∑ i, weights i = 1 := by
    rw [Fintype.sum_option]
    change z.1 + (∑ i, (c z * w i + z.2 i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_one]
    dsimp [c]
    ring
  refine ⟨RelaxedControl.finiteMixture weights hn htotal laws, fun ξ ↦ ?_⟩
  have hi (κ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) (t : ControlTime T) :
      Integrable (fun u ↦ F (ξ t) u) (κ.kernel t) :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₀ := ae_horizonProbability_clamp hT (RelaxedControl.average_finiteMixture_ae w
    (fun i ↦ (hw i).le) hs ρs (fun t u ↦ F (ξ t) u)
    (Eventually.of_forall fun t i ↦ hi (ρs i) t))
  have h₁ := ae_horizonProbability_clamp hT (RelaxedControl.average_finiteMixture_ae weights
    hn htotal laws (fun t u ↦ F (ξ t) u) (Eventually.of_forall fun t i ↦ hi (laws i) t))
  filter_upwards [h₀, h₁] with s hρ hτ
  let x := ξ (projIcc 0 T hT.le s)
  let a := relaxedPathField hT F ρ s x
  let f (i : ι) := relaxedPathField hT F (ρs i) s x
  let b := relaxedPathField hT F σ s x
  have ha : a = ∑ i, w i • f i := hρ
  change relaxedPathField hT F (RelaxedControl.finiteMixture weights hn htotal laws) s x =
    a + z.1 • (b - a) + ∑ i, z.2 i • (f i - a)
  change relaxedPathField hT F (RelaxedControl.finiteMixture weights hn htotal laws) s x =
    ∑ i, weights i • relaxedPathField hT F (laws i) s x at hτ
  rw [hτ, Fintype.sum_option]
  change z.1 • b + ∑ i, (c z * w i + z.2 i) • f i =
    a + z.1 • (b - a) + ∑ i, z.2 i • (f i - a)
  simp_rw [add_smul, mul_smul, smul_sub]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← ha, Finset.sum_sub_distrib,
    ← Finset.sum_smul]
  simp only [c, sub_smul, one_smul]
  abel

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.OccupationHamiltonianMinimum
import Mathlib.Probability.Kernel.Integral

/-! Measurable-time localization of relaxed Hamiltonian comparisons. -/

public section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace

namespace OptimalControl

/-- Relaxed Hamiltonian comparisons localize even when the time profile is merely
integrable. Only constant-control profiles and the reference Hamiltonian average
need integrability. Continuity in the control variable gives one common full-measure
set of minimizing times. -/
theorem ae_minimum_of_occupationComparisons_of_integrable
    {τ U : Type*} [MeasurableSpace τ]
    [TopologicalSpace U] [MeasurableSpace U] [StandardBorelSpace U]
    [SeparableSpace U] [Nonempty U]
    (ν : ProbabilityMeasure τ) (ρ : RelaxedControl τ U ν) (H : τ → U → ℝ)
    (href : Integrable (fun t ↦ ∫ v, H t v ∂ρ.kernel t) ν.toMeasure)
    (hc : ∀ u, Integrable (fun t ↦ H t u) ν.toMeasure)
    (hcont : ∀ᵐ t ∂ν.toMeasure, Continuous (H t))
    (hmin : ∀ σ : RelaxedControl τ U ν,
      (∫ t, ∫ u, H t u ∂ρ.kernel t ∂ν) ≤ ∫ t, ∫ u, H t u ∂σ.kernel t ∂ν) :
    ∀ᵐ t ∂ν.toMeasure, ∀ u, (∫ v, H t v ∂ρ.kernel t) ≤ H t u := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense U
  let h (t : τ) := ∫ u, H t u ∂ρ.kernel t
  have hfixed (u : U) : ∀ᵐ t ∂ν.toMeasure, h t ≤ H t u := by
    apply ae_le_of_forall_setIntegral_le href (hc u)
    intro s hs _
    let κ := Kernel.piecewise hs (Kernel.deterministic (fun _ ↦ u) measurable_const) ρ.kernel
    let σ := RelaxedControl.ofMarkovKernel ν κ
    have hae : ∀ᵐ t ∂ν.toMeasure,
        (∫ v, H t v ∂σ.kernel t) = s.piecewise (fun r ↦ H r u) h t := by
      filter_upwards [RelaxedControl.kernel_ofMarkovKernel_ae ν κ] with t ht
      rw [show σ.kernel t = κ t from ht]
      dsimp only [κ]
      rw [Kernel.integral_piecewise]
      by_cases hm : t ∈ s
      · simp [Set.piecewise, hm, Kernel.deterministic_apply]
      · simp [Set.piecewise, hm, h]
    have hcmp := hmin σ
    rw [integral_congr_ae hae, integral_piecewise hs (hc u).integrableOn href.integrableOn,
      ← integral_add_compl hs href] at hcmp
    exact (add_le_add_iff_right _).mp hcmp
  have hd : ∀ᵐ t ∂ν.toMeasure, ∀ u ∈ D, h t ≤ H t u :=
    (ae_ball_iff hDc).2 fun u _ ↦ hfixed u
  filter_upwards [hd, hcont] with t ht hct
  exact hDd.induction ht (isClosed_le continuous_const hct)

end OptimalControl

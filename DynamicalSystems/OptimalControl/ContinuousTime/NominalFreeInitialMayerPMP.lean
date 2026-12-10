/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FreeInitialMayerPMP
public import DynamicalSystems.OptimalControl.ContinuousTime.NominalEndpointFamilyMultipliers

/-!
# Free-initial Mayer conditions from nominal endpoint derivatives

The endpoint comparison maps need only be continuous near zero and differentiable
at zero. The terminal objective and equality map may also be differentiated at
the nominal endpoint alone, with continuity of the equality map nearby.
-/

public section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Interval Topology RealInnerProductSpace

namespace OptimalControl

variable {E M U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [DecidableEq (E ⊕ U)]

/-- The free-initial Mayer conditions follow from continuous endpoint families
with their nominal first variations. -/
theorem exists_freeInitialMayerPMP_of_nominalEndpointFamilies
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E}
    (hA : IntervalIntegrable A volume a b)
    (q : E × E) (Φ : E × E → ℝ) (G : E × E → M)
    (DΦ : E × E →L[ℝ] ℝ) (DG : E × E →L[ℝ] M)
    (hΦ' : HasFDerivAt Φ DΦ q) (hG' : HasFDerivAt G DG q)
    (hGc : ∃ r > 0, ContinuousOn G (Metric.ball q r))
    (hregular : Function.Surjective DG)
    (η d : (E ⊕ U) → ℝ → E)
    (hint : ∀ i, IntervalIntegrable (fun t ↦ A t (η i t) + d i t) volume a b)
    (hvar : ∀ i, ∀ t ∈ Icc a b, η i t = η i a + ∫ s in a..t, (A s (η i s) + d i s))
    (hini : ∀ z, η (Sum.inl z) a = z)
    (hzero : ∀ z, d (Sum.inl z) = 0)
    (hcontrol : ∀ u, η (Sum.inr u) a = 0)
    (families : ∀ I : Finset (E ⊕ U), ∃
      (ends : EuclideanSpace ℝ I → E × E) (D : EuclideanSpace ℝ I →L[ℝ] E × E),
      ends 0 = q ∧ (∃ r > 0, ContinuousOn ends (Metric.ball 0 r)) ∧ HasFDerivAt ends D 0 ∧
      (∀ i : I, D (EuclideanSpace.single i 1) = (η i a, η i b)) ∧
      (∀ᶠ θ in 𝓝 0, θ ∈ EndpointFamily.comparisonSimplex I →
        G (ends θ) = G q → Φ q ≤ Φ (ends θ))) :
    ∃ (c : ℝ) (p : ℝ → E), 0 ≤ c ∧ Continuous p ∧ (c ≠ 0 ∨ p a ≠ 0 ∨ p b ≠ 0) ∧
      IntervalIntegrable (fun t ↦ (A t).adjoint (p t)) volume a b ∧
      (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s)) ∧
      (∀ z : E × E, DG z = 0 → ⟪p a, z.1⟫ - ⟪p b, z.2⟫ = c * DΦ z) ∧
      ∀ u, (∫ t in a..b, ⟪p t, d (Sum.inr u) t⟫) ≤ 0 := by
  let e (i : E ⊕ U) := (η i a, η i b)
  obtain ⟨w, hw, hw₁, hwvariation⟩ :=
    EndpointFamily.exists_common_normalized_multiplier_of_continuous_nominal
      (fun i ↦ DΦ (e i)) (fun i ↦ DG (e i)) fun I ↦ by
    obtain ⟨ends, D, hbase, ⟨r, hr, hc⟩, hD, hvertex, hopt⟩ := families I
    have hcompJ : HasFDerivAt (Φ ∘ ends) (DΦ.comp D) 0 := (hbase.symm ▸ hΦ').comp 0 hD
    have hcompC : HasFDerivAt (G ∘ ends) (DG.comp D) 0 := (hbase.symm ▸ hG').comp 0 hD
    refine ⟨Φ ∘ ends, G ∘ ends, DΦ.comp D, DG.comp D, ?_, ?_, hcompJ, hcompC, ?_, ?_⟩
    · simpa only [Function.comp_apply, hbase] using hopt
    · obtain ⟨rG, hrG, hGcont⟩ := hGc
      have hnear : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ I), ends x ∈ Metric.ball q rG := by
        have hs : Metric.ball q rG ∈ 𝓝 (ends 0) := hbase ▸ Metric.ball_mem_nhds q hrG
        exact hD.continuousAt.eventually hs
      obtain ⟨r', hr', hmap⟩ := Metric.eventually_nhds_iff_ball.mp hnear
      refine ⟨min r r', lt_min hr hr', hGcont.comp (hc.mono ?_) ?_⟩
      · exact Metric.ball_subset_ball (min_le_left _ _)
      · exact fun x hx ↦ hmap x (Metric.ball_subset_ball (min_le_right _ _) hx)
    · intro i
      rw [comp_apply, hvertex]
    · intro i
      rw [comp_apply, hvertex]
  exact exists_freeInitialMayerPMP_of_endpointDirections hab hA DΦ DG hregular η d hint hvar
    hini hzero hcontrol w hw hw₁ hwvariation

end OptimalControl

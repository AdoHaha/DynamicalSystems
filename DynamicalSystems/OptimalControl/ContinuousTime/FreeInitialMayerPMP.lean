/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.BackwardLinearAdjoint
public import DynamicalSystems.Mathlib.Analysis.ODE.IntegralAdjointPairing
public import DynamicalSystems.OptimalControl.ContinuousTime.EndpointFamilyMultipliers
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Free-initial Mayer necessity from endpoint families

An actual constrained minimum over differentiable comparison families yields
one multiplier for every signed initial variation and every control comparison.
The shared Volterra adjoint converts these inequalities into joint endpoint
transversality and integrated Hamiltonian comparisons.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Interval Topology RealInnerProductSpace
open ContinuousLinearMap

namespace OptimalControl

variable {E M U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [DecidableEq (E ⊕ U)]

omit [DecidableEq (E ⊕ U)] [FiniteDimensional ℝ M] in
/-- A common signed multiplier on the linearized endpoint directions gives
an adjoint and the free-initial Mayer necessary conditions. -/
theorem exists_freeInitialMayerPMP_of_endpointDirections
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E}
    (hA : IntervalIntegrable A volume a b)
    (DΦ : E × E →L[ℝ] ℝ) (DG : E × E →L[ℝ] M)
    (hregular : Function.Surjective DG)
    (η d : (E ⊕ U) → ℝ → E)
    (hint : ∀ i, IntervalIntegrable (fun t ↦ A t (η i t) + d i t) volume a b)
    (hvar : ∀ i, ∀ t ∈ Icc a b, η i t = η i a + ∫ s in a..t, (A s (η i s) + d i s))
    (hini : ∀ z, η (Sum.inl z) a = z)
    (hzero : ∀ z, d (Sum.inl z) = 0)
    (hcontrol : ∀ u, η (Sum.inr u) a = 0)
    (w : ℝ × M) (hw : ‖w‖ = 1) (hw₁ : 0 ≤ w.1)
    (hwvariation : ∀ i, 0 ≤ w.1 * DΦ (η i a, η i b) + ⟪w.2, DG (η i a, η i b)⟫) :
    ∃ (c : ℝ) (p : ℝ → E), 0 ≤ c ∧ Continuous p ∧ (c ≠ 0 ∨ p a ≠ 0 ∨ p b ≠ 0) ∧
      IntervalIntegrable (fun t ↦ (A t).adjoint (p t)) volume a b ∧
      (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s)) ∧
      (∀ z : E × E, DG z = 0 → ⟪p a, z.1⟫ - ⟪p b, z.2⟫ = c * DΦ z) ∧
      ∀ u, (∫ t in a..b, ⟪p t, d (Sum.inr u) t⟫) ≤ 0 := by
  let e (i : E ⊕ U) := (η i a, η i b)
  let L : (E × E) →L[ℝ] ℝ := w.1 • DΦ + (innerSL ℝ w.2).comp DG
  let ℓ := (InnerProductSpace.toDual ℝ E).symm (L.comp (inl ℝ E E))
  let pT := -(InnerProductSpace.toDual ℝ E).symm (L.comp (inr ℝ E E))
  have hsplit (z : E × E) : L z = ⟪ℓ, z.1⟫ - ⟪pT, z.2⟫ := by
    rw [show z = (z.1, 0) + (0, z.2) by simp, map_add]
    simp [ℓ, pT, InnerProductSpace.toDual_symm_apply, sub_eq_add_neg]
  obtain ⟨p, hpc, hpT, hpd, hback, hfwd⟩ :=
    DynamicalSystems.exists_backward_linearAdjoint hab hA (r := 0)
      (by
        change IntervalIntegrable (fun _ : ℝ ↦ (0 : E)) volume a b
        exact intervalIntegrable_const) pT
  simp only [Pi.zero_apply, add_zero] at hpd hback hfwd
  have hdual (i : E ⊕ U) :
      (∫ t in a..b, ⟪p t, d i t⟫) = ⟪p b, η i b⟫ - ⟪p a, η i a⟫ := by
    have hpd' : IntervalIntegrable (fun t ↦ -(A t).adjoint (p t) - (0 : E)) volume a b := by
      convert hpd.neg using 1
      funext t
      simp
    have hfwd' (t : ℝ) (ht : t ∈ Icc a b) :
        p t = p a + ∫ s in a..t, -(A s).adjoint (p s) - (0 : E) := by
      simpa [intervalIntegral.integral_neg, sub_eq_add_neg] using hfwd t ht
    simpa using DynamicalSystems.integral_adjoint_pairing hab hpd' (hint i) hfwd' (hvar i)
  have hsign (i : E ⊕ U) : 0 ≤
      ⟪ℓ - p a, η i a⟫ - ∫ t in a..b, ⟪p t, d i t⟫ := by
    have h : 0 ≤ L (e i) := hwvariation i
    rw [hsplit, ← hpT] at h
    change 0 ≤ ⟪ℓ, η i a⟫ - ⟪p b, η i b⟫ at h
    rw [inner_sub_left, hdual]
    linarith
  have hℓ : ℓ = p a := by
    have h := hsign (Sum.inl (-(ℓ - p a)))
    rw [hini, hzero] at h
    simp only [Pi.zero_apply, inner_zero_right, intervalIntegral.integral_zero,
      sub_zero, inner_neg_right] at h
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      (le_antisymm (by linarith) real_inner_self_nonneg))
  have htrans (z : E × E) : L z = ⟪p a, z.1⟫ - ⟪p b, z.2⟫ := by
    rw [hsplit, hℓ, hpT]
  have hnontriv : w.1 ≠ 0 ∨ p a ≠ 0 ∨ p b ≠ 0 := by
    by_contra! h
    have hn (z : E × E) : ⟪w.2, DG z⟫ = 0 := by
      simpa [L, h.1, h.2.1, h.2.2] using htrans z
    obtain ⟨z, hz⟩ := hregular w.2
    have hz' : w.2 = 0 := inner_self_eq_zero.mp (hz ▸ hn z)
    simp [Prod.norm_def, h.1, hz'] at hw
  refine ⟨w.1, p, hw₁, hpc, hnontriv, hpd, hback, ?_, ?_⟩
  · intro z hz
    simpa [L, hz] using (htrans z).symm
  · intro u
    have h := hsign (Sum.inr u)
    simpa [hcontrol] using h


/-- Necessary Mayer conditions for actual differentiable endpoint comparison
families. The first directions are arbitrary signed initial variations. The
second directions have zero initial variation and compare control fields.
The endpoint constraint is a regular level set of a differentiable map. -/
theorem exists_freeInitialMayerPMP_of_endpointFamilies
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E}
    (hA : IntervalIntegrable A volume a b)
    (q : E × E) (Φ : E × E → ℝ) (G : E × E → M)
    (DΦ : E × E →L[ℝ] ℝ) (DG : E × E →L[ℝ] M)
    (hΦ : ContDiffAt ℝ 1 Φ q) (hG : ContDiffAt ℝ 1 G q)
    (hΦ' : HasFDerivAt Φ DΦ q) (hG' : HasFDerivAt G DG q)
    (hregular : Function.Surjective DG)
    (η d : (E ⊕ U) → ℝ → E)
    (hint : ∀ i, IntervalIntegrable (fun t ↦ A t (η i t) + d i t) volume a b)
    (hvar : ∀ i, ∀ t ∈ Icc a b, η i t = η i a + ∫ s in a..t, (A s (η i s) + d i s))
    (hini : ∀ z, η (Sum.inl z) a = z)
    (hzero : ∀ z, d (Sum.inl z) = 0)
    (hcontrol : ∀ u, η (Sum.inr u) a = 0)
    (families : ∀ I : Finset (E ⊕ U), ∃
      (ends : EuclideanSpace ℝ I → E × E) (D : EuclideanSpace ℝ I →L[ℝ] E × E),
      ends 0 = q ∧ ContDiffAt ℝ 1 ends 0 ∧ HasFDerivAt ends D 0 ∧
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
    EndpointFamily.exists_common_normalized_multiplier (fun i ↦ DΦ (e i))
      (fun i ↦ DG (e i)) fun I ↦ by
    obtain ⟨ends, D, hbase, hdiff, hD, hvertex, hopt⟩ := families I
    let J := Φ ∘ ends
    let C := G ∘ ends
    have hcJ : ContDiffAt ℝ 1 J 0 := by
      exact (hbase.symm ▸ hΦ).comp 0 hdiff
    have hcC : ContDiffAt ℝ 1 C 0 := by
      exact (hbase.symm ▸ hG).comp 0 hdiff
    have hcompJ : HasFDerivAt J (DΦ.comp D) 0 :=
      (hbase.symm ▸ hΦ').comp 0 hD
    have hcompC : HasFDerivAt C (DG.comp D) 0 :=
      (hbase.symm ▸ hG').comp 0 hD
    refine ⟨J, C, fderiv ℝ J, fderiv ℝ C, ?_, ?_,
      hcJ.continuousAt_fderiv (by norm_num), hcC.continuousAt_fderiv (by norm_num), ?_, ?_⟩
    · simpa only [J, C, Function.comp_apply, hbase] using hopt
    · filter_upwards [hcJ.eventually (by norm_num), hcC.eventually (by norm_num)] with θ hJ hC
      exact ⟨(hJ.differentiableAt (by norm_num)).hasFDerivAt,
        (hC.differentiableAt (by norm_num)).hasFDerivAt⟩
    · intro i
      rw [hcompJ.fderiv, comp_apply, hvertex]
    · intro i
      rw [hcompC.fderiv, comp_apply, hvertex]
  exact exists_freeInitialMayerPMP_of_endpointDirections hab hA DΦ DG hregular η d hint hvar
    hini hzero hcontrol w hw hw₁ hwvariation

end OptimalControl

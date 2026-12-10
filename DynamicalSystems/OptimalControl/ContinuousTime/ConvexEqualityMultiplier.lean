/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Multipliers for a differentiable objective on a convex equality slice

At a minimum on a convex domain with an affine equality, every feasible
chord has a nonnegative objective differential. The convex image of
displacements under the equality and the objective differential admits a
supporting covector with a nonnegative objective coefficient. The result
allows an abnormal covector when the equality map is degenerate on the
domain.
-/

@[expose] public section

open Set
open scoped Topology

namespace OptimalControl

/-- A finite-dimensional convex set containing zero on its boundary
admits a nonzero supporting functional at zero. -/
theorem exists_support_at_zero_of_notMem_interior {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : Set X} (hC : Convex ℝ C) (h0 : (0 : X) ∈ C) (h0' : (0 : X) ∉ interior C) :
    ∃ (q : X →L[ℝ] ℝ), q ≠ 0 ∧ ∀ x ∈ C, 0 ≤ q x := by
  by_cases hI : (interior C).Nonempty
  · obtain ⟨q, hq, hsep⟩ := geometric_hahn_banach_of_nonempty_interior_point hC h0' hI
    exact ⟨-q, neg_ne_zero.mpr hq, fun x hx ↦ by
      simpa only [map_zero, neg_apply, neg_nonneg] using hsep x hx⟩
  · have hA : affineSpan ℝ C ≠ ⊤ := fun hA ↦
      hI (hC.interior_nonempty_iff_affineSpan_eq_top.mpr hA)
    have hV : vectorSpan ℝ C = Submodule.span ℝ C := by
      rw [vectorSpan_eq_span_vsub_set_right_ne _ h0]
      simp
    have hS : Submodule.span ℝ C ≠ ⊤ := by
      intro hS
      have hD : (affineSpan ℝ C).direction = ⊤ := by
        rw [direction_affineSpan, hV, hS]
      exact hA ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨0, subset_affineSpan _ _ h0⟩).mp hD)
    obtain ⟨q, hq, hker⟩ := (Submodule.span ℝ C).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hS)
    let Q : X →L[ℝ] ℝ := ⟨q, q.continuous_of_finiteDimensional⟩
    refine ⟨Q, fun he ↦ hq (congrArg ContinuousLinearMap.toLinearMap he), fun x hx ↦ ?_⟩
    have hq0 : q x = 0 := hker (Submodule.subset_span hx)
    exact hq0.ge

/-- At a feasible optimum of a differentiable objective on a convex domain
with an affine equality, support the linearized objective with a
nonnegative cost multiplier and an equality multiplier. -/
theorem exists_convexEqualityMultiplier {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {S : Set X} (hS : Convex ℝ S) {z₀ : X} (hz₀ : z₀ ∈ S)
    (T : X →L[ℝ] W) {J : X → ℝ} {D : X →L[ℝ] ℝ} (hD : HasFDerivAt J D z₀)
    (hmin : ∀ z ∈ S, T z = T z₀ → J z₀ ≤ J z) :
    ∃ (c : ℝ) (b : W →L[ℝ] ℝ),
      0 ≤ c ∧ ¬ (c = 0 ∧ b = 0) ∧ ∀ z ∈ S, 0 ≤ c * D (z - z₀) + b (T (z - z₀)) := by
  let L : X × ℝ →L[ℝ] W × ℝ :=
    (T.comp (ContinuousLinearMap.fst ℝ X ℝ)).prod
      ((D.comp (ContinuousLinearMap.fst ℝ X ℝ)) + ContinuousLinearMap.snd ℝ X ℝ)
  let A := (fun z ↦ -z₀ + z) '' S
  let C := L '' (A ×ˢ Ici (0 : ℝ))
  have hC : Convex ℝ C :=
    ((hS.translate (-z₀)).prod (convex_Ici 0)).linear_image L.toLinearMap
  have hA₀ : (0 : X) ∈ A := ⟨z₀, hz₀, neg_add_cancel z₀⟩
  have hC₀ : (0 : W × ℝ) ∈ C :=
    ⟨(0,0), ⟨hA₀, by simp⟩, map_zero L⟩
  have hneg (r : ℝ) (hr : r < 0) : (0, r) ∉ C := by
    rintro ⟨⟨v, w⟩, ⟨⟨z, hz, hv⟩, hw⟩, he⟩
    change -z₀ + z = v at hv
    change 0 ≤ w at hw
    have hzT : T z = T z₀ := by
      have hT : T (-z₀ + z) = 0 := by
        rw [hv]
        exact congrArg Prod.fst he
      simp only [map_add, map_neg] at hT
      simpa only [← add_assoc, add_neg_cancel, zero_add, add_zero] using
        congrArg (T z₀ + ·) hT
    have hlocal : IsLocalMinOn J (S ∩ {z | T z = T z₀}) z₀ :=
      (show IsMinOn J (S ∩ {z | T z = T z₀}) z₀ from fun z hz ↦ hmin z hz.1 hz.2).isLocalMinOn
    have hS' : Convex ℝ (S ∩ {z | T z = T z₀}) :=
      hS.inter ((convex_singleton (T z₀)).linear_preimage T.toLinearMap)
    have ht := sub_mem_posTangentConeAt_of_segment_subset
      (hS'.segment_subset ⟨hz₀, rfl⟩ ⟨hz, hzT⟩)
    have hd := hlocal.hasFDerivWithinAt_nonneg hD.hasFDerivWithinAt ht
    have hR : D (-z₀ + z) + w = r := by
      rw [hv]
      exact congrArg Prod.snd he
    rw [add_comm (-z₀) z, ← sub_eq_add_neg] at hR
    linarith
  have h0not : (0 : W × ℝ) ∉ interior C := by
    intro h0
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0)
    have hm : (0, -(ε/2)) ∈ Metric.ball (0 : W × ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      simp only [norm_zero, norm_neg, Real.norm_of_nonneg (show 0 ≤ ε/2 by linarith), max_lt_iff]
      exact ⟨hε, by linarith⟩
    exact hneg (-(ε/2)) (by linarith) (interior_subset (hb hm))
  obtain ⟨q, hq, hsep⟩ := exists_support_at_zero_of_notMem_interior hC hC₀ h0not
  let c := q (0,1)
  let b := q.comp (ContinuousLinearMap.inl ℝ W ℝ)
  have heval (w : W) (r : ℝ) : q (w,r) = b w + c * r := by
    have hsplit : (w,r) = (w,0) + r • ((0 : W), (1 : ℝ)) := by ext <;> simp
    nth_rw 1 [hsplit]
    simp only [map_add, map_smul, smul_eq_mul, b, c]
    change q (w,0) + r * q (0,1) = q (w,0) + q (0,1) * r
    rw [mul_comm r]
  have hc : 0 ≤ c := hsep (0,1) ⟨(0,1), ⟨hA₀, by simp⟩, by simp [L]⟩
  refine ⟨c,b,hc, ?_, ?_⟩
  · rintro ⟨hc₀,hb₀⟩
    apply hq
    apply ContinuousLinearMap.ext
    intro x
    change q x = 0
    rw [← Prod.eta x, heval]
    simp [hc₀, hb₀]
  · intro z hz
    have h : (T (z - z₀), D (z - z₀)) ∈ C :=
      ⟨(z - z₀,0), ⟨⟨z,hz, by abel_nf⟩, by simp⟩, by simp [L]⟩
    have hn := hsep _ h
    rw [heval] at hn
    linarith

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Stability.FrozenLyapunov
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

/-!
# Matching the fast transient including time zero

Evolve the actual fast error at time s for the remaining frozen fast time
(t-s)/ε. Differentiating this comparison cancels the singular term by the
flow identity. The remaining perturbations accumulate over a time of order ε.
This version uses an explicit decaying Lipschitz bound for the joint dependence
on frozen parameters and initial error, stronger than stability at the origin.
-/

@[expose] public noncomputable section

open Set Real Filter
open scoped NNReal Topology

namespace SlowFast

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : Model E F} {A : FrozenFlow S}

/-- A smooth frozen flow with exponentially decreasing sensitivity to initial
error and parameters. Its sensitivity rate can differ from its decay rate. -/
structure Layer (A : FrozenFlow S) where
  B : ℝ
  b : ℝ
  B_nonneg : 0 ≤ B
  b_pos : 0 < b
  smooth : ∀ p ∈ A.domain, ∀ s : ℝ, 0 ≤ s →
    DifferentiableAt ℝ A.flow.uncurry (p, s)
  lip : ∀ s : ℝ, 0 ≤ s → LipschitzOnWith
    ⟨B * exp (-(b * s)), mul_nonneg B_nonneg (exp_pos _).le⟩ (fun p ↦ A.flow p s) A.domain

namespace Layer

variable (D : Layer A)

def J (A : FrozenFlow S) (p : ℝ × E × F) (s : ℝ) :=
  fderiv ℝ A.flow.uncurry (p, s)

include D in
/-- Moving forward along the frozen state or advancing the elapsed time gives
the same derivative. Only the forward semigroup identity is needed. -/
theorem cancel {p} (hp : p ∈ A.domain) {s} (hs : 0 ≤ s) :
    J A p s ((0, 0, S.frozen p), 0) = J A p s (0, 1) := by
  have hd := A.ode p hp 0 le_rfl
  rw [A.initial p hp] at hd
  let g := fun h ↦ ((p.1, p.2.1, A.flow p h), s)
  let f := fun h ↦ (p, h + s)
  have hg : HasDerivAt g ((0, 0, S.frozen p), 0) 0 :=
    ((hasDerivAt_const (0 : ℝ) p.1).prodMk
      ((hasDerivAt_const (0 : ℝ) p.2.1).prodMk hd)).prodMk (hasDerivAt_const _ s)
  have hf : HasDerivAt f (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) p).prodMk ((hasDerivAt_id' 0).add_const s)
  have he : HasFDerivAt A.flow.uncurry (J A p s) (p, s) := (D.smooth p hp s hs).hasFDerivAt
  have hx : HasFDerivAt A.flow.uncurry (J A p s) (g 0) := by simp only [g, A.initial p hp]; exact he
  have hy : HasFDerivAt A.flow.uncurry (J A p s) (f 0) := by simp only [f, zero_add]; exact he
  apply UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffOn_Ici 0 0 le_rfl)
    (hx.comp_hasDerivAt 0 hg).hasDerivWithinAt
  exact (hy.comp_hasDerivAt 0 hf).hasDerivWithinAt.congr
    (fun h hh ↦ A.shift p hp s hs h hh) (A.shift p hp s hs 0 le_rfl)

theorem sensitivity {p} (hp : p ∈ A.domain) {s} (hs : 0 ≤ s) (d : ℝ × E × F) :
    ‖J A p s (d, 0)‖ ≤ D.B * exp (-(D.b * s)) * ‖d‖ := by
  let i := ContinuousLinearMap.inl ℝ (ℝ × E × F) ℝ
  have hi : HasFDerivAt (fun x ↦ (x, s)) i p :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hj : HasFDerivAt A.flow.uncurry (J A p s) ((fun x ↦ (x, s)) p) :=
    (D.smooth p hp s hs).hasFDerivAt
  have hd := hj.comp p hi
  exact (((J A p s).comp i).le_opNorm d).trans (mul_le_mul_of_nonneg_right
    (hd.le_of_lipschitzOn (A.isOpen.mem_nhds hp) (D.lip s hs)) (norm_nonneg _))

/-- Uniform error relative to the frozen trajectory starting at the true
initial point. The perturbation d includes time and slow-state velocities. -/
theorem match_initial {T ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    {p d : ℝ → ℝ × E × F} (hp : ∀ s ∈ Icc 0 T, p s ∈ A.domain)
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt p (d s + ε⁻¹ • (0, 0, S.frozen (p s))) s)
    (hb : ∀ s ∈ Icc 0 T, ‖d s‖ ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(p t).2.2 - A.flow (p 0) (t / ε)‖ ≤ ε * (D.B * C / D.b) := by
  let τ := fun s ↦ (t - s) / ε
  let w := fun s ↦ A.flow (p s) (τ s) - A.flow (p 0) (t / ε)
  let dw := fun s ↦ J A (p s) (τ s) (d s, 0)
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hτ (s) (hs : s ∈ Icc 0 t) : 0 ≤ τ s := div_nonneg (sub_nonneg.mpr hs.2) hε.le
  have hw (s) (hs : s ∈ Icc 0 t) : HasDerivAt w (dw s) s := by
    have hu : HasDerivAt τ (-ε⁻¹) s := by
      simpa only [neg_div, one_div] using ((hasDerivAt_id' s).const_sub t).div_const ε
    have hc := (D.smooth _ (hp s (sub hs)) _ (hτ s hs)).hasFDerivAt.comp_hasDerivAt s
      ((hd s (sub hs)).prodMk hu)
    apply (hc.sub_const (A.flow (p 0) (t / ε))).congr_deriv
    change J A (p s) (τ s) (_, _) = dw s
    rw [show (d s + ε⁻¹ • ((0 : ℝ), (0 : E), S.frozen (p s)), -ε⁻¹) =
        (d s, (0 : ℝ)) + ε⁻¹ • (((0, 0, S.frozen (p s)), (0 : ℝ)) - (0, 1)) by
          ext <;> simp]
    rw [map_add, map_smul, map_sub, D.cancel (hp s (sub hs)) (hτ s hs)]
    simp [dw]
  let B := fun s ↦ ε * (D.B * C / D.b) * exp (-(D.b * τ s))
  let B' := fun s ↦ D.B * exp (-(D.b * τ s)) * C
  have hB (s) : HasDerivAt B (B' s) s := by
    have hu : HasDerivAt τ (-ε⁻¹) s := by
      simpa only [neg_div, one_div] using ((hasDerivAt_id' s).const_sub t).div_const ε
    convert ((hu.const_mul D.b).neg.exp.const_mul (ε * (D.B * C / D.b))) using 1
    unfold B'
    have h := D.b_pos
    simp only [Pi.neg_apply]
    field_simp
  have h0 : ‖w 0‖ ≤ B 0 := by
    have := D.B_nonneg
    have := D.b_pos
    simp only [w, τ, sub_zero, sub_self, norm_zero]
    unfold B
    positivity
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := w) (f' := dw) (B := B) (B' := B')
    (fun s hs ↦ (hw s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hw s (Ico_subset_Icc_self hs)).hasDerivWithinAt) h0 hB
    (fun s hs ↦ (D.sensitivity (hp s (sub (Ico_subset_Icc_self hs)))
      (hτ s (Ico_subset_Icc_self hs)) (d s)).trans (mul_le_mul_of_nonneg_left
        (hb s (sub (Ico_subset_Icc_self hs))) (mul_nonneg D.B_nonneg (exp_pos _).le)))
    (right_mem_Icc.mpr ht.1)
  simpa only [w, τ, B, sub_self, zero_div, A.initial _ (hp t ht), mul_zero, neg_zero,
    exp_zero, mul_one] using h

end Layer
end SlowFast

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.GlobalExistenceLinear
import DynamicalSystems.Mathlib.Analysis.ODE.ExistUnique
import DynamicalSystems.Mathlib.Analysis.ODE.RadialTruncation
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuation using a strict estimate on solution prefixes

Truncate the field only outside a prescribed ball and time interval.
Continuous induction shows that no solution can reach the boundary.
This gives existence and uniqueness on the common time interval even when
the original field has no global growth bound.
-/

@[expose] public section

open Set Metric Filter
open scoped NNReal Topology

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {x₀ : E} {R T : ℝ}

/-- Any solution prefix in the closed ball ends in its interior. -/
def Trapping (f : ℝ → E → E) (x₀ : E) (R T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x : ℝ → E, x 0 = x₀ → (∀ s ∈ Icc 0 t, ‖x s‖ ≤ R) →
    (∀ s ∈ Icc 0 t, HasDerivAt x (f s (x s)) s) → ‖x t‖ < R

/-- A prefix estimate prevents escape, even if the differential equation
is only known to hold inside the ball. -/
theorem Trapping.confined (h : Trapping f x₀ R T) (hi : ‖x₀‖ ≤ R)
    {x : ℝ → E} (hx : x 0 = x₀) (hc : ContinuousOn x (Icc 0 T))
    (hd : ∀ s ∈ Icc 0 T, ‖x s‖ ≤ R → HasDerivAt x (f s (x s)) s) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R := by
  let U := {s | ‖x s‖ ≤ R}
  have hclosed : IsClosed (U ∩ Icc 0 T) := by
    rw [inter_comm]
    exact hc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0 : 0 ∈ U := by simpa [U, hx] using hi
  apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0
  intro t ht sub
  have ht' : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  have hlt := h t ht' x hx (fun _ hs ↦ sub hs)
    (fun s hs ↦ hd s (Icc_subset_Icc_right ht.2.le hs) (sub hs))
  have hm := (hc.norm t ht').eventually (gt_mem_nhds hlt)
  exact mem_of_superset ((nhdsWithin_le_of_mem (mem_of_superset (Icc_mem_nhdsGT ht.2)
      (Icc_subset_Icc_left ht.1))) hm)
    (fun _ hle ↦ le_of_lt hle)

/-- Existence through T and uniqueness among all solutions, including
competitors with no confinement assumption. -/
theorem Trapping.exists_unique [CompleteSpace E] (h : Trapping f x₀ R T)
    (hT : 0 ≤ T) (hi : ‖x₀‖ ≤ R) {K : ℝ≥0}
    (hl : ∀ t ∈ Icc 0 T, LipschitzOnWith K (f t) (closedBall 0 R))
    (hc : ContinuousOn f.uncurry (Icc 0 T ×ˢ closedBall 0 R)) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt x (f t (x t)) t) ∧
      ∀ y : ℝ → E, y 0 = x₀ → (∀ t ∈ Icc 0 T, HasDerivAt y (f t (y t)) t) →
        EqOn y x (Icc 0 T) := by
  have hr := (norm_nonneg _).trans hi
  let τ := fun t ↦ (projIcc 0 T hT t : ℝ)
  let g := fun t x ↦ f (τ t) (radialTrunc R x)
  have ht (t) : τ t ∈ Icc 0 T := (projIcc 0 T hT t).property
  have hb (x : E) : radialTrunc R x ∈ closedBall (0 : E) R := by
    simpa [mem_closedBall, dist_zero_right] using norm_radialTrunc_le hr x
  have htr := lipschitzWith_radialTrunc (E := E) hr
  have hg (t) : LipschitzWith (K * 2) (g t) := by
    rw [← lipschitzOnWith_univ]
    exact (hl _ (ht t)).comp htr.lipschitzOnWith (fun x _ ↦ hb x)
  have hgc : Continuous g.uncurry := by
    have hτ : Continuous τ := continuous_subtype_val.comp continuous_projIcc
    exact hc.comp_continuous ((hτ.comp continuous_fst).prodMk
      (htr.continuous.comp continuous_snd)) (fun p ↦ ⟨ht _, hb _⟩)
  have hz : ContinuousOn (fun t ↦ f t (radialTrunc R 0)) (Icc 0 T) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht ↦ ⟨ht, hb _⟩)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  obtain ⟨Φ, hΦ⟩ := global_existence hg (fun t ↦ hC _ (ht t)) hgc
  let x := Φ 0 x₀
  obtain ⟨hd, hx⟩ := hΦ 0 x₀
  have hd' (t) (ht : t ∈ Icc 0 T) (hr : ‖x t‖ ≤ R) : HasDerivAt x (f t (x t)) t := by
    have he : g t (x t) = f t (x t) := by simp [g, τ, projIcc_of_mem hT ht, radialTrunc_eq_self hr]
    rw [← he]
    exact hd t
  have hxc : ContinuousOn x (Icc 0 T) := fun t _ ↦ (hd t).continuousAt.continuousWithinAt
  have hf := h.confined hi hx hxc hd'
  refine ⟨x, hx, hf, fun t ht ↦ hd' t ht (hf t ht), ?_⟩
  intro y hy dy
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht ↦ (dy t ht).continuousAt.continuousWithinAt
  have hfy := h.confined hi hy hyc (fun t ht _ ↦ dy t ht)
  exact IsIntegralCurveOn.eqOn_Icc_right (s := fun _ ↦ closedBall 0 R)
    (fun t h ↦ hl t (Ico_subset_Icc_self h)) hyc
    (fun t h ↦ (dy t (Ico_subset_Icc_self h)).hasDerivWithinAt)
    (fun t h ↦ by simpa using hfy t (Ico_subset_Icc_self h)) hxc
    (fun t h ↦ (hd' t (Ico_subset_Icc_self h) (hf t (Ico_subset_Icc_self h))).hasDerivWithinAt)
    (fun t h ↦ by simpa using hf t (Ico_subset_Icc_self h)) (hy.trans hx.symm)

end ODE

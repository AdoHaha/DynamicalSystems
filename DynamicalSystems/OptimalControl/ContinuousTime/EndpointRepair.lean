/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import FixedPointTheorems.brouwer
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Robust endpoint repair for continuous approximations to a differentiable family. -/

open Set Filter ContinuousLinearMap
open scoped Topology

namespace OptimalControl

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous endpoint map with residual at most the radius in inverse coordinates attains
its target on the ball. The residual is measured from the identity on the parameter space. -/
theorem exists_endpoint_eq_of_closedBall_residual (L : V ≃L[ℝ] E)
    {G : V → E} {target : E} {r : ℝ} (hr : 0 ≤ r)
    (hG : ContinuousOn G (Metric.closedBall (0 : V) r))
    (hres : ∀ x ∈ Metric.closedBall (0 : V) r, ‖x - L.symm (G x - target)‖ ≤ r) :
    ∃ x ∈ Metric.closedBall (0 : V) r, G x = target := by
  let B := Metric.closedBall (0 : V) r
  let φ (x : V) := x - L.symm (G x - target)
  have hφ : ContinuousOn φ B :=
    continuous_id.continuousOn.sub (L.symm.continuous.comp_continuousOn
      (hG.sub continuous_const.continuousOn))
  have hmem : MapsTo φ B B := by
    intro x hx
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hres x hx)
  let ψ : C(B, B) := ⟨fun x ↦ ⟨φ x, hmem x.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp hφ).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point B (convex_closedBall 0 r)
    (isCompact_closedBall _ _) ⟨0, Metric.mem_closedBall_self hr⟩ ψ
  have he : (x : V) - L.symm (G x - target) = (x : V) := congrArg Subtype.val hx
  have hzero : L.symm (G x - target) = 0 := sub_eq_self.mp he
  refine ⟨x, x.2, sub_eq_zero.mp (L.symm.injective ?_)⟩
  simpa only [map_zero] using hzero

/-- Around a nominal endpoint with invertible derivative, every sufficiently small parameter
ball admits an exact-target correction for continuous approximations. The normalized uniform
error may be as large as half the radius. The approximate endpoint only needs to be continuous
on the ball. -/
theorem exists_endpoint_repair_radius (L : V ≃L[ℝ] E) {F : V → E} {target : E}
    (hF0 : F 0 = target) (hF : HasFDerivAt F L.toContinuousLinearMap 0) :
    ∃ δ > 0, ∀ {r : ℝ}, 0 < r → r ≤ δ → ∀ {G : V → E},
      ContinuousOn G (Metric.closedBall (0 : V) r) →
      (∀ x ∈ Metric.closedBall (0 : V) r, ‖L.symm (G x - F x)‖ ≤ r / 2) →
      ∃ x ∈ Metric.closedBall (0 : V) r, G x = target := by
  let f (x : V) := L.symm (F x - target)
  have h0 : f 0 = 0 := by simp [f, hF0]
  have hcomp : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ V := by
    ext x
    exact L.symm_apply_apply x
  have hf : HasFDerivAt f (ContinuousLinearMap.id ℝ V) 0 := by
    have hh := L.symm.toContinuousLinearMap.hasFDerivAt.comp 0 (hF.sub_const target)
    simpa only [f, Function.comp_def, ContinuousLinearEquiv.coe_coe, hcomp] using hh
  have hnear : ∀ᶠ x in 𝓝 (0 : V), ‖f x - x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    simpa only [h0, sub_zero, id_apply] using hf.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨ε / 2, half_pos hε, fun {r} hr hδ {G} hG hclose ↦ ?_⟩
  apply exists_endpoint_eq_of_closedBall_residual L hr.le hG
  intro x hx
  have hxn : ‖x‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hxb : x ∈ Metric.ball (0 : V) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hxn.trans_lt (hδ.trans_lt (half_lt_self hε))
  have hlin : ‖x - f x‖ ≤ r / 2 := by
    rw [norm_sub_rev]
    exact (hsmall x hxb).trans (by linarith)
  have heq : x - L.symm (G x - target) = (x - f x) - L.symm (G x - F x) := by
    simp only [f, map_sub]
    abel
  rw [heq]
  exact (norm_sub_le _ _).trans (by linarith [hclose x hx])

/-- A uniform error bound in endpoint coordinates also gives an exact repair. The tolerance
is strictly positive for every sufficiently small positive radius. -/
theorem exists_endpoint_repair_radius_of_uniform_error (L : V ≃L[ℝ] E)
    {F : V → E} {target : E} (hF0 : F 0 = target)
    (hF : HasFDerivAt F L.toContinuousLinearMap 0) :
    ∃ δ > 0, ∀ {r : ℝ}, 0 < r → r ≤ δ → ∀ {G : V → E},
      ContinuousOn G (Metric.closedBall (0 : V) r) →
      (∀ x ∈ Metric.closedBall (0 : V) r,
        ‖G x - F x‖ ≤ (r / 2) / (‖L.symm.toContinuousLinearMap‖ + 1)) →
      ∃ x ∈ Metric.closedBall (0 : V) r, G x = target := by
  obtain ⟨δ, hδ, hrepair⟩ := exists_endpoint_repair_radius L hF0 hF
  refine ⟨δ, hδ, fun {r} hr hrδ {G} hG hclose ↦ hrepair hr hrδ hG (fun x hx ↦ ?_)⟩
  have hpositive : 0 < ‖L.symm.toContinuousLinearMap‖ + 1 := by positivity
  calc
    ‖L.symm (G x - F x)‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖G x - F x‖ :=
      L.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ (‖L.symm.toContinuousLinearMap‖ + 1) * ‖G x - F x‖ := by gcongr; linarith
    _ ≤ r / 2 := by
      rw [mul_comm]
      exact (le_div_iff₀ hpositive).mp (hclose x hx)

end OptimalControl

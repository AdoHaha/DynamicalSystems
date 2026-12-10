/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiable readouts of continuous paths

Joint continuity of the pointwise derivative gives a uniform neighborhood
over a compact readout index. The resulting readout of an entire continuous
path is strictly Fréchet differentiable in the sup norm.
-/

public section

open Set Filter Asymptotics
open scoped Topology

namespace DynamicalSystems

variable {T Ω E F : Type*}
  [TopologicalSpace T] [CompactSpace T] [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluate a continuous path at each readout index and apply its readout. -/
@[expose] def pathReadout (κ : C(Ω, T)) (g : Ω × E → F) (hg : Continuous g)
    (γ : C(T, E)) : C(Ω, F) :=
  ⟨fun ω ↦ g (ω, γ (κ ω)), hg.comp (continuous_id.prodMk (γ.continuous.comp κ.continuous))⟩

omit [CompactSpace T] [CompactSpace Ω] [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp] theorem pathReadout_apply (κ : C(Ω, T)) (g : Ω × E → F) (hg : Continuous g)
    (γ : C(T, E)) (ω : Ω) : pathReadout κ g hg γ ω = g (ω, γ (κ ω)) := rfl

/-- Apply the differential of each pointwise readout to the path perturbation. -/
noncomputable def pathReadoutDerivative (κ : C(Ω, T)) (Dg : Ω × E → E →L[ℝ] F)
    (hDg : Continuous Dg) (γ : C(T, E)) : C(T, E) →L[ℝ] C(Ω, F) := by
  let D := pathReadout κ Dg hDg γ
  let L : C(T, E) →ₗ[ℝ] C(Ω, F) :=
    { toFun := fun v ↦ ⟨fun ω ↦ D ω (v (κ ω)),
        D.continuous.clm_apply (v.continuous.comp κ.continuous)⟩
      map_add' := fun v w ↦ ContinuousMap.ext fun ω ↦ (D ω).map_add _ _
      map_smul' := fun c v ↦ ContinuousMap.ext fun ω ↦ (D ω).map_smul _ _ }
  apply L.mkContinuous ‖D‖
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro ω
  exact ((D ω).le_opNorm _).trans (mul_le_mul
    (ContinuousMap.norm_coe_le_norm D ω) (ContinuousMap.norm_coe_le_norm v _)
    (norm_nonneg _) (norm_nonneg _))

@[simp] theorem pathReadoutDerivative_apply (κ : C(Ω, T)) (Dg : Ω × E → E →L[ℝ] F)
    (hDg : Continuous Dg) (γ v : C(T, E)) (ω : Ω) :
    pathReadoutDerivative κ Dg hDg γ v ω = Dg (ω, γ (κ ω)) (v (κ ω)) := by
  rfl

/-- Pointwise differentiability with a jointly continuous derivative gives a
strict Fréchet derivative of the continuous-path readout in the sup norm. -/
theorem hasStrictFDerivAt_pathReadout (κ : C(Ω, T)) (g : Ω × E → F)
    (Dg : Ω × E → E →L[ℝ] F) (hg : Continuous g) (hDg : Continuous Dg)
    (hd : ∀ ω x, HasFDerivAt (fun y ↦ g (ω, y)) (Dg (ω, x)) x)
    (γ : C(T, E)) :
    HasStrictFDerivAt (pathReadout κ g hg) (pathReadoutDerivative κ Dg hDg γ) γ := by
  let x₀ (ω : Ω) := γ (κ ω)
  have hc : Continuous x₀ := γ.continuous.comp κ.continuous
  rw [hasStrictFDerivAt_iff_isLittleO]
  apply isLittleO_iff.2
  intro ε hε
  let H (z : E × Ω) := ‖Dg (z.2, x₀ z.2 + z.1) - Dg (z.2, x₀ z.2)‖
  have hH : Continuous H :=
    ((hDg.comp (continuous_snd.prodMk ((hc.comp continuous_snd).add continuous_fst))).sub
      (hDg.comp (continuous_snd.prodMk (hc.comp continuous_snd)))).norm
  have hloc : ∀ ω ∈ (univ : Set Ω), ∀ᶠ z : E × Ω in 𝓝 (0, ω), H z < ε := by
    intro ω _
    have hz : H (0, ω) = 0 := by simp [H]
    exact hH.continuousAt.eventually_lt continuousAt_const (by rw [hz]; exact hε)
  have huni : ∀ᶠ v : E in 𝓝 0, ∀ ω ∈ (univ : Set Ω), H (v, ω) < ε :=
    isCompact_univ.eventually_forall_of_forall_eventually hloc
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 huni
  have hnear (ω : Ω) (x : E) (hx : x ∈ Metric.ball (x₀ ω) δ) :
      ‖Dg (ω, x) - Dg (ω, x₀ ω)‖ ≤ ε := by
    have hh : x - x₀ ω ∈ Metric.ball (0 : E) δ := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hx
    have hh' := hδb hh ω (mem_univ _)
    simpa [H, add_sub_cancel] using hh'.le
  have hboth : ∀ᶠ p : C(T, E) × C(T, E) in 𝓝 (γ, γ),
      p.1 ∈ Metric.ball γ δ ∧ p.2 ∈ Metric.ball γ δ :=
    ((continuous_fst.tendsto (γ, γ)).eventually (Metric.ball_mem_nhds γ hδ)).and
      ((continuous_snd.tendsto (γ, γ)).eventually (Metric.ball_mem_nhds γ hδ))
  filter_upwards [hboth] with p hp
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro ω
  let A := Dg (ω, x₀ ω)
  have hb (v : C(T, E)) (hv : v ∈ Metric.ball γ δ) :
      v (κ ω) ∈ Metric.ball (x₀ ω) δ := by
    exact (by simpa only [x₀, dist_eq_norm, ContinuousMap.sub_apply] using
      (ContinuousMap.norm_coe_le_norm (v - γ) (κ ω)) :
        dist (v (κ ω)) (x₀ ω) ≤ dist v γ).trans_lt hv
  have hr := (convex_ball (x₀ ω) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun x ↦ g (ω, x)) (f' := fun x ↦ Dg (ω, x)) (φ := A)
    (fun x _ ↦ (hd ω x).hasFDerivWithinAt) (hnear ω) (hb _ hp.2) (hb _ hp.1)
  simp only [ContinuousMap.sub_apply, pathReadout_apply, pathReadoutDerivative_apply]
  exact hr.trans (mul_le_mul_of_nonneg_left
    (by simpa only [ContinuousMap.sub_apply] using
      (ContinuousMap.norm_coe_le_norm (p.1 - p.2) (κ ω))) hε.le)

end DynamicalSystems

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CompactRelaxedPathConstraintPMP

open Set Filter MeasureTheory ProbabilityTheory DynamicalSystems OptimalControl ContinuousLinearMap
open scoped Topology Interval

namespace CompactRelaxedPathConstraintRegression

private abbrev Time := ControlTime 1
private abbrev U := Icc (-1 : ℝ) 1
private abbrev Ω := PUnit.{1}
private theorem hT : (0 : ℝ) < 1 := one_pos
private def finish : Time := timeEnd 1 hT.le
private noncomputable def F (_ : ℝ) (u : U) : ℝ := (u : ℝ) ^ 2
private noncomputable def γ : C(Time, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
private noncomputable def κ : C(Ω, Time) := ⟨fun _ ↦ finish, continuous_const⟩
private noncomputable def pure (u : U) : RelaxedControl Time U (horizonProbability 1 hT) :=
  RelaxedControl.ofMarkovKernel (horizonProbability 1 hT)
    (Kernel.deterministic (fun _ ↦ u) measurable_const)
private def u₀ : U := ⟨0, by norm_num⟩
private def u₁ : U := ⟨1, by norm_num⟩

private instance : Nonempty U := ⟨u₀⟩

private theorem hF : Continuous (Function.uncurry F) :=
  (continuous_subtype_val.comp continuous_snd).pow 2

private theorem pure_average (u : U) (x : ℝ → ℝ) :
    ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), relaxedPathField hT F (pure u) s (x s) = (u : ℝ)^2 := by
  have ht := ae_horizonProbability_clamp hT (RelaxedControl.kernel_ofMarkovKernel_ae
    (horizonProbability 1 hT) (Kernel.deterministic (fun _ : Time ↦ u) measurable_const))
  filter_upwards [ht] with s hs
  simp [relaxedPathField, pure, hs, Kernel.deterministic_apply, F]

private theorem htraj : IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero 1 hT.le))
    (BoundedContinuousFunction.mkOfCompact γ) (pure u₁) := by
  apply (isRelaxedTrajectory_iff_caratheodory hT hF _ γ _).mpr
  intro t ht
  change γ (projIcc 0 1 hT.le t) = 0 +
    ∫ s in 0..t, relaxedPathField hT F (pure u₁) s (γ (projIcc 0 1 hT.le s))
  rw [show (γ (projIcc 0 1 hT.le t)) = t from congrArg Subtype.val (projIcc_of_mem hT.le ht)]
  have he : (∫ s in 0..t, relaxedPathField hT F (pure u₁) s (γ (projIcc 0 1 hT.le s))) =
      ∫ _ in 0..t, (1 : ℝ) := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc le_rfl ht.2))
      (pure_average u₁ (fun s ↦ γ (projIcc 0 1 hT.le s)))] with s hs
    simpa [u₁] using hs
  change t = 0 + ∫ s in 0..t, relaxedPathField hT F (pure u₁) s (γ (projIcc 0 1 hT.le s))
  rw [he]
  simp

/-- Maximizing terminal position with dynamics `x' = u²` and active terminal
readout `x(1) ≤ 1` produces a normal compact-control Hamiltonian minimum. -/
theorem optimum_has_compact_actionPMP :
    ∃ (α : ℝ) (μ : Measure Ω) (p : ℝ → ℝ →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧
      IsPathMeasureAdjoint Ω 1 hT.le κ (fun _ ↦ 1) μ (fun _ ↦ 0) (α • (-1)) p ∧
      ∀ᵐ t ∂(horizonProbability 1 hT).toMeasure, ∀ u,
        (∫ v, p t (((v : U) : ℝ) ^ 2) ∂(pure u₁).kernel t) ≤ p t (((u : U) : ℝ) ^ 2) := by
  let g (z : Ω × ℝ) : ℝ := z.2 - 1
  let Dg (_ : Ω × ℝ) : ℝ →L[ℝ] ℝ := 1
  let J (x : ℝ) : ℝ := -x
  have hg : Continuous g := continuous_snd.sub continuous_const
  have hgd (q : Ω) (x : ℝ) : HasFDerivAt (fun y ↦ g (q, y)) (Dg (q, x)) x :=
    (1 : ℝ →L[ℝ] ℝ).hasFDerivAt.sub_const 1
  have hJ : HasFDerivAt J (-1 : ℝ →L[ℝ] ℝ) (γ finish) :=
    (1 : ℝ →L[ℝ] ℝ).hasFDerivAt.neg
  have hfeas (q : Ω) : g (q, γ (κ q)) ≤ 0 := by change 1 - 1 ≤ 0; norm_num
  have hopt : ∀ᶠ z : C(Time, ℝ) in 𝓝 γ, (∀ q, g (q, z (κ q)) ≤ 0) →
      (∃ σ, IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero 1 hT.le))
        (BoundedContinuousFunction.mkOfCompact z) σ) → J (γ finish) ≤ J (z finish) := by
    refine Eventually.of_forall fun z hz _ ↦ ?_
    have he : z finish - 1 ≤ 0 := hz PUnit.unit
    change -1 ≤ -z finish
    linarith
  let w : C(Time, ℝ) := ⟨fun t ↦ -(t : ℝ), continuous_subtype_val.neg⟩
  let proj := projIcc 0 1 hT.le
  have hw (t : Time) : w t = ∫ s in 0..(t : ℝ),
      relaxedPathField hT (fun _ _ ↦ (0 : ℝ →L[ℝ] ℝ)) (pure u₁) s (γ (proj s)) (w (proj s)) +
      (relaxedPathField hT F (pure u₀) s (γ (proj s)) -
        relaxedPathField hT F (pure u₁) s (γ (proj s))) := by
    have he : (∫ s in 0..(t : ℝ),
      relaxedPathField hT (fun _ _ ↦ (0 : ℝ →L[ℝ] ℝ)) (pure u₁) s (γ (proj s)) (w (proj s)) +
      (relaxedPathField hT F (pure u₀) s (γ (proj s)) -
        relaxedPathField hT F (pure u₁) s (γ (proj s)))) = ∫ _ in 0..(t : ℝ), (-1 : ℝ) := by
      rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1]
      apply integral_congr_ae
      have hm : volume.restrict (Ioc (0 : ℝ) (t : ℝ)) ≤ volume.restrict (Ioc 0 1) :=
        Measure.restrict_mono_set volume (Ioc_subset_Ioc le_rfl t.2.2)
      filter_upwards [ae_mono hm (pure_average u₀ (fun s ↦ γ (proj s))),
        ae_mono hm (pure_average u₁ (fun s ↦ γ (proj s)))] with s hzero hone
      simp [relaxedPathField, u₀, u₁] at hzero hone ⊢
      linarith
    rw [he]
    simp [w]
  have hwin (q : Ω) : g (q, γ (κ q)) = 0 → Dg (q, γ (κ q)) (w (κ q)) < 0 := by
    intro _
    change -1 < 0
    norm_num
  obtain ⟨α, μ, p, hα, hμ, _, _, hp, hmin⟩ :=
    exists_normal_compactRelaxedPathConstraintPMP (U := U) hT hF continuous_const
      (fun x u ↦ hasFDerivAt_const ((u : ℝ)^2) x) γ (pure u₁) htraj κ g hg Dg continuous_const
      hgd J (-1) hJ hfeas hopt ⟨pure u₀, w, hw, hwin⟩
  have hzero : (fun s ↦ relaxedPathField hT (fun _ _ ↦ (0 : ℝ →L[ℝ] ℝ))
      (pure u₁) s (γ (proj s))) = (fun _ ↦ 0) := by
    funext s
    simp [relaxedPathField]
  rw [hzero] at hp
  exact ⟨α, μ, p, hα, hμ, hp, hmin⟩

#print axioms optimum_has_compact_actionPMP
#print axioms exists_normal_compactRelaxedPathConstraintPMP

end CompactRelaxedPathConstraintRegression

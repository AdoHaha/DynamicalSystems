/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.UnconstrainedMaximumPrinciple

/-!
# Nonlinear relaxed minimum with an active state multiplier

The reference state and control are zero for the dynamics `x' = x² + u`.
The running cost rewards larger states only where the state obstacle is zero.
The state constraint is slack near both endpoints. The actual relaxed minimum
satisfies the bounded-state maximum principle, and a vanishing state multiplier
would contradict the adjoint law and minimization over the control interval.
-/


open Set MeasureTheory Filter ProbabilityTheory OptimalControl
open scoped Interval Topology

namespace OptimalControl.BoundedState.ActiveObstacleExample

noncomputable def weight (t : ℝ) : ℝ := max 0 (min (t - 1 / 4) (3 / 4 - t))

noncomputable def clearance (t : ℝ) : ℝ := min 1 (max 0 (1 / 4 - t) + max 0 (t - 3 / 4))

theorem weight_continuous : Continuous weight := by unfold weight; fun_prop

theorem clearance_continuous : Continuous clearance := by unfold clearance; fun_prop

theorem clearance_nonneg (t : ℝ) : 0 ≤ clearance t := by unfold clearance; positivity

theorem clearance_eq_zero_of_weight_pos {t : ℝ} (h : 0 < weight t) : clearance t = 0 := by
  have ht := lt_max_iff.mp h
  rcases ht with ht | ht
  · exact (lt_irrefl _ ht).elim
  · obtain ⟨hl, hr⟩ := lt_min_iff.mp ht
    rw [clearance, max_eq_left (show 1 / 4 - t ≤ 0 by linarith),
      max_eq_left (show t - 3 / 4 ≤ 0 by linarith), add_zero, min_eq_right zero_le_one]

noncomputable def constraint (t x : ℝ) : ℝ := x - clearance t

noncomputable def problem : Problem ℝ ℝ ℝ where
  horizon := 1
  horizon_pos := zero_lt_one
  initial := 0
  controlSet := Icc (-1) 1
  controlSet_compact := isCompact_Icc
  controlSet_convex := convex_Icc _ _
  controlSet_nonempty := ⟨0, by norm_num⟩
  dynamics := fun _ x u ↦ x ^ 2 + u
  dynamics_continuous :=
    (continuous_snd.comp continuous_fst |>.pow 2).add continuous_snd
  runningCost := fun t x _ ↦ -(weight t * x)
  runningCost_continuous :=
    ((weight_continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
      (continuous_snd.comp continuous_fst)).neg
  endpointConstraint := fun _ y ↦ y
  stateConstraint := fun t x ↦ constraint t x
  stateConstraint_continuous :=
    continuous_snd.sub (clearance_continuous.comp (continuous_subtype_val.comp continuous_fst))

noncomputable def smoothData : problem.SmoothData where
  dynamicsDerivative := fun _ x _ ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ
  dynamics_hasFDerivAt := by
    intro t u x
    have h : HasDerivAt (fun y : ℝ => y ^ 2 + u) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).add_const u
    have hm : ContinuousLinearMap.toSpanSingleton ℝ (2 * x) =
        (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro z
      simp [mul_comm]
    rw [← hm]
    exact h.hasFDerivAt
  runningDerivative := fun t _ ↦ (-weight t) • ContinuousLinearMap.fst ℝ ℝ ℝ
  running_hasFDerivAt := by
    intro t a
    have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := a)).const_smul (-weight t)
    convert h using 1
    funext z
    change -(weight t * z.1) = -weight t * z.1
    rw [neg_mul]
  endpointDerivative₁ := fun _ _ ↦ 0
  endpointDerivative₂ := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  endpoint_hasFDerivAt := by
    intro x y
    simpa [problem] using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (x, y))
  stateConstraintDerivative := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  stateConstraint_hasFDerivAt := by
    intro t x
    simpa only [problem, constraint, id_eq] using (hasFDerivAt_id x).sub_const (clearance t)

theorem derivatives_continuous : problem.DerivativeContinuity smoothData where
  continuous_dynamicsDerivative := by
    change Continuous (fun z : (problem.Time × ℝ) × ℝ =>
      (2 * z.1.2) • ContinuousLinearMap.id ℝ ℝ)
    fun_prop
  continuous_runningDerivative := by
    change Continuous (fun z : (problem.Time × ℝ) × ℝ =>
      (-weight z.1.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)
    exact ((weight_continuous.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst))).neg).smul continuous_const

noncomputable def reference : VelocityTrajectory problem where
  initial := 0
  velocity := 0
  velocity_intervalIntegrable := by
    change IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 problem.horizon
    exact intervalIntegrable_const
  velocity_sq_integrable := by simp

@[simp] theorem reference_value (t : ℝ) : reference.value t = 0 := by
  simp [reference, VelocityTrajectory.value]

noncomputable def zeroControl : problem.Control := ⟨0, by change (0 : ℝ) ∈ Icc (-1) 1; norm_num⟩

noncomputable def referenceControl : problem.Relaxed :=
  RelaxedControl.ofControl (horizonProbability problem.horizon problem.horizon_pos)
    (fun _ ↦ zeroControl) measurable_const

theorem reference_path_eq (t : problem.Time) : toBoundedPath reference t = 0 := by
  simp [toBoundedPath_apply]

theorem reference_minimum : problem.IsRelaxedMinimum (toBoundedPath reference) referenceControl := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t
    rw [reference_path_eq]
    let field : problem.Time × problem.Control → ℝ :=
      fun z ↦ problem.dynamics z.1 (toBoundedPath reference z.1) (z.2 : ℝ)
    have hfield : Continuous field := by
      change Continuous (fun z : problem.Time × problem.Control => (toBoundedPath reference z.1)^2 +
        (z.2 : ℝ))
      simp only [reference_path_eq, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
      exact continuous_subtype_val.comp continuous_snd
    change 0 = problem.initial + problem.horizon •
      ∫ z in (Ioc (timeZero problem.horizon problem.horizon_pos.le) t) ×ˢ univ,
        field z ∂referenceControl.measure
    rw [referenceControl, RelaxedControl.setIntegral_ofControl _ _ _ measurableSet_Ioc field
      hfield.stronglyMeasurable.aestronglyMeasurable]
    have hz (t : problem.Time) : field (t, zeroControl) = 0 := by
      rw [show field (t, zeroControl) = problem.dynamics t (toBoundedPath reference t) zeroControl
        from rfl, reference_path_eq]
      change (0 : ℝ) ^ 2 + 0 = 0
      norm_num
    simp only [hz, integral_zero, smul_zero, add_zero]
    rfl
  · change toBoundedPath reference _ = 0
    exact reference_path_eq _
  · intro t
    rw [reference_path_eq]
    exact sub_nonpos.mpr (clearance_nonneg t)
  · intro x ρ hx
    have hre : problem.relaxedCost (toBoundedPath reference) referenceControl = 0 := by
      change (∫ z : problem.Time × problem.Control, -(weight z.1 * (toBoundedPath reference) z.1)
        ∂referenceControl.measure) = 0
      simp
    rw [hre]
    apply integral_nonneg
    intro z
    have hfeas : x z.1 - clearance z.1 ≤ 0 := hx.2.2 z.1
    change 0 ≤ -(weight z.1 * x z.1)
    have hw : 0 ≤ weight z.1 := le_max_left _ _
    rcases hw.eq_or_lt with he | hp
    · simp [← he]
    · have hcl := clearance_eq_zero_of_weight_pos hp
      rw [hcl, sub_zero] at hfeas
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hw hfeas)

theorem constraint_continuous : Continuous fun p : ℝ × ℝ ↦ constraint p.1 p.2 :=
  continuous_snd.sub (clearance_continuous.comp continuous_fst)

theorem constraint_regular :
    StateConstraintRegularity constraint (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) where
  hasFDerivAt t x := by
    change HasFDerivAt (fun y : ℝ => y - clearance t) (ContinuousLinearMap.id ℝ ℝ) x
    exact (hasFDerivAt_id x).sub_const (clearance t)
  measurable_G := constraint_continuous.measurable
  measurable_Gx := measurable_const
  bounded R := by
    refine ⟨max R 0 + 1 + ‖ContinuousLinearMap.id ℝ ℝ‖, by positivity, ?_⟩
    intro t y hy
    have hc : ‖clearance t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (clearance_nonneg t)]
      exact min_le_left _ _
    have ht := norm_sub_le y (clearance t)
    constructor
    · change ‖y - clearance t‖ ≤ _
      linarith [hy.trans (le_max_left R 0), norm_nonneg (ContinuousLinearMap.id ℝ ℝ)]
    · have hR : 0 ≤ max R 0 := le_max_right _ _
      linarith

theorem gradient_regular :
    StateGradientRegularity (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) (fun _ _ ↦ 0) where
  hasFDerivAt t x := hasFDerivAt_const (ContinuousLinearMap.id ℝ ℝ) (t, x)
  measurable := measurable_const
  bounded _ := by
    refine ⟨0, le_rfl, ?_⟩
    intro t y hy
    change ‖(0 : (ℝ × ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ))‖ ≤ 0
    exact ContinuousLinearMap.opNorm_le_bound _ le_rfl (fun z => by simp)

theorem reference_collar : ∃ δ : ℝ, 0 < δ ∧ δ < problem.horizon ∧
    ∀ t ∈ Icc (0 : ℝ) problem.horizon,
      (t < δ ∨ problem.horizon - δ < t) → constraint t (reference.value t) < 0 := by
  refine ⟨1 / 4, by norm_num, by change 1 / 4 < (1 : ℝ); norm_num, ?_⟩
  intro t ht hs
  rw [reference_value, constraint, zero_sub, neg_lt_zero]
  unfold clearance
  apply lt_min zero_lt_one
  rcases hs with hl | hr
  · have hl' : 0 < 1 / 4 - t := by linarith
    have h := le_max_right 0 (1 / 4 - t)
    have h2 := le_max_left 0 (t - 3 / 4)
    linarith
  · change 1 - 1 / 4 < t at hr
    have hr' : 0 < t - 3 / 4 := by linarith
    have h := le_max_right 0 (t - 3 / 4)
    have h2 := le_max_left 0 (1 / 4 - t)
    linarith

theorem weight_integral_pos : (0 : ℝ) < ∫ t in (0 : ℝ)..1, weight t := by
  apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t ↦ le_max_left 0 (min (t - 1 / 4) (3 / 4 - t)))
    (weight_continuous.intervalIntegrable 0 1)).2
  refine ⟨zero_lt_one, ?_⟩
  have hsub : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Function.support weight ∩ Ioc 0 1 := by
    intro t ht
    have hw : 0 < weight t := lt_max_iff.mpr (Or.inr (lt_min
      (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)))
    exact ⟨Function.mem_support.mpr hw.ne',
      ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hmeasure : 0 < volume (Ioo (1 / 4 : ℝ) (3 / 4)) := by
    rw [Real.volume_Ioo]
    norm_num
  exact hmeasure.trans_le (measure_mono hsub)

theorem runningCovector (r : ℝ) :
    problem.averagedRunningCovector smoothData referenceControl r 0 =
      (-weight (projIcc 0 problem.horizon problem.horizon_pos.le r : ℝ)) •
        ContinuousLinearMap.id ℝ ℝ := by
  unfold Problem.averagedRunningCovector
  have h (u : problem.Control) :
      (smoothData.runningDerivative (projIcc 0 problem.horizon problem.horizon_pos.le r)
        (0, (u : ℝ))).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) =
      (-weight (projIcc 0 problem.horizon problem.horizon_pos.le r : ℝ)) •
        ContinuousLinearMap.id ℝ ℝ := by
    rfl
  simp only [h, integral_const, probReal_univ, one_smul]
  change ((1 : ℝ)⁻¹) • _ = _
  rw [inv_one, one_smul]

/-- The actual nonlinear relaxed minimum has the bounded-state maximum-principle witnesses,
with a strictly positive state multiplier somewhere on the horizon. -/
theorem reference_has_nonzero_state_multiplier :
    ∃ (Ψ : ℝ → ℝ →L[ℝ] ℝ) (Λ : ℝ → ℝ) (β : (ℝ →L[ℝ] ℝ) × (ℝ →L[ℝ] ℝ))
      (κ : ℝ), AntitoneOn Λ (Icc (0 : ℝ) 1) ∧
      eVariationOn Ψ (Icc (0 : ℝ) 1) ≠ ⊤ ∧
      AbsolutelyContinuousOnInterval Ψ 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Λ t) ∧ Λ 1 = 0 ∧ 0 ≤ κ ∧ κ ≤ 1 ∧
      ‖Ψ 1‖ + Λ 0 + ‖β‖ + κ = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ψ t = Ψ 0 + ∫ r in (0 : ℝ)..t,
        (κ • problem.averagedRunningCovector smoothData referenceControl r (reference.value r)
          - (ContinuousLinearMap.compL ℝ ℝ ℝ ℝ).flip
              (problem.averagedDynamicsDerivative smoothData referenceControl r (reference.value r))
            (Ψ r - Λ r • ContinuousLinearMap.id ℝ ℝ))) ∧
      Ψ 0 = Λ 0 • ContinuousLinearMap.id ℝ ℝ + Problem.tubeDl
        (fderiv ℝ (fun q : ℝ × ℝ ↦ problem.endpointConstraint q.1 q.2)
          (reference.value 0, reference.value 1)) β ∧
      Ψ 1 = -Problem.tubeDr
        (fderiv ℝ (fun q : ℝ × ℝ ↦ problem.endpointConstraint q.1 q.2)
          (reference.value 0, reference.value 1)) β ∧
      (∀ᵐ t ∂(horizonProbability problem.horizon problem.horizon_pos).toMeasure,
        ∀ v : problem.Control,
        ∫ u : problem.Control,
          (κ * problem.horizon⁻¹ * problem.runningCost t (reference.value t) (u : ℝ)
            - (Ψ t - Λ t • ContinuousLinearMap.id ℝ ℝ)
              (problem.dynamics t (reference.value t) (u : ℝ))) ∂referenceControl.kernel t
        ≤ κ * problem.horizon⁻¹ * problem.runningCost t (reference.value t) (v : ℝ)
          - (Ψ t - Λ t • ContinuousLinearMap.id ℝ ℝ)
            (problem.dynamics t (reference.value t) (v : ℝ))) ∧
      (∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Icc (0 : ℝ) δ, Λ t = Λ 0) ∧
        ∀ t ∈ Icc (1 - δ) (1 : ℝ), Λ t = 0) ∧
      rightMultiplier 1 Λ 0 = Λ 0 ∧
      (∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        (∀ r ∈ Icc a b, constraint r (reference.value r) < 0) →
        ∀ t ∈ Icc a b, Λ t = Λ a) ∧
      ¬ ((∀ t ∈ Icc (0 : ℝ) 1, Ψ t = 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, Λ t = 0) ∧ κ = 0) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, 0 < Λ t := by
  have hrank : Function.Surjective ((fderiv ℝ
      (fun p : ℝ × ℝ ↦ problem.endpointConstraint p.1 p.2)
      (reference.value 0, reference.value problem.horizon)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℝ)) := by
    have hs : fderiv ℝ (fun p : ℝ × ℝ ↦ problem.endpointConstraint p.1 p.2)
        (reference.value 0, reference.value problem.horizon) =
        ContinuousLinearMap.snd ℝ ℝ ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
    rw [hs, ContinuousLinearMap.snd_comp_inr]
    exact Function.surjective_id
  have hND : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      ∀ (γ : VelocityTrajectory problem) (ρ : problem.Relaxed),
        InVelocityControlTube problem reference referenceControl ε γ ρ →
        ∀ t ∈ Icc (0 : ℝ) problem.horizon, (ContinuousLinearMap.id ℝ ℝ) ≠ 0 := by
    refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ hn ↦ ?_⟩
    have he := DFunLike.congr_fun hn (1 : ℝ)
    norm_num at he
  obtain ⟨Ψ, Λ, β, κ, hanti, hBV, hac, hnonneg, hterminal, hκ, hκle, hnorm, hadjoint, hinit,
    hterm, hminimum, hΛcollar, hright, hcomp, hnontrivial⟩ :=
    exists_boundedStateMaximumPrinciple problem smoothData derivatives_continuous
      constraint_continuous (fun _ _ ↦ rfl) constraint_regular gradient_regular
      (fun _ ↦ continuous_const) isStatePenaltyProfile_smoothHinge statePenaltyProfile_smoothHinge
      continuous_snd contDiff_snd reference referenceControl reference_minimum measurable_const
      reference_collar hND hrank
  have hadjoint' := hadjoint
  simp only [zero_apply, smul_zero, add_zero] at hadjoint'
  refine ⟨Ψ, Λ, β, κ, hanti, hBV, hac, hnonneg, hterminal, hκ, hκle, hnorm, hadjoint', hinit,
    hterm, hminimum, hΛcollar, hright, hcomp, hnontrivial, ?_⟩
  by_contra! hΛ
  have hzero t (ht : t ∈ Icc (0 : ℝ) 1) : Λ t = 0 := le_antisymm (hΛ t ht) (hnonneg t ht)
  let plus : problem.Control := ⟨1, by change (1 : ℝ) ∈ Icc (-1) 1; norm_num⟩
  let minus : problem.Control := ⟨-1, by change (-1 : ℝ) ∈ Icc (-1) 1; norm_num⟩
  have hk : (fun t ↦ referenceControl.kernel t)
      =ᵐ[(horizonProbability problem.horizon problem.horizon_pos).toMeasure]
      fun _ ↦ Measure.dirac zeroControl :=
    RelaxedControl.kernel_ofControl_ae_dirac (fun _ ↦ zeroControl) measurable_const
  have hΨae : (fun t : problem.Time ↦ Ψ t)
      =ᵐ[(horizonProbability problem.horizon problem.horizon_pos).toMeasure] 0 := by
    filter_upwards [hminimum, hk] with t ht htK
    change referenceControl.kernel t = Measure.dirac zeroControl at htK
    have hv (v : problem.Control) : (0 : ℝ) ≤ -Ψ t (v : ℝ) := by
      have hm := ht v
      rw [htK, integral_dirac, reference_value, hzero t t.2] at hm
      change κ * problem.horizon⁻¹ * (-(weight t * 0)) -
          (Ψ t - 0 • ContinuousLinearMap.id ℝ ℝ) (0 ^ 2 + (zeroControl : ℝ)) ≤
        κ * problem.horizon⁻¹ * (-(weight t * 0)) -
          (Ψ t - 0 • ContinuousLinearMap.id ℝ ℝ) (0 ^ 2 + (v : ℝ)) at hm
      simpa [zeroControl] using hm
    have hp : (0 : ℝ) ≤ -Ψ t 1 := hv plus
    have hm : (0 : ℝ) ≤ -Ψ t (-1) := hv minus
    rw [map_neg, neg_neg] at hm
    have he : Ψ t 1 = 0 := le_antisymm (by linarith) hm
    change Ψ (t : ℝ) = 0
    apply ContinuousLinearMap.ext
    intro x
    change Ψ (t : ℝ) x = 0
    calc
      Ψ (t : ℝ) x = Ψ (t : ℝ) (x • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
      _ = 0 := by rw [map_smul, he, smul_zero]
  have hcont : Continuous fun t : problem.Time ↦ Ψ t := by
    apply ContinuousOn.comp_continuous hac.continuousOn continuous_subtype_val
    simp [uIcc_of_le problem.horizon_pos.le]
  have hΨ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Ψ t = 0 := by
    have he := Continuous.eq_zero_of_ae_eq_zero_horizonProbability problem.horizon_pos hcont hΨae
    exact congrFun he (⟨t, ht⟩ : problem.Time)
  have hκpos : 0 < κ := by
    refine lt_of_le_of_ne hκ ?_
    intro hκzero
    exact hnontrivial ⟨hΨ, hzero, hκzero.symm⟩
  have heq := hadjoint problem.horizon ⟨problem.horizon_pos.le, le_rfl⟩
  change Ψ 1 = Ψ 0 + _ at heq
  rw [hΨ 1 (by norm_num), hΨ 0 (by norm_num), zero_add] at heq
  simp only [zero_apply] at heq
  have hi :
      (∫ r in (0 : ℝ)..problem.horizon,
        κ • problem.averagedRunningCovector smoothData referenceControl r (reference.value r) -
          (ContinuousLinearMap.compL ℝ ℝ ℝ ℝ).flip
            (problem.averagedDynamicsDerivative smoothData referenceControl r (reference.value r))
            (Ψ r - Λ r • ContinuousLinearMap.id ℝ ℝ) + Λ r • (0 : ℝ →L[ℝ] ℝ)) =
      ∫ r in (0 : ℝ)..problem.horizon, (-κ * weight r) • ContinuousLinearMap.id ℝ ℝ := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le problem.horizon_pos.le] at hr
    dsimp only
    rw [hΨ r hr, hzero r hr, reference_value, runningCovector,
      projIcc_of_mem _ hr]
    simp [smul_smul]
    exact (neg_smul (κ * weight r) (ContinuousLinearMap.id ℝ ℝ)).symm
  rw [hi, intervalIntegral.integral_smul_const] at heq
  have hscalar := DFunLike.congr_fun heq (1 : ℝ)
  simp only [zero_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at hscalar
  change (0 : ℝ) = ∫ r in (0 : ℝ)..1, -κ * weight r at hscalar
  rw [intervalIntegral.integral_const_mul] at hscalar
  exact (mul_ne_zero (neg_ne_zero.mpr hκpos.ne') weight_integral_pos.ne') hscalar.symm

#print axioms reference_has_nonzero_state_multiplier

end OptimalControl.BoundedState.ActiveObstacleExample

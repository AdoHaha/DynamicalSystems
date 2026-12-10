/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.AutonomousStateConstraintSufficiency
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Sufficiency for smooth time-dependent state constraints

The total constraint rate includes the explicit time derivative. Adding
`Λ(t) ∂ₜG(t,x)` to the state-constrained Hamiltonian leaves the control
minimum unchanged and brings its spatial derivative into agreement with the
integrated costate. Along each competitor the full rate is the derivative
used in Stieltjes integration by parts.
-/

@[expose] public section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Interval Topology

namespace OptimalControl.BoundedState

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : Problem E V W}

/-- The explicit time derivative of a constraint specified jointly in time and state. -/
noncomputable def constraintTimeDerivative (G : ℝ × E → ℝ) (t : ℝ) (x : E) : ℝ :=
  fderiv ℝ G (t, x) (1, 0)

/-- The spatial covector of a constraint specified jointly in time and state. -/
noncomputable def constraintStateDerivative (G : ℝ × E → ℝ)
    (t : ℝ) (x : E) : E →L[ℝ] ℝ :=
  (fderiv ℝ G (t, x)).comp (inr ℝ ℝ E)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Applying the joint derivative to the actual time-state direction gives the
sum of the explicit time derivative and the spatial pairing. -/
theorem constraint_fderiv_apply_timeState (G : ℝ × E → ℝ) (t : ℝ) (x v : E) :
    fderiv ℝ G (t, x) (1, v) =
      constraintTimeDerivative G t x + constraintStateDerivative G t x v := by
  rw [show ((1 : ℝ), v) = ((1 : ℝ), (0 : E)) + (0, v) by simp]
  exact map_add _ _ _

omit [MeasurableSpace E] [BorelSpace E] in
/-- Chain rule and primitive identity for a continuously differentiable map
along the time-state path of a velocity trajectory. -/
theorem VelocityTrajectory.comp_timeState_eq_primitive
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (γ : VelocityTrajectory P) (G : ℝ × E → F) (hG : ContDiff ℝ 1 G) :
    IntervalIntegrable (fun r ↦ fderiv ℝ G (r, γ.value r) (1, γ.velocity r))
      volume 0 P.horizon ∧
      ∀ t ∈ Icc (0 : ℝ) P.horizon, G (t, γ.value t) =
        G (0, γ.value 0) + ∫ r in (0 : ℝ)..t, fderiv ℝ G (r, γ.value r) (1, γ.velocity r) := by
  have hT := P.horizon_pos.le
  let q (r : ℝ) := (r, γ.value r)
  have hq : ContinuousOn q (Icc 0 P.horizon) :=
    continuousOn_id.prodMk γ.continuousOn_value
  have hDq : ContinuousOn (fun r ↦ fderiv ℝ G (q r)) (Icc 0 P.horizon) :=
    (hG.continuous_fderiv (by norm_num)).comp_continuousOn hq
  have hk : IntervalIntegrable (fun r ↦ ((1 : ℝ), γ.velocity r)) volume 0 P.horizon := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (integrable_const (1 : ℝ)).prodMk
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 γ.velocity_intervalIntegrable)
  have hnorm := (@continuous_norm ((ℝ × E) →L[ℝ] F) inferInstance).comp_continuousOn hDq
  obtain ⟨M, hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hnorm
  have hM (r : ℝ) (hr : r ∈ Icc 0 P.horizon) : ‖fderiv ℝ G (q r)‖ ≤ M := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      using hM' r hr
  have hint : IntervalIntegrable
      (fun r ↦ fderiv ℝ G (q r) (1, γ.velocity r)) volume 0 P.horizon := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hk' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hk
    have hm : AEStronglyMeasurable (fun r ↦ fderiv ℝ G (q r))
        (volume.restrict (Ioc (0 : ℝ) P.horizon)) :=
      (hG.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable
        ((hq.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    have happ : AEStronglyMeasurable
        (fun r ↦ fderiv ℝ G (q r) (1, γ.velocity r))
        (volume.restrict (Ioc (0 : ℝ) P.horizon)) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (F := F)).continuous.comp_aestronglyMeasurable₂
        hm hk'.aestronglyMeasurable
    refine (hk'.norm.const_mul M).mono' happ ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun r hr ↦ (fderiv ℝ G (q r)).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (hM r (Ioc_subset_Icc_self hr)) (norm_nonneg _))
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  obtain ⟨C, hC⟩ := hG.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℝ × E) R) (isCompact_closedBall _ _)
  have hAC : AbsolutelyContinuousOnInterval (G ∘ q) 0 P.horizon := by
    refine absolutelyContinuousOnInterval_of_dist_le (K := (C : ℝ))
      γ.absolutelyContinuousOnInterval_arcParameter ?_
    intro x hx y hy
    rw [uIcc_of_le hT] at hx hy
    have hmem (t : ℝ) (ht : t ∈ Icc 0 P.horizon) : q t ∈ Metric.closedBall 0 R :=
      Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hR t ht)
    refine (hC.dist_le_mul _ (hmem x hx) _ (hmem y hy)).trans
      (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    rw [γ.dist_arcParameter hx hy, Prod.dist_eq, Real.dist_eq, dist_eq_norm (γ.value x)]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_trans (γ.norm_value_sub_le hx hy) (le_add_of_nonneg_left (abs_nonneg _)))
  have hder : ∀ᵐ r, r ∈ uIcc (0 : ℝ) P.horizon → HasDerivAt (G ∘ q)
      (fderiv ℝ G (q r) (1, γ.velocity r)) r := by
    have h := γ.ae_hasDerivAt_value
    rw [ae_restrict_iff' measurableSet_Icc] at h
    filter_upwards [h] with r hr hs
    rw [uIcc_of_le hT] at hs
    exact (hG.differentiable one_ne_zero (q r)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hr hs))
  exact ⟨hint, eq_add_integral_of_absolutelyContinuousOnInterval hT hint hAC hder⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The state constraint on any competitor is the primitive of its full
trajectory derivative. -/
theorem VelocityTrajectory.constraint_eq_primitive_of_timeDependent
    (γ : VelocityTrajectory P) (G : ℝ × E → ℝ) (hG : ContDiff ℝ 1 G) :
    IntervalIntegrable (fun r ↦ constraintTimeDerivative G r (γ.value r) +
      constraintStateDerivative G r (γ.value r) (γ.velocity r)) volume 0 P.horizon ∧
    ∀ t ∈ Icc (0 : ℝ) P.horizon, G (t, γ.value t) = G (0, γ.value 0) +
      ∫ r in (0 : ℝ)..t, constraintTimeDerivative G r (γ.value r) +
        constraintStateDerivative G r (γ.value r) (γ.velocity r) := by
  simpa only [constraint_fderiv_apply_timeState] using γ.comp_timeState_eq_primitive G hG

/-- The joint derivative of the state covector, represented by the appropriate
slice of the Hessian on time-state space. -/
noncomputable def constraintStateDerivativeDifferential (G : ℝ × E → ℝ)
    (t : ℝ) (x : E) : (ℝ × E) →L[ℝ] (E →L[ℝ] ℝ) :=
  ((compL ℝ E (ℝ × E) ℝ).flip (inr ℝ ℝ E)).comp (fderiv ℝ (fderiv ℝ G) (t, x))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The explicit Hessian slice is the derivative of the spatial covector. -/
theorem hasFDerivAt_constraintStateDerivative (G : ℝ × E → ℝ) (hG : ContDiff ℝ 2 G)
    (t : ℝ) (x : E) :
    HasFDerivAt (fun q : ℝ × E ↦ constraintStateDerivative G q.1 q.2)
      (constraintStateDerivativeDifferential G t x) (t, x) := by
  have hgrad : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  exact ((compL ℝ E (ℝ × E) ℝ).flip (inr ℝ ℝ E)).hasFDerivAt.comp (t, x)
    ((hgrad.differentiable one_ne_zero (t, x)).hasFDerivAt)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The corrected Hamiltonian uses the total rate along the vector field. -/
theorem stateConstraintRateHamiltonian_eq_fderiv (P : Problem E V W)
    (G : ℝ × E → ℝ) (a : ℝ) (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ)
    (t : P.Time) (z : E × V) :
    P.stateConstraintRateHamiltonian a Φ Λ (constraintTimeDerivative G)
      (constraintStateDerivative G) t z =
      a * P.runningCost t z.1 z.2 - Φ t (P.dynamics t z.1 z.2) +
        Λ t * fderiv ℝ G (t, z.1) (1, P.dynamics t z.1 z.2) := by
  rw [constraint_fderiv_apply_timeState]
  simp only [Problem.stateConstraintRateHamiltonian, Problem.stateConstrainedHamiltonian,
    sub_apply, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The corrected Hamiltonian inherits joint differentiability from the smooth
running cost, dynamics and time-dependent state constraint. -/
theorem differentiable_stateConstraintRateHamiltonian (P : Problem E V W)
    (D : P.SmoothData) (G : ℝ × E → ℝ) (hG : ContDiff ℝ 2 G)
    (a : ℝ) (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ)
    (t : P.Time) (hf : Differentiable ℝ (fun z : E × V ↦ P.dynamics t z.1 z.2)) :
    Differentiable ℝ (P.stateConstraintRateHamiltonian a Φ Λ (constraintTimeDerivative G)
      (constraintStateDerivative G) t) := by
  rw [funext (stateConstraintRateHamiltonian_eq_fderiv P G a Φ Λ t)]
  have hc : Differentiable ℝ (fun z : E × V ↦ P.runningCost t z.1 z.2) :=
    fun z ↦ (D.running_hasFDerivAt t z).differentiableAt
  have hgrad : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have htime : Differentiable ℝ (fun _ : E × V ↦ (t : ℝ)) := differentiable_const (t : ℝ)
  have hone : Differentiable ℝ (fun _ : E × V ↦ (1 : ℝ)) := differentiable_const 1
  have hg : Differentiable ℝ (fun z : E × V ↦ fderiv ℝ G (t, z.1)) :=
    (hgrad.differentiable one_ne_zero).comp (htime.prodMk differentiable_fst)
  exact ((hc.const_mul a).sub ((Φ t).differentiable.comp hf)).add
    ((hg.clm_apply (hone.prodMk hf)).const_mul (Λ t))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Symmetry of the joint Hessian puts the spatial derivative of the
Hamiltonian in the form of the time-dependent maximum-principle costate. -/
theorem stateConstraintRateHamiltonian_hasFDerivAt_state (P : Problem E V W)
    (D : P.SmoothData) (G : ℝ × E → ℝ) (hG : ContDiff ℝ 2 G)
    (a : ℝ) (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ) (t : P.Time) (x : E) (u : V) :
    HasFDerivAt (fun y ↦ P.stateConstraintRateHamiltonian a Φ Λ
      (constraintTimeDerivative G) (constraintStateDerivative G) t (y, u))
      (a • (D.runningDerivative t (x, u)).comp (inl ℝ E V)
        - (Φ t - Λ t • constraintStateDerivative G t x).comp (D.dynamicsDerivative t x u)
        + Λ t • constraintStateDerivativeDifferential G t x (1, P.dynamics t x u)) x := by
  have hgrad : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hdg := (hgrad.differentiable one_ne_zero ((t : ℝ), x)).hasFDerivAt
  have hinl : HasFDerivAt (fun y : E ↦ (y, u)) (inl ℝ E V) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ _)
  have hinr : HasFDerivAt (fun y : E ↦ ((t : ℝ), y)) (inr ℝ ℝ E) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id x)
  have hf := D.dynamics_hasFDerivAt t u x
  have hcost := ((D.running_hasFDerivAt t (x, u)).comp x hinl).const_smul a
  have hdir : HasFDerivAt (fun y : E ↦ ((1 : ℝ), P.dynamics t y u))
      ((inr ℝ ℝ E).comp (D.dynamicsDerivative t x u)) x := by
    convert (hasFDerivAt_const (1 : ℝ) x).prodMk hf using 1
    ext v <;> simp
  have h := (hcost.sub ((Φ t).hasFDerivAt.comp x hf)).add
    (((hdg.comp x hinr).clm_apply hdir).const_smul (Λ t))
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ G) (t, x) v w = fderiv ℝ (fderiv ℝ G) (t, x) w v :=
    second_derivative_symmetric
      (fun p ↦ (hG.differentiable (by norm_num) p).hasFDerivAt) hdg
  simp_rw [stateConstraintRateHamiltonian_eq_fderiv]
  convert h using 1
  · rfl
  · ext v
    simp only [constraintStateDerivative, constraintStateDerivativeDifferential, compL_apply,
      add_apply, sub_apply, smul_apply, comp_apply, flip_apply, inl_apply, inr_apply, smul_eq_mul,
      Function.comp_apply]
    rw [hs (0, v) (1, P.dynamics t x u)]
    ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The integrated state costate density uses the derivative of the state
normal in the actual time-state direction. -/
noncomputable def Problem.timeDependentStateCostateDensity (P : Problem E V W)
    (D : P.SmoothData) (G : ℝ × E → ℝ) (γ : VelocityTrajectory P) (ρ : P.Relaxed) (lam0 : ℝ)
    (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ) (r : ℝ) : E →L[ℝ] ℝ :=
  lam0 • P.averagedRunningCovector D ρ r (γ.value r)
    - (Φ r - Λ r • constraintStateDerivative G r (γ.value r)).comp
      (P.averagedDynamicsDerivative D ρ r (γ.value r))
    + Λ r • constraintStateDerivativeDifferential G r (γ.value r) (1, γ.velocity r)

/-- Joint `C²` smoothness supplies the integrable gradient derivative along
the finite-horizon reference path. -/
theorem intervalIntegrable_timeDependentStateCostateDensity (P : Problem E V W)
    (D : P.SmoothData) (hD : P.DerivativeContinuity D) (G : ℝ × E → ℝ) (hG : ContDiff ℝ 2 G)
    (γ : VelocityTrajectory P) (ρ : P.Relaxed) (lam0 : ℝ)
    (Φ : ℝ → E →L[ℝ] ℝ) (hΦ : ContinuousOn Φ (Icc (0 : ℝ) P.horizon)) (Λ : ℝ → ℝ)
    (hΛ_anti : AntitoneOn Λ (Icc (0 : ℝ) P.horizon))
    (hΛ_nonneg : ∀ t ∈ Icc (0 : ℝ) P.horizon, 0 ≤ Λ t) (hΛ_term : Λ P.horizon = 0) :
    IntervalIntegrable (P.timeDependentStateCostateDensity D G γ ρ lam0 Φ Λ)
      volume 0 P.horizon := by
  let g (q : ℝ × E) := constraintStateDerivative G q.1 q.2
  have hG₁ : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 g :=
    ((compL ℝ E (ℝ × E) ℝ).flip (inr ℝ ℝ E)).contDiff.comp hG₁
  have hgf (r : ℝ) : fderiv ℝ g (r, γ.value r) =
      constraintStateDerivativeDifferential G r (γ.value r) :=
    (hasFDerivAt_constraintStateDerivative G hG r (γ.value r)).fderiv
  exact intervalIntegrable_stateCostateDensity_of_gradient P D hD γ ρ lam0
    (g := fun r ↦ g (r, γ.value r))
    (gd := fun r ↦ constraintStateDerivativeDifferential G r (γ.value r) (1, γ.velocity r))
    (hg.continuous.comp_continuousOn (continuousOn_id.prodMk γ.continuousOn_value))
    (by simpa only [hgf] using (γ.comp_timeState_eq_primitive g hg).1)
    Φ hΦ Λ hΛ_anti hΛ_nonneg hΛ_term

/-- On an ordinary admissible reference, the integrated costate density agrees
almost everywhere with the spatial derivative of the corrected Hamiltonian. -/
theorem timeDependentStateCostateDensity_ae_eq_hamiltonian_fderiv (P : Problem E V W)
    (D : P.SmoothData) (G : ℝ × E → ℝ) (hG : ContDiff ℝ 2 G)
    (γ : VelocityTrajectory P) (u : P.Time → P.Control) (hu : Measurable u)
    (hadm : P.IsRelaxedAdmissible (toBoundedPath γ)
      (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu))
    (lam0 : ℝ) (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ)
    (hf : ∀ t : P.Time, Differentiable ℝ (fun z : E × V ↦ P.dynamics t z.1 z.2)) :
    ∀ᵐ t : P.Time ∂(horizonProbability P.horizon P.horizon_pos).toMeasure,
      P.timeDependentStateCostateDensity D G γ
        (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu) lam0 Φ Λ t =
        (fderiv ℝ (P.stateConstraintRateHamiltonian (lam0 * P.horizon⁻¹) Φ Λ
          (constraintTimeDerivative G) (constraintStateDerivative G) t) (γ.value t, u t)).comp
          (inl ℝ E V) := by
  let ρ := RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu
  have hvel := velocity_ae_eq_dynamics_of_ordinary_admissible P γ u hu hadm
  have hk := RelaxedControl.kernel_ofControl_ae_dirac
    (ν := horizonProbability P.horizon P.horizon_pos) u hu
  filter_upwards [hvel, hk] with t ht ht'
  change ρ.kernel t = Measure.dirac (u t) at ht'
  have hpair : HasFDerivAt (fun y : E ↦ (y, (u t : V))) (inl ℝ E V) (γ.value t) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hH := differentiable_stateConstraintRateHamiltonian P D G hG
    (lam0 * P.horizon⁻¹) Φ Λ t (hf t)
  rw [← ((hH (γ.value t, u t)).hasFDerivAt.comp (γ.value t) hpair).fderiv]
  change _ = fderiv ℝ (fun y ↦ P.stateConstraintRateHamiltonian (lam0 * P.horizon⁻¹) Φ Λ
    (constraintTimeDerivative G) (constraintStateDerivative G) t (y, (u t : V))) (γ.value t)
  rw [(stateConstraintRateHamiltonian_hasFDerivAt_state P D G hG _ Φ Λ t _ _).fderiv]
  simp only [Problem.timeDependentStateCostateDensity,
    Problem.averagedRunningCovector, Problem.averagedDynamicsDerivative, Set.projIcc_val]
  change _ • (_ • ∫ v : P.Control, _ ∂ρ.kernel t) - _ + _ =
    _ • _ - _ + _
  rw [ht, ht', integral_dirac, integral_dirac, smul_smul]

/-- A normal extremal for a jointly `C²` time-dependent state constraint
minimizes the relaxed cost under joint convexity of the corrected Hamiltonian
and an affine endpoint equality. The integrated adjoint and the control
minimum are the bounded-state maximum-principle data. -/
theorem isRelaxedMinimum_of_normal_timeDependent_boundedStateMaximumPrinciple
    (P : Problem E V W) (D : P.SmoothData) (hD : P.DerivativeContinuity D)
    (γ : VelocityTrajectory P) (u : P.Time → P.Control) (hu : Measurable u)
    (hadm : P.IsRelaxedAdmissible (toBoundedPath γ)
      (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu))
    (hf : ∀ t : P.Time, Differentiable ℝ (fun z : E × V ↦ P.dynamics t z.1 z.2))
    (G : ℝ × E → ℝ) (hG : ContDiff ℝ 2 G)
    (hGP : ∀ (t : P.Time) (y : E), P.stateConstraint t y = G (t, y))
    (lam0 : ℝ) (hlam0 : 0 < lam0) (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ)
    (hconv : ∀ t, ConvexOn ℝ univ
      (P.stateConstraintRateHamiltonian (lam0 * P.horizon⁻¹) Φ Λ
        (constraintTimeDerivative G) (constraintStateDerivative G) t))
    (hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 P.horizon)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) P.horizon, Φ t = Φ 0 + ∫ r in (0 : ℝ)..t,
      P.timeDependentStateCostateDensity D G γ
        (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu) lam0 Φ Λ r)
    (hmin : ∀ᵐ (t : P.Time) ∂(horizonProbability P.horizon P.horizon_pos).toMeasure,
      ∀ v : P.Control,
        (∫ w : P.Control,
          P.stateConstrainedHamiltonian (lam0 * P.horizon⁻¹) Φ Λ (constraintStateDerivative G) t
            (γ.value t, w) ∂(RelaxedControl.ofControl
              (horizonProbability P.horizon P.horizon_pos) u hu).kernel t)
          ≤ P.stateConstrainedHamiltonian (lam0 * P.horizon⁻¹) Φ Λ (constraintStateDerivative G) t
            (γ.value t, v))
    (β : (W →L[ℝ] ℝ) × (E →L[ℝ] ℝ))
    (hΦ_term : Φ P.horizon = -Problem.tubeDr
      (fderiv ℝ (fun q : E × E ↦ P.endpointConstraint q.1 q.2)
        (γ.value 0, γ.value P.horizon)) β)
    (hT_affine : ∀ x y : E, P.endpointConstraint x y =
      (fderiv ℝ (fun q : E × E ↦ P.endpointConstraint q.1 q.2)
        (γ.value 0, γ.value P.horizon)) (x - γ.value 0, y - γ.value P.horizon))
    (hΛ_nonneg : ∀ t ∈ Icc (0 : ℝ) P.horizon, 0 ≤ Λ t)
    (hΛ_anti : AntitoneOn Λ (Icc (0 : ℝ) P.horizon))
    (hslack : ∀ a b, a ∈ Icc (0 : ℝ) P.horizon → b ∈ Icc (0 : ℝ) P.horizon →
      (∀ r ∈ Icc a b, G (r, γ.value r) < 0) → ∀ t ∈ Icc a b, Λ t = Λ a)
    (hcollar : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (P.horizon - δ) P.horizon, Λ t = 0) :
    P.IsRelaxedMinimum (toBoundedPath γ)
      (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu) := by
  let ρ := RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu
  let a := lam0 * P.horizon⁻¹
  let H := P.stateConstraintRateHamiltonian a Φ Λ
    (constraintTimeDerivative G) (constraintStateDerivative G)
  have hΛ_term : Λ P.horizon = 0 := by
    obtain ⟨δ, hδ, ht⟩ := hcollar
    exact ht P.horizon ⟨by linarith, le_rfl⟩
  have hΦc : ContinuousOn Φ (Icc (0 : ℝ) P.horizon) :=
    (uIcc_of_le P.horizon_pos.le) ▸ hΦ_ac.continuousOn
  have hΦ_int := intervalIntegrable_timeDependentStateCostateDensity P D hD G hG γ ρ lam0
    Φ hΦc Λ hΛ_anti hΛ_nonneg hΛ_term
  have hcostate := timeDependentStateCostateDensity_ae_eq_hamiltonian_fderiv
    P D G hG γ u hu hadm lam0 Φ Λ hf
  have hHd (t : P.Time) (z : E × V) : HasFDerivAt (H t) (fderiv ℝ (H t) z) z :=
    (differentiable_stateConstraintRateHamiltonian P D G hG a Φ Λ t (hf t) z).hasFDerivAt
  have hk := RelaxedControl.kernel_ofControl_ae_dirac
    (ν := horizonProbability P.horizon P.horizon_pos) u hu
  have hcontrol : ∀ᵐ t : P.Time ∂(horizonProbability P.horizon P.horizon_pos).toMeasure,
      ∀ v : P.Control, H t (γ.value t, u t) ≤ H t (γ.value t, v) := by
    filter_upwards [hmin, hk] with t ht ht'
    intro v
    have := ht v
    rw [ht', integral_dirac] at this
    simpa only [H, Problem.stateConstraintRateHamiltonian, a, add_comm] using
      add_le_add_right this (Λ t * constraintTimeDerivative G t (γ.value t))
  have hpmp : ∀ᵐ (t : P.Time) ∂(horizonProbability P.horizon P.horizon_pos).toMeasure,
      ∀ v : P.Control, 0 ≤ ((fderiv ℝ (H t) (γ.value t, u t)).comp (inr ℝ E V))
        ((v : V) - (u t : V)) := by
    filter_upwards [hcontrol] with t ht v
    exact controlDirectionalDerivative_of_convex_minimum P (H t) (u t) _ (hHd t _) ht v
  have hcomp := integral_stateConstraint_eq_zero_of_multiplier_const_on_slack γ
    ρ hadm (G := fun t x ↦ G (t, x)) hG.continuous hGP Λ hΛ_anti hslack hcollar
  have hprim (path : VelocityTrajectory P) :=
    path.constraint_eq_primitive_of_timeDependent G (hG.of_le (by norm_num))
  have hweighted (path : VelocityTrajectory P) :=
    intervalIntegrable_mul_antitone P.horizon_pos.le hΛ_anti (hprim path).1
  exact isRelaxedMinimum_of_boundedStateRateExtremal P γ u hu hadm
    (velocity_ae_eq_dynamics_of_ordinary_admissible P γ u hu hadm)
    a (mul_pos hlam0 (inv_pos.mpr P.horizon_pos)) Φ
    (P.timeDependentStateCostateDensity D G γ ρ lam0 Φ Λ) Λ
    (constraintStateDerivative G) (constraintTimeDerivative G) H _
    (fun _ _ ↦ rfl) hHd hconv hΦ_int hΦ hcostate hpmp β.1 hΦ_term hT_affine
    hΛ_nonneg hΛ_anti hΛ_term (fun t x ↦ G (t, x)) hGP
    (hprim γ).1 (hweighted γ) (hprim γ).2 (le_of_eq hcomp.symm)
    (fun path _ _ ↦ (hprim path).1) (fun path _ _ ↦ hweighted path)
    (fun path _ _ ↦ (hprim path).2)

end OptimalControl.BoundedState

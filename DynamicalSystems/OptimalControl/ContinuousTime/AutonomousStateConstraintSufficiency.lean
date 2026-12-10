/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.StateConstraintComplementarity
public import DynamicalSystems.OptimalControl.ContinuousTime.StateConstrainedSufficiency
public import DynamicalSystems.OptimalControl.ContinuousTime.ControlAveragedRegularity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Sufficiency for an autonomous state constraint

The normal bounded-state maximum principle yields sufficient conditions for an
admissible ordinary reference when the control set and modified Hamiltonian
are convex and the endpoint constraint is affine. The bridge accounts for
the inverse-horizon normalization of the running cost and uses the autonomous
constraint gradient and Hessian along the actual velocity trajectory.

Berkovitz and Medhin, *Nonlinear Optimal Control Theory*, Theorems 11.6.3
and 11.8.4.
-/

@[expose] public section

open Set MeasureTheory Filter ACEulerLagrange
open scoped Interval Topology

namespace OptimalControl.BoundedState

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : Problem E V W}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A continuously differentiable autonomous constraint along a velocity
trajectory is the primitive of its gradient paired with the trajectory velocity. -/
theorem VelocityTrajectory.comp_state_eq_primitive (γ : VelocityTrajectory P)
    (G : E → ℝ) (hG : ContDiff ℝ 1 G) :
    IntervalIntegrable (fun r ↦ fderiv ℝ G (γ.value r) (γ.velocity r))
      volume 0 P.horizon ∧
      ∀ t ∈ Icc (0 : ℝ) P.horizon, G (γ.value t) =
        G (γ.value 0) + ∫ r in (0 : ℝ)..t, fderiv ℝ G (γ.value r) (γ.velocity r) := by
  have hT := P.horizon_pos.le
  have hc : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have hg (x : E) : HasFDerivAt G (fderiv ℝ G x) x :=
    (hG.differentiable one_ne_zero x).hasFDerivAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn γ.continuousOn_value
  have hn := (@continuous_nnnorm (E →L[ℝ] ℝ) inferInstance).comp hc
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image hn.continuousOn
  have hLip : LipschitzOnWith C G (Metric.closedBall (0 : E) R) :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun x _ ↦ (hg x).hasFDerivWithinAt) (fun x hx ↦ hC ⟨x, hx, rfl⟩)
  have hmap : MapsTo γ.value (uIcc (0 : ℝ) P.horizon) (Metric.closedBall (0 : E) R) := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hR t ht)
  have hAC := hLip.comp_absolutelyContinuousOnInterval hmap γ.absolutelyContinuousOnInterval_value
  have hder : ∀ᵐ t, t ∈ uIcc (0 : ℝ) P.horizon → HasDerivAt (G ∘ γ.value)
      (fderiv ℝ G (γ.value t) (γ.velocity t)) t := by
    have h := γ.ae_hasDerivAt_value
    rw [ae_restrict_iff' measurableSet_Icc] at h
    filter_upwards [h] with t ht htm
    rw [uIcc_of_le hT] at htm
    exact (hg (γ.value t)).comp_hasDerivAt t (ht htm)
  have hint := intervalIntegrable_clm_apply_of_continuousOn' hT
    (hc.comp_continuousOn γ.continuousOn_value) γ.velocity_intervalIntegrable
  exact ⟨hint, eq_add_integral_of_absolutelyContinuousOnInterval hT hint hAC hder⟩

/-- On a finite interval, an antitone real weight preserves interval integrability. -/
theorem intervalIntegrable_mul_antitone {T : ℝ} (hT : 0 ≤ T) {lam k : ℝ → ℝ}
    (hanti : AntitoneOn lam (Icc (0 : ℝ) T)) (hk : IntervalIntegrable k volume 0 T) :
    IntervalIntegrable (fun t ↦ lam t * k t) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hk ⊢
  have hm : AEStronglyMeasurable lam (volume.restrict (Ioc (0 : ℝ) T)) := by
    have hmeas : Measurable (fun t ↦ -multiplierExtension T lam t) :=
      (monotone_multiplierExtension hT hanti).measurable.neg
    have hm := hmeas.aestronglyMeasurable (μ := volume)
    apply hm.restrict.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [multiplierExtension_of_mem ⟨ht.1.le, ht.2⟩, neg_neg]
  refine hk.bdd_mul hm (c := |lam 0| + |lam T|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_le]
  have hI : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have h0 := hanti ⟨le_rfl, hT⟩ hI ht.1.le
  have hT' := hanti hI ⟨hT, le_rfl⟩ ht.2
  constructor <;> linarith [neg_abs_le (lam T), le_abs_self (lam 0),
    abs_nonneg (lam 0), abs_nonneg (lam T)]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Pointwise Hamiltonian minimization over a convex control set gives the
first-order control inequalities in the state-constrained sufficiency theorem. -/
theorem controlDirectionalDerivative_of_convex_minimum (P : Problem E V W)
    (H : E × V → ℝ) {y : E} (u : P.Control)
    (D : (E × V) →L[ℝ] ℝ) (hD : HasFDerivAt H D (y, (u : V)))
    (hmin : ∀ v : P.Control, H (y, (u : V)) ≤ H (y, (v : V))) (v : P.Control) :
    0 ≤ D.comp (ContinuousLinearMap.inr ℝ E V) ((v : V) - (u : V)) := by
  have hD' : HasFDerivAt (fun w : V ↦ H (y, w))
      (D.comp (ContinuousLinearMap.inr ℝ E V)) (u : V) :=
    hD.comp (u : V) ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (u : V)))
  have hmin' : IsMinOn (fun w : V ↦ H (y, w)) P.controlSet (u : V) :=
    fun w hw ↦ hmin ⟨w, hw⟩
  exact hmin'.isLocalMinOn.hasFDerivWithinAt_nonneg hD'.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (P.controlSet_convex.segment_subset u.2 v.2))

/-- Admissibility of the ordinary-control graph yields the reference velocity
identity on the normalized horizon. -/
theorem velocity_ae_eq_dynamics_of_ordinary_admissible (P : Problem E V W)
    (γ : VelocityTrajectory P) (u : P.Time → P.Control) (hu : Measurable u)
    (hadm : P.IsRelaxedAdmissible (toBoundedPath γ)
      (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu)) :
    (fun t : P.Time ↦ γ.velocity t)
      =ᵐ[(horizonProbability P.horizon P.horizon_pos).toMeasure]
        fun t : P.Time ↦ P.dynamics t (γ.value t) (u t) := by
  let ν := horizonProbability P.horizon P.horizon_pos
  let ρ := RelaxedControl.ofControl ν u hu
  have hvel := realizedVelocity_ae_eq_velocity_of_isRelaxedAdmissible P γ ρ hadm
  have hk := RelaxedControl.kernel_ofControl_ae_dirac (ν := ν) u hu
  filter_upwards [hvel, hk] with t ht ht'
  rw [← ht]
  change ρ.kernel t = Measure.dirac (u t) at ht'
  rw [Problem.realizedVelocity, ht', integral_dirac]
  rfl

/-- A normal extremal for an autonomous state constraint minimizes the relaxed
cost under joint convexity of the modified Hamiltonian and an affine endpoint
constraint. The constraint primitive and Stieltjes complementarity are derived
from autonomous smoothness, admissibility, and constancy of the multiplier on
slack intervals with a zero terminal collar. -/
theorem isRelaxedMinimum_of_autonomous_stateConstraint (P : Problem E V W)
    (γ₀ : VelocityTrajectory P) (u₀ : P.Time → P.Control) (hu₀ : Measurable u₀)
    (hadm₀ : P.IsRelaxedAdmissible (toBoundedPath γ₀)
      (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u₀ hu₀))
    (G : E → ℝ) (hG : ContDiff ℝ 1 G)
    (hGP : ∀ (t : P.Time) (y : E), P.stateConstraint t y = G y)
    (lam0 : ℝ) (hlam0 : 0 < lam0)
    (Φ Φd : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ)
    (Hd : P.Time → E × V → (E × V) →L[ℝ] ℝ)
    (hHd : ∀ t z, HasFDerivAt
      (P.stateConstrainedHamiltonian lam0 Φ Λ (fun _ ↦ fderiv ℝ G) t) (Hd t z) z)
    (hconv : ∀ t, ConvexOn ℝ univ
      (P.stateConstrainedHamiltonian lam0 Φ Λ (fun _ ↦ fderiv ℝ G) t))
    (hΦ_int : IntervalIntegrable Φd volume 0 P.horizon)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) P.horizon, Φ t = Φ 0 + ∫ r in (0 : ℝ)..t, Φd r)
    (hcostate : ∀ᵐ (t : P.Time) ∂(horizonProbability P.horizon P.horizon_pos).toMeasure,
      Φd t = (Hd t (γ₀.value t, u₀ t)).comp (ContinuousLinearMap.inl ℝ E V))
    (hmin : ∀ᵐ (t : P.Time) ∂(horizonProbability P.horizon P.horizon_pos).toMeasure,
      ∀ v : P.Control,
        P.stateConstrainedHamiltonian lam0 Φ Λ (fun _ ↦ fderiv ℝ G) t
            (γ₀.value t, u₀ t) ≤
          P.stateConstrainedHamiltonian lam0 Φ Λ (fun _ ↦ fderiv ℝ G) t (γ₀.value t, v))
    (β : W →L[ℝ] ℝ)
    (hΦ_term : Φ P.horizon = -β.comp
      ((fderiv ℝ (fun q : E × E ↦ P.endpointConstraint q.1 q.2)
        (γ₀.value 0, γ₀.value P.horizon)).comp (ContinuousLinearMap.inr ℝ E E)))
    (hT_affine : ∀ x y : E, P.endpointConstraint x y =
      (fderiv ℝ (fun q : E × E ↦ P.endpointConstraint q.1 q.2)
        (γ₀.value 0, γ₀.value P.horizon)) (x - γ₀.value 0, y - γ₀.value P.horizon))
    (hΛ_nonneg : ∀ t ∈ Icc (0 : ℝ) P.horizon, 0 ≤ Λ t)
    (hΛ_anti : AntitoneOn Λ (Icc (0 : ℝ) P.horizon))
    (hslack : ∀ a b, a ∈ Icc (0 : ℝ) P.horizon → b ∈ Icc (0 : ℝ) P.horizon →
      (∀ r ∈ Icc a b, G (γ₀.value r) < 0) → ∀ t ∈ Icc a b, Λ t = Λ a)
    (hcollar : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (P.horizon - δ) P.horizon, Λ t = 0) :
    P.IsRelaxedMinimum (toBoundedPath γ₀)
      (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u₀ hu₀) := by
  let H := P.stateConstrainedHamiltonian lam0 Φ Λ (fun _ ↦ fderiv ℝ G)
  have hvel₀ := velocity_ae_eq_dynamics_of_ordinary_admissible P γ₀ u₀ hu₀ hadm₀
  have hΛ_term : Λ P.horizon = 0 := by
    obtain ⟨δ, hδ, hδΛ⟩ := hcollar
    exact hδΛ P.horizon ⟨by linarith, le_rfl⟩
  have hpmp : ∀ᵐ (t : P.Time) ∂(horizonProbability P.horizon P.horizon_pos).toMeasure,
      ∀ v : P.Control,
        0 ≤ (Hd t (γ₀.value t, u₀ t)).comp (ContinuousLinearMap.inr ℝ E V)
          ((v : V) - (u₀ t : V)) := by
    filter_upwards [hmin] with t ht v
    exact controlDirectionalDerivative_of_convex_minimum P (H t)
      (u₀ t) (Hd t (γ₀.value t, u₀ t)) (hHd t _) ht v
  have hcomp := integral_stateConstraint_eq_zero_of_multiplier_const_on_slack γ₀
    (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u₀ hu₀)
    hadm₀ (G := fun _ ↦ G) (hG.continuous.comp continuous_snd) hGP Λ hΛ_anti hslack hcollar
  have hprim (γ : VelocityTrajectory P) := γ.comp_state_eq_primitive G hG
  exact isRelaxedMinimum_of_boundedStateExtremal_of_convex_stateConstrained P γ₀ u₀ hu₀ hadm₀
    hvel₀ lam0 hlam0 Φ Φd Λ _ H Hd (fun _ _ ↦ rfl) hHd hconv hΦ_int hΦ hcostate hpmp β
    hΦ_term hT_affine hΛ_nonneg hΛ_anti hΛ_term (fun _ ↦ G) hGP (hprim γ₀).1
    (intervalIntegrable_mul_antitone P.horizon_pos.le hΛ_anti (hprim γ₀).1)
    (hprim γ₀).2 (le_of_eq hcomp.symm) (fun γ _ _ ↦ (hprim γ).1)
    (fun γ _ _ ↦ intervalIntegrable_mul_antitone P.horizon_pos.le hΛ_anti (hprim γ).1)
    (fun γ _ _ ↦ (hprim γ).2)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The state slice derivative of the modified Hamiltonian for an autonomous
constraint. Symmetry of the Hessian writes its contribution in the costate
form, as the derivative of the gradient applied to the realized dynamics. -/
theorem stateConstrainedHamiltonian_hasFDerivAt_state (P : Problem E V W)
    (D : P.SmoothData) (G : E → ℝ) (hG : ContDiff ℝ 2 G)
    (a : ℝ) (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ) (t : P.Time) (x : E) (u : V) :
    HasFDerivAt (fun y ↦ P.stateConstrainedHamiltonian a Φ Λ
      (fun _ ↦ fderiv ℝ G) t (y, u))
      (a • (D.runningDerivative t (x, u)).comp (ContinuousLinearMap.inl ℝ E V)
        - (Φ t - Λ t • fderiv ℝ G x).comp (D.dynamicsDerivative t x u)
        + Λ t • fderiv ℝ (fderiv ℝ G) x (P.dynamics t x u)) x := by
  have hG₁ : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hgrad := (hG₁.differentiable one_ne_zero x).hasFDerivAt
  have hpair : HasFDerivAt (fun y : E ↦ (y, u)) (ContinuousLinearMap.inl ℝ E V) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ _)
  have hcost := ((D.running_hasFDerivAt t (x, u)).comp x hpair).const_smul a
  have hm := (hgrad.const_smul (Λ t)).const_sub (Φ t)
  have hprod := hm.clm_apply (D.dynamics_hasFDerivAt t u x)
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ G) x v w = fderiv ℝ (fderiv ℝ G) x w v :=
    second_derivative_symmetric
      (fun y ↦ (hG.differentiable (by norm_num) y).hasFDerivAt) hgrad
  convert hcost.sub hprod using 1
  · rfl
  · ext v
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, Pi.smul_apply, smul_eq_mul, neg_apply]
    rw [hs v (P.dynamics t x u)]
    ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Joint differentiability makes the state slice of the Hamiltonian derivative
agree with the explicit autonomous costate expression. -/
theorem stateConstrainedHamiltonian_fderiv_state (P : Problem E V W)
    (D : P.SmoothData) (G : E → ℝ) (hG : ContDiff ℝ 2 G)
    (a : ℝ) (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ) (t : P.Time) (x : E) (u : V)
    (hH : DifferentiableAt ℝ
      (P.stateConstrainedHamiltonian a Φ Λ (fun _ ↦ fderiv ℝ G) t) (x, u)) :
    (fderiv ℝ (P.stateConstrainedHamiltonian a Φ Λ (fun _ ↦ fderiv ℝ G) t)
      (x, u)).comp (ContinuousLinearMap.inl ℝ E V)
      = a • (D.runningDerivative t (x, u)).comp (ContinuousLinearMap.inl ℝ E V)
        - (Φ t - Λ t • fderiv ℝ G x).comp (D.dynamicsDerivative t x u)
        + Λ t • fderiv ℝ (fderiv ℝ G) x (P.dynamics t x u) := by
  have hpair : HasFDerivAt (fun y : E ↦ (y, u)) (ContinuousLinearMap.inl ℝ E V) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ _)
  rw [← (hH.hasFDerivAt.comp x hpair).fderiv]
  exact (stateConstrainedHamiltonian_hasFDerivAt_state P D G hG a Φ Λ t x u).fderiv

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Joint dynamics differentiability and twice differentiable autonomous constraint
data give a jointly differentiable modified Hamiltonian. -/
theorem differentiable_stateConstrainedHamiltonian (P : Problem E V W) (D : P.SmoothData)
    (G : E → ℝ) (hG : ContDiff ℝ 2 G) (a : ℝ) (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ)
    (t : P.Time) (hf : Differentiable ℝ (fun z : E × V ↦ P.dynamics t z.1 z.2)) :
    Differentiable ℝ (P.stateConstrainedHamiltonian a Φ Λ (fun _ ↦ fderiv ℝ G) t) := by
  have hG₁ : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hg : Differentiable ℝ (fun z : E × V ↦ fderiv ℝ G z.1) :=
    (hG₁.differentiable one_ne_zero).comp differentiable_fst
  have hq : Differentiable ℝ (fun z : E × V ↦ Φ t - Λ t • fderiv ℝ G z.1) :=
    (differentiable_const (c := Φ t)).sub (hg.const_smul (Λ t))
  have hc : Differentiable ℝ (fun z : E × V ↦ P.runningCost t z.1 z.2) :=
    fun z ↦ (D.running_hasFDerivAt t z).differentiableAt
  exact (hc.const_mul a).sub (hq.clm_apply hf)

omit [CompleteSpace E] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The state gradient of a twice continuously differentiable autonomous constraint
has the joint regularity required in the bounded-state maximum principle. -/
theorem stateGradientRegularity_fderiv_autonomous (G : E → ℝ) (hG : ContDiff ℝ 2 G) :
    StateGradientRegularity (fun _ ↦ fderiv ℝ G)
      (fun _ x ↦ (fderiv ℝ (fderiv ℝ G) x).comp (ContinuousLinearMap.snd ℝ ℝ E)) := by
  have hG₁ : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hc := hG₁.continuous_fderiv (by simp)
  have hc₂ : Continuous (fun x ↦
      (fderiv ℝ (fderiv ℝ G) x).comp (ContinuousLinearMap.snd ℝ ℝ E)) :=
    hc.clm_comp continuous_const
  refine ⟨?_, hc₂.measurable.comp measurable_snd, ?_⟩
  · intro t x
    exact ((hG₁.differentiable one_ne_zero x).hasFDerivAt).comp (t, x) hasFDerivAt_snd
  · intro R
    have hc₂n := (@continuous_norm ((ℝ × E) →L[ℝ] (E →L[ℝ] ℝ)) inferInstance).comp hc₂
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
      hc₂n.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun t x hx ↦ ?_⟩
    have hb := hC x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
    have hb' : |‖(fderiv ℝ (fderiv ℝ G) x).comp (ContinuousLinearMap.snd ℝ ℝ E)‖| ≤ C := by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using! hb
    exact (le_abs_self _).trans (hb'.trans (le_max_left _ _))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The ordinary-state specialization of the integrated R1 costate density.
The averaged running covector carries the inverse-horizon normalization. -/
noncomputable def Problem.autonomousStateCostateDensity (P : Problem E V W)
    (D : P.SmoothData) (G : E → ℝ) (γ : VelocityTrajectory P) (ρ : P.Relaxed) (lam0 : ℝ)
    (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ) (r : ℝ) : E →L[ℝ] ℝ :=
  lam0 • P.averagedRunningCovector D ρ r (γ.value r)
    - (Φ r - Λ r • fderiv ℝ G (γ.value r)).comp (P.averagedDynamicsDerivative D ρ r (γ.value r))
    + Λ r • fderiv ℝ (fderiv ℝ G) (γ.value r) (γ.velocity r)

/-- The averaged costate density is integrable when the constraint gradient
along the path is continuous and its derivative is integrable. -/
theorem intervalIntegrable_stateCostateDensity_of_gradient (P : Problem E V W)
    (D : P.SmoothData) (hD : P.DerivativeContinuity D)
    (γ : VelocityTrajectory P) (ρ : P.Relaxed) (lam0 : ℝ)
    {g gd : ℝ → E →L[ℝ] ℝ}
    (hgc : ContinuousOn g (Icc (0 : ℝ) P.horizon))
    (hgd : IntervalIntegrable gd volume 0 P.horizon)
    (Φ : ℝ → E →L[ℝ] ℝ) (hΦ : ContinuousOn Φ (Icc (0 : ℝ) P.horizon)) (Λ : ℝ → ℝ)
    (hΛ_anti : AntitoneOn Λ (Icc (0 : ℝ) P.horizon))
    (hΛ_nonneg : ∀ t ∈ Icc (0 : ℝ) P.horizon, 0 ≤ Λ t) (hΛ_term : Λ P.horizon = 0) :
    IntervalIntegrable (fun r ↦ lam0 • P.averagedRunningCovector D ρ r (γ.value r)
      - (Φ r - Λ r • g r).comp (P.averagedDynamicsDerivative D ρ r (γ.value r)) + Λ r • gd r)
      volume 0 P.horizon := by
  let cx := P.averagedRunningCovector D ρ
  let Fx := P.averagedDynamicsDerivative D ρ
  have hT := P.horizon_pos.le
  have hcx : IntervalIntegrable (fun r ↦ cx r (γ.value r)) volume 0 P.horizon :=
    Problem.intervalIntegrable_comp_value γ (P.measurable_averagedRunningCovector D hD ρ)
      fun R ↦ by
        obtain ⟨C, -, hC⟩ := P.exists_bound_averagedDerivatives D hD R
        exact ⟨C, fun t y hy ↦ (hC ρ t y hy).1⟩
  have hg : IntervalIntegrable g volume 0 P.horizon := hgc.intervalIntegrable_of_Icc hT
  have hlamg := intervalIntegrable_lam_smul hT hΛ_anti hΛ_nonneg hΛ_term hg
  have hlamgd := intervalIntegrable_lam_smul hT hΛ_anti hΛ_nonneg hΛ_term hgd
  have hΨ : IntervalIntegrable (fun r ↦ Φ r - Λ r • g r) volume 0 P.horizon :=
    (hΦ.intervalIntegrable_of_Icc hT).sub hlamg
  have hcomp : IntervalIntegrable (fun r ↦ (Φ r - Λ r • g r).comp (Fx r (γ.value r)))
      volume 0 P.horizon := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hΨ ⊢
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn γ.continuousOn_value
    obtain ⟨C, -, hC⟩ := P.exists_bound_averagedDerivatives D hD R
    have hγm : AEMeasurable γ.value (volume.restrict (Ioc (0 : ℝ) P.horizon)) :=
      (γ.continuousOn_value.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
    have hFxm : AEStronglyMeasurable (fun r ↦ Fx r (γ.value r))
        (volume.restrict (Ioc (0 : ℝ) P.horizon)) :=
      ((P.measurable_averagedDynamicsDerivative D hD ρ).comp_aemeasurable
        (aemeasurable_id.prodMk hγm)).aestronglyMeasurable
    refine (hΨ.norm.mul_const C).mono'
      ((ContinuousLinearMap.compL ℝ E E ℝ).aestronglyMeasurable_comp₂
        hΨ.aestronglyMeasurable hFxm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      mul_le_mul_of_nonneg_left (hC ρ r (γ.value r) (hR r ⟨hr.1.le, hr.2⟩)).2 (norm_nonneg _)
  exact ((hcx.smul lam0).sub hcomp).add hlamgd

/-- The integrated autonomous costate equation has an integrable density from
the smooth data, trajectory regularity and multiplier bounds. -/
theorem intervalIntegrable_autonomousStateCostateDensity (P : Problem E V W)
    (D : P.SmoothData) (hD : P.DerivativeContinuity D) (G : E → ℝ) (hG : ContDiff ℝ 2 G)
    (γ : VelocityTrajectory P) (ρ : P.Relaxed) (lam0 : ℝ)
    (Φ : ℝ → E →L[ℝ] ℝ) (hΦ : ContinuousOn Φ (Icc (0 : ℝ) P.horizon)) (Λ : ℝ → ℝ)
    (hΛ_anti : AntitoneOn Λ (Icc (0 : ℝ) P.horizon))
    (hΛ_nonneg : ∀ t ∈ Icc (0 : ℝ) P.horizon, 0 ≤ Λ t) (hΛ_term : Λ P.horizon = 0) :
    IntervalIntegrable (P.autonomousStateCostateDensity D G γ ρ lam0 Φ Λ)
      volume 0 P.horizon := by
  apply intervalIntegrable_stateCostateDensity_of_gradient P D hD γ ρ lam0
    (g := fun r ↦ fderiv ℝ G (γ.value r))
    (gd := fun r ↦ fderiv ℝ (fderiv ℝ G) (γ.value r) (γ.velocity r))
    ((hG.continuous_fderiv (by norm_num)).comp_continuousOn γ.continuousOn_value)
    (γ.gradientAlongPath_eq_primitive (stateGradientRegularity_fderiv_autonomous G hG)).1
    Φ hΦ Λ hΛ_anti hΛ_nonneg hΛ_term

/-- On an ordinary admissible reference, R1's costate density equals the state
derivative of the normalised modified Hamiltonian. -/
theorem autonomousStateCostateDensity_ae_eq_hamiltonian_fderiv (P : Problem E V W)
    (D : P.SmoothData) (G : E → ℝ) (hG : ContDiff ℝ 2 G)
    (γ : VelocityTrajectory P) (u : P.Time → P.Control) (hu : Measurable u)
    (hadm : P.IsRelaxedAdmissible (toBoundedPath γ)
      (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu))
    (lam0 : ℝ) (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ)
    (hf : ∀ t : P.Time, Differentiable ℝ (fun z : E × V ↦ P.dynamics t z.1 z.2)) :
    ∀ᵐ t : P.Time ∂(horizonProbability P.horizon P.horizon_pos).toMeasure,
      P.autonomousStateCostateDensity D G γ
        (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu) lam0 Φ Λ t =
        (fderiv ℝ (P.stateConstrainedHamiltonian (lam0 * P.horizon⁻¹) Φ Λ
          (fun _ ↦ fderiv ℝ G) t) (γ.value t, u t)).comp (ContinuousLinearMap.inl ℝ E V) := by
  let ρ := RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu
  have hvel := velocity_ae_eq_dynamics_of_ordinary_admissible P γ u hu hadm
  have hk := RelaxedControl.kernel_ofControl_ae_dirac
    (ν := horizonProbability P.horizon P.horizon_pos) u hu
  filter_upwards [hvel, hk] with t ht ht'
  change ρ.kernel t = Measure.dirac (u t) at ht'
  rw [stateConstrainedHamiltonian_fderiv_state P D G hG _ Φ Λ t _ _
    (differentiable_stateConstrainedHamiltonian P D G hG _ Φ Λ t (hf t) _)]
  simp only [Problem.autonomousStateCostateDensity, Problem.averagedRunningCovector,
    Problem.averagedDynamicsDerivative, Set.projIcc_val]
  change _ • (_ • ∫ v : P.Control, _ ∂ρ.kernel t) - _ + _ =
    _ • _ - _ + _
  rw [ht, ht', integral_dirac, integral_dirac, smul_smul]

/-- For an autonomous state constraint, the normal bounded-state maximum
principle data form a sufficient certificate under joint Hamiltonian convexity,
convex controls and an affine endpoint constraint. This theorem takes an
admissible ordinary reference with the integrated costate, Hamiltonian minimum,
transversality and multiplier data of the necessary conditions. It derives
the differentiable Hamiltonian, its costate and directional identities, the
trajectory constraint primitive and Stieltjes complementarity. -/
theorem isRelaxedMinimum_of_normal_autonomous_boundedStateMaximumPrinciple
    (P : Problem E V W) (D : P.SmoothData) (hD : P.DerivativeContinuity D)
    (γ : VelocityTrajectory P) (u : P.Time → P.Control) (hu : Measurable u)
    (hadm : P.IsRelaxedAdmissible (toBoundedPath γ)
      (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu))
    (hf : ∀ t : P.Time, Differentiable ℝ (fun z : E × V ↦ P.dynamics t z.1 z.2))
    (G : E → ℝ) (hG : ContDiff ℝ 2 G)
    (hGP : ∀ (t : P.Time) (y : E), P.stateConstraint t y = G y)
    (lam0 : ℝ) (hlam0 : 0 < lam0) (Φ : ℝ → E →L[ℝ] ℝ) (Λ : ℝ → ℝ)
    (hconv : ∀ t, ConvexOn ℝ univ
      (P.stateConstrainedHamiltonian (lam0 * P.horizon⁻¹) Φ Λ (fun _ ↦ fderiv ℝ G) t))
    (hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 P.horizon)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) P.horizon, Φ t = Φ 0 + ∫ r in (0 : ℝ)..t,
      P.autonomousStateCostateDensity D G γ
        (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu) lam0 Φ Λ r)
    (hmin : ∀ᵐ (t : P.Time) ∂(horizonProbability P.horizon P.horizon_pos).toMeasure,
      ∀ v : P.Control,
        (∫ w : P.Control,
          P.stateConstrainedHamiltonian (lam0 * P.horizon⁻¹) Φ Λ (fun _ ↦ fderiv ℝ G) t
            (γ.value t, w) ∂(RelaxedControl.ofControl
              (horizonProbability P.horizon P.horizon_pos) u hu).kernel t)
          ≤ P.stateConstrainedHamiltonian (lam0 * P.horizon⁻¹) Φ Λ (fun _ ↦ fderiv ℝ G) t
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
      (∀ r ∈ Icc a b, G (γ.value r) < 0) → ∀ t ∈ Icc a b, Λ t = Λ a)
    (hcollar : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (P.horizon - δ) P.horizon, Λ t = 0) :
    P.IsRelaxedMinimum (toBoundedPath γ)
      (RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu) := by
  let ρ := RelaxedControl.ofControl (horizonProbability P.horizon P.horizon_pos) u hu
  let H := P.stateConstrainedHamiltonian (lam0 * P.horizon⁻¹) Φ Λ (fun _ ↦ fderiv ℝ G)
  have hΛ_term : Λ P.horizon = 0 := by
    obtain ⟨δ, hδ, ht⟩ := hcollar
    exact ht P.horizon ⟨by linarith, le_rfl⟩
  have hΦc : ContinuousOn Φ (Icc (0 : ℝ) P.horizon) :=
    (uIcc_of_le P.horizon_pos.le) ▸ hΦ_ac.continuousOn
  have hΦ_int := intervalIntegrable_autonomousStateCostateDensity P D hD G hG γ ρ lam0
    Φ hΦc Λ hΛ_anti hΛ_nonneg hΛ_term
  have hcostate := autonomousStateCostateDensity_ae_eq_hamiltonian_fderiv
    P D G hG γ u hu hadm lam0 Φ Λ hf
  have hk := RelaxedControl.kernel_ofControl_ae_dirac
    (ν := horizonProbability P.horizon P.horizon_pos) u hu
  have hcontrol : ∀ᵐ t : P.Time ∂(horizonProbability P.horizon P.horizon_pos).toMeasure,
      ∀ v : P.Control, H t (γ.value t, u t) ≤ H t (γ.value t, v) := by
    filter_upwards [hmin, hk] with t ht ht'
    intro v
    simpa only [ht', integral_dirac] using ht v
  exact isRelaxedMinimum_of_autonomous_stateConstraint P γ u hu hadm G
    (hG.of_le (by norm_num)) hGP (lam0 * P.horizon⁻¹)
    (mul_pos hlam0 (inv_pos.mpr P.horizon_pos)) Φ _ Λ
    (fun t z ↦ fderiv ℝ (H t) z)
    (fun t z ↦ (differentiable_stateConstrainedHamiltonian P D G hG _ Φ Λ t (hf t) z).hasFDerivAt)
    hconv hΦ_int hΦ hcostate hcontrol β.1 hΦ_term hT_affine hΛ_nonneg hΛ_anti hslack hcollar




end OptimalControl.BoundedState

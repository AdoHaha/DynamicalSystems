/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Stability.SlowFastReduction
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A finite-integral Lyapunov function for a stable frozen fast flow

Following the boundary-layer setting of Khalil, Nonlinear Systems, second
edition, §9.2, construct an energy on an open neighborhood. In addition
to uniform exponential stability we use finite-time sensitivities of the
flow. Adding the initial squared norm to a weighted integral avoids imposing
a lower bound on the flow norm. All estimates are uniform on the neighborhood.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace NNReal Topology

namespace SlowFast

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Frozen field in coordinates relative to the equilibrium graph. -/
def Model.frozen (S : Model E F) (p : ℝ × E × F) :=
  S.fast p.1 p.2.1 (p.2.2 + S.equilibrium (p.1, p.2.1)) 0

/-- Smoothness data of the frozen flow. The sensitivity in time and slow
state vanishes linearly in the initial fast error. Bounds are needed only
through the finite fast time 2K/rate. -/
structure FrozenFlow (S : Model E F) where
  domain : Set (ℝ × E × F)
  isOpen : IsOpen domain
  flow : (ℝ × E × F) → ℝ → F
  D : (ℝ × E × F) → ℝ → (ℝ × E × F →L[ℝ] F)
  K : ℝ
  rate : ℝ
  L : ℝ
  B : ℝ
  K_pos : 0 < K
  rate_pos : 0 < rate
  L_nonneg : 0 ≤ L
  B_nonneg : 0 ≤ B
  initial : ∀ p ∈ domain, flow p 0 = p.2.2
  ode : ∀ p ∈ domain, ∀ s : ℝ, 0 ≤ s →
    HasDerivAt (flow p) (S.frozen (p.1, p.2.1, flow p s)) s
  shift : ∀ p ∈ domain, ∀ s : ℝ, 0 ≤ s → ∀ h : ℝ, 0 ≤ h →
    flow (p.1, p.2.1, flow p h) s = flow p (h + s)
  stable : ∀ p ∈ domain, ∀ s : ℝ, 0 ≤ s →
    ‖flow p s‖ ≤ K * exp (-(rate * s)) * ‖p.2.2‖
  field_bound : ∀ p ∈ domain, ‖S.frozen p‖ ≤ L * ‖p.2.2‖
  continuous : ∀ p ∈ domain, Continuous (flow p)
  continuous_D : ∀ p ∈ domain, Continuous (D p)
  smooth : ∀ p ∈ domain, ∀ s ∈ Icc 0 (2 * K / rate),
    HasFDerivAt (fun x ↦ flow x s) (D p s) p
  sensitivity : ∀ p ∈ domain, ∀ s ∈ Icc 0 (2 * K / rate), ‖D p s‖ ≤ B
  slow : ∀ p ∈ domain, ∀ s ∈ Icc 0 (2 * K / rate), ∀ r x,
    ‖D p s (r, x, 0)‖ ≤ B * ‖p.2.2‖ * ‖(r, x)‖

namespace FrozenFlow

variable {S : Model E F} (A : FrozenFlow S)

def horizon := 2 * A.K / A.rate

theorem horizon_pos : 0 < A.horizon :=
  div_pos (mul_pos (by norm_num) A.K_pos) A.rate_pos

def weight := 4 * A.L + 2

theorem weight_pos : 0 < A.weight := by unfold weight; linarith [A.L_nonneg]

/-- A uniform half contraction follows at the chosen fast time. -/
theorem contraction {p} (hp : p ∈ A.domain) : ‖A.flow p A.horizon‖ ≤ ‖p.2.2‖ / 2 := by
  refine (A.stable p hp _ A.horizon_pos.le).trans ?_
  have h : A.rate * A.horizon = 2 * A.K := by
    unfold horizon
    exact mul_div_cancel₀ _ A.rate_pos.ne'
  rw [h, exp_neg, ← div_eq_mul_inv]
  have hhalf : A.K / exp (2 * A.K) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (exp_pos _) (by norm_num : (0 : ℝ) < 2)]
    linarith [add_one_le_exp (2 * A.K)]
  linarith [mul_le_mul_of_nonneg_right hhalf (norm_nonneg p.2.2)]

theorem flow_bound {p} (hp : p ∈ A.domain) {s} (hs : 0 ≤ s) :
    ‖A.flow p s‖ ≤ A.K * ‖p.2.2‖ := by
  refine (A.stable p hp s hs).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact mul_le_of_le_one_right A.K_pos.le (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg A.rate_pos.le hs)))

/-- Differentiate the semigroup identity at a zero time shift. -/
theorem transport {p} (hp : p ∈ A.domain) {s} (hs : s ∈ Icc 0 A.horizon) :
    A.D p s (0, 0, S.frozen p) = S.frozen (p.1, p.2.1, A.flow p s) := by
  have hd := A.ode p hp 0 le_rfl
  rw [A.initial p hp] at hd
  let g := fun h ↦ (p.1, p.2.1, A.flow p h)
  have hg : HasDerivAt g (0, 0, S.frozen p) 0 :=
    (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_const (0 : ℝ) p.2.1).prodMk hd)
  have he : g 0 = p := by simp [g, A.initial p hp]
  have hD : HasFDerivAt (fun x ↦ A.flow x s) (A.D p s) (g 0) := he.symm ▸
    (show HasFDerivAt (fun x ↦ A.flow x s) (A.D p s) p from A.smooth p hp s hs)
  have ht := hD.comp_hasDerivAt 0 hg
  have hd' : HasDerivAt (fun h ↦ A.flow p (h + s))
      (S.frozen (p.1, p.2.1, A.flow p s)) 0 := by
    simpa only [one_smul, Function.comp_def] using
      ((A.ode p hp s hs.1).scomp_of_eq 0 ((hasDerivAt_id' 0).add_const s)
      (by simp))
  apply UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffOn_Ici 0 0 le_rfl) _ hd'.hasDerivWithinAt
  exact ht.hasDerivWithinAt.congr (fun h hh ↦ (A.shift p hp s hs.1 h hh).symm)
    (A.shift p hp s hs.1 0 le_rfl).symm

def integrandD (p : ℝ × E × F) (s : ℝ) :=
  2 • (innerSL ℝ (A.flow p s)).comp (A.D p s)

theorem continuous_integrandD {p} (hp : p ∈ A.domain) : Continuous (A.integrandD p) :=
  (((innerSL ℝ).continuous.comp (A.continuous p hp)).clm_comp
    (A.continuous_D p hp)).const_smul (2 : ℕ)

theorem integrand_bound {p} (hp : p ∈ A.domain) {s} (hs : s ∈ Icc 0 A.horizon) :
    ‖A.integrandD p s‖ ≤ 2 * (A.K * ‖p.2.2‖ * A.B) := by
  refine norm_nsmul_le.trans ?_
  norm_num only [Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm]
  exact mul_le_mul (A.flow_bound hp hs.1) (A.sensitivity p hp s hs) (norm_nonneg _)
    (mul_nonneg A.K_pos.le (norm_nonneg _))

/-- The finite integral of squared frozen error is differentiable. -/
theorem integral_derivative {p} (hp : p ∈ A.domain) :
    HasFDerivAt (fun x ↦ ∫ s in (0 : ℝ)..A.horizon, ‖A.flow x s‖ ^ 2)
      (∫ s in (0 : ℝ)..A.horizon, A.integrandD p s) p := by
  let U := A.domain ∩ {x : ℝ × E × F | ‖x.2.2‖ < ‖p.2.2‖ + 1}
  have hU : U ∈ 𝓝 p := inter_mem (A.isOpen.mem_nhds hp)
    ((isOpen_lt (continuous_snd.snd.norm) continuous_const).mem_nhds (by simp))
  have hs : ∀ᵐ s ∂volume.restrict (uIoc 0 A.horizon), s ∈ Icc 0 A.horizon := by
    rw [uIoc_of_le A.horizon_pos.le]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ Ioc_subset_Icc_self h
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun x s ↦ ‖A.flow x s‖ ^ 2) (F' := A.integrandD)
    (bound := fun _ ↦ 2 * (A.K * (‖p.2.2‖ + 1) * A.B)) hU ?_
    (((A.continuous p hp).norm.pow 2).intervalIntegrable _ _)
    (A.continuous_integrandD hp).aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · filter_upwards [hU] with x hx
    exact ((A.continuous x hx.1).norm.pow 2).aestronglyMeasurable
  · filter_upwards [hs] with s h x hx
    have hK := A.K_pos
    have hB := A.B_nonneg
    exact (A.integrand_bound hx.1 h).trans (by
      have hx' : ‖x.2.2‖ ≤ ‖p.2.2‖ + 1 := le_of_lt hx.2
      gcongr)
  · filter_upwards [hs] with s h x hx
    exact (A.smooth x hx.1 s h).norm_sq

def projection : (ℝ × E × F) →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ E F).comp (ContinuousLinearMap.snd ℝ ℝ (E × F))

/-- The extra squared norm gives a lower bound even for fast transient decay. -/
def energy (p : ℝ × E × F) :=
  ‖p.2.2‖ ^ 2 + A.weight * ∫ s in (0 : ℝ)..A.horizon, ‖A.flow p s‖ ^ 2

def differential (p : ℝ × E × F) : (ℝ × E × F) →L[ℝ] ℝ :=
  2 • (innerSL ℝ p.2.2).comp projection +
    A.weight • ∫ s in (0 : ℝ)..A.horizon, A.integrandD p s

theorem derivative {p} (hp : p ∈ A.domain) :
    HasFDerivAt A.energy (A.differential p) p :=
  ((projection (E := E) (F := F)).hasFDerivAt (x := p)).norm_sq.add
    ((A.integral_derivative hp).const_smul A.weight)

def upper := 1 + A.weight * A.horizon * A.K ^ 2

theorem upper_pos : 0 < A.upper := by
  unfold upper
  have := A.weight_pos
  have := A.horizon_pos
  positivity

theorem sandwich {p} (hp : p ∈ A.domain) :
    ‖p.2.2‖ ^ 2 ≤ A.energy p ∧ A.energy p ≤ A.upper * ‖p.2.2‖ ^ 2 := by
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg A.weight_pos.le
      (intervalIntegral.integral_nonneg_of_forall A.horizon_pos.le (fun _ ↦ sq_nonneg _)))
  · have hi := intervalIntegral.integral_mono_on (μ := volume) A.horizon_pos.le
      (((A.continuous p hp).norm.pow 2).intervalIntegrable _ _)
      (intervalIntegrable_const (c := (A.K * ‖p.2.2‖) ^ 2))
      (fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _) (A.flow_bound hp hs.1) 2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    simp only [Pi.pow_apply] at hi
    unfold energy upper
    linarith [mul_le_mul_of_nonneg_left hi A.weight_pos.le]

theorem differential_apply {p} (hp : p ∈ A.domain) (u : ℝ × E × F) :
    A.differential p u = 2 * ⟪p.2.2, u.2.2⟫ +
      A.weight * ∫ s in (0 : ℝ)..A.horizon, A.integrandD p s u := by
  simp only [differential, add_apply, smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    ContinuousLinearMap.intervalIntegral_apply
      ((A.continuous_integrandD hp).intervalIntegrable _ _)]
  rfl

/-- Differentiation along the frozen field reduces the integral to endpoint costs. -/
theorem dissipation {p} (hp : p ∈ A.domain) :
    A.differential p (0, 0, S.frozen p) ≤ -1 * ‖p.2.2‖ ^ 2 := by
  let v : ℝ × E × F := (0, 0, S.frozen p)
  have hc : Continuous (fun s ↦ A.integrandD p s v) :=
    (A.continuous_integrandD hp).clm_apply continuous_const
  have hd (s) (hs : s ∈ uIcc 0 A.horizon) :
      HasDerivAt (fun r ↦ ‖A.flow p r‖ ^ 2) (A.integrandD p s v) s := by
    rw [uIcc_of_le A.horizon_pos.le] at hs
    simp only [integrandD, v, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, A.transport hp hs]
    exact (A.ode p hp s hs.1).norm_sq
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [A.initial p hp] at he
  rw [A.differential_apply hp, he]
  have hi := (real_inner_le_norm p.2.2 (S.frozen p)).trans
    (mul_le_mul_of_nonneg_left (A.field_bound p hp) (norm_nonneg _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) (A.contraction hp) 2
  have hw := mul_le_mul_of_nonneg_left hs A.weight_pos.le
  unfold weight at hw ⊢
  dsimp only
  linarith [mul_nonneg A.L_nonneg (sq_nonneg ‖p.2.2‖), sq_nonneg ‖p.2.2‖]

private theorem integral_upper {p} (hp : p ∈ A.domain) (u : ℝ × E × F) (C : ℝ)
    (h : ∀ s ∈ Icc 0 A.horizon, A.integrandD p s u ≤ C) :
    (∫ s in (0 : ℝ)..A.horizon, A.integrandD p s u) ≤ A.horizon * C := by
  have hc : Continuous (fun s ↦ A.integrandD p s u) :=
    (A.continuous_integrandD hp).clm_apply continuous_const
  have hi := intervalIntegral.integral_mono_on (μ := volume) A.horizon_pos.le
    (hc.intervalIntegrable _ _) intervalIntegrable_const h
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hi

def factor := A.weight * A.horizon * (2 * A.K * A.B)

theorem factor_nonneg : 0 ≤ A.factor := by
  have := A.B_nonneg
  have := A.K_pos
  have := A.weight_pos
  have := A.horizon_pos
  unfold factor
  positivity

/-- Uniform fast derivative bound, linear in the error. -/
theorem fast_gradient {p} (hp : p ∈ A.domain) (v : F) :
    A.differential p (0, 0, v) ≤ (2 + A.factor) * ‖p.2.2‖ * ‖v‖ := by
  have hi := A.integral_upper hp (0, 0, v) (2 * (A.K * ‖p.2.2‖ * A.B) * ‖v‖)
    (fun s hs ↦ by
      refine (le_abs_self _).trans ((A.integrandD p s).le_opNorm _ |>.trans ?_)
      rw [show ‖((0 : ℝ), (0 : E), v)‖ = ‖v‖ by simp [Prod.norm_def]]
      exact mul_le_mul_of_nonneg_right (A.integrand_bound hp hs) (norm_nonneg _))
  rw [A.differential_apply hp]
  unfold factor
  dsimp only
  linarith [mul_le_mul_of_nonneg_left hi A.weight_pos.le, real_inner_le_norm p.2.2 v]

/-- Uniform slow derivative bound, quadratic in the fast error. -/
theorem slow_gradient {p} (hp : p ∈ A.domain) (r : ℝ) (x : E) :
    A.differential p (r, x, 0) ≤ A.factor * ‖(r, x)‖ * ‖p.2.2‖ ^ 2 := by
  have hi := A.integral_upper hp (r, x, 0)
    (2 * (A.K * ‖p.2.2‖ * (A.B * ‖p.2.2‖ * ‖(r, x)‖))) (fun s hs ↦ by
      simp only [integrandD, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        nsmul_eq_mul, Nat.cast_ofNat]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul (A.flow_bound hp hs.1) (A.slow p hp s hs r x)
          (norm_nonneg _) (mul_nonneg A.K_pos.le (norm_nonneg _))))
  rw [A.differential_apply hp, inner_zero_right]
  unfold factor
  linarith [mul_le_mul_of_nonneg_left hi A.weight_pos.le]

/-- Convert the local converse theorem to the trajectory certificate used
by the coupled tracking theorem. Only domain, speed and perturbation bounds
are required along the trajectory. -/
def certificate {x : ℝ → E} {z : ℝ → F} {T ε : ℝ}
    (hd : ∀ t ∈ Icc 0 T, (t, x t, S.fastError x z t) ∈ A.domain)
    (he : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ S.equilibrium (t, x t))
    (speed perturb graph : ℝ≥0)
    (hs : ∀ t ∈ Icc 0 T, ‖((1 : ℝ), S.slow t (x t) (z t) ε)‖ ≤ speed)
    (hp : ∀ t ∈ Icc 0 T,
      ‖S.fast t (x t) (z t) ε - S.fast t (x t) (z t) 0‖ ≤ ε * perturb)
    (hg : ∀ t ∈ Icc 0 T,
      ‖fderiv ℝ S.equilibrium (t, x t) (1, S.slow t (x t) (z t) ε)‖ ≤ graph) :
    FastLyapunovCertificate S x z T ε where
  lower := 1
  upper := A.upper
  decay := 1
  lower_pos := zero_lt_one
  upper_pos := A.upper_pos
  decay_pos := zero_lt_one
  slowEnergyDrift := ⟨A.factor * speed, mul_nonneg A.factor_nonneg speed.coe_nonneg⟩
  fastEnergyGradient := ⟨2 + A.factor, add_nonneg (by norm_num) A.factor_nonneg⟩
  fastParameterLipschitz := perturb
  equilibriumSpeed := graph
  energy := A.energy
  energyDerivative := A.differential
  equilibriumDerivative := fderiv ℝ S.equilibrium
  energy_hasFDerivAt := fun t ht ↦ A.derivative (hd t ht)
  equilibrium_hasFDerivAt := fun t ht ↦ (he t ht).hasFDerivAt
  sandwich := fun t ht ↦ by simpa only [one_mul] using A.sandwich (hd t ht)
  frozen_dissipation := fun t ht ↦ by
    simpa only [Model.frozen, Model.fastError, sub_add_cancel] using A.dissipation (hd t ht)
  slow_energy_drift := fun t ht ↦ (A.slow_gradient (hd t ht) _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs t ht) A.factor_nonneg)
      (sq_nonneg _))
  fast_energy_gradient := fun t ht v ↦ A.fast_gradient (hd t ht) v
  fast_parameter_bound := hp
  equilibrium_speed_bound := hg

end FrozenFlow
end SlowFast

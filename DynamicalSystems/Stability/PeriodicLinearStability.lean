/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Stability.Floquet
import DynamicalSystems.Mathlib.Analysis.ODE.Duhamel
import DynamicalSystems.Mathlib.Analysis.ODE.GlobalExistenceLinear
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Linear periodic propagation and decay

Continuous periodic coefficients determine a global propagator. Uniqueness
derives the exact period shift. Operator-norm decay of the monodromy powers
then implies decay at all continuous times, including between period samples.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A period of the ODE coefficients is a simultaneous shift period of the propagator. -/
theorem LinearPropagator.hasShiftInvariance_of_periodic
    {L : ℝ → E →L[ℝ] E} {X : ℝ → ℝ → E →L[ℝ] E} {T : ℝ}
    (hX : LinearPropagator L X) (hL : Continuous L) (hp : IsPeriodicOperator L T) :
    HasShiftInvariance X T := by
  intro s t
  ext x
  have ha : IsIntegralCurve (fun r ↦ X (s + T) (r + T) x) (L · ·) := by
    intro r
    have hs : HasDerivAt (fun q : ℝ ↦ q + T) 1 r := (hasDerivAt_id r).add_const T
    have h := (hX.isFundamentalSolution.isIntegralCurve (s + T) x (r + T)).scomp r hs
    simpa [Function.comp_def, hp r] using h
  have he := ha.eq_of_uniformlyLocallyLipschitz (t₀ := s) hL.uniformlyLocallyLipschitz_clm
    (hX.isFundamentalSolution.isIntegralCurve s x) (by simp [hX.initial_apply])
  exact congrFun he t

/-- A continuous periodic family of bounded operators determines a global linear propagator. -/
theorem exists_linearPropagator_of_periodic [CompleteSpace E]
    {L : ℝ → E →L[ℝ] E} {T : ℝ} (hL : Continuous L) (hT : T ≠ 0)
    (hp : IsPeriodicOperator L T) :
    ∃ X : ℝ → ℝ → E →L[ℝ] E, LinearPropagator L X ∧ HasShiftInvariance X T := by
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hT hL).exists_norm_le
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  let f (t : ℝ) (U : E →L[ℝ] E) := L t * U
  have hlip (t : ℝ) : LipschitzWith K (f t) := by
    refine LipschitzWith.of_dist_le_mul fun U V ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    change ‖L t * U - L t * V‖ ≤ (K : ℝ) * ‖U - V‖
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hC _ ⟨t, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
  have hcont : Continuous f.uncurry := (hL.comp continuous_fst).mul continuous_snd
  obtain ⟨Φ, hΦ⟩ := global_existence hlip (C' := 0) (by simp [f]) hcont
  let X (s t : ℝ) := Φ s (ContinuousLinearMap.id ℝ E) t
  have hinit (s : ℝ) : X s s = ContinuousLinearMap.id ℝ E := (hΦ s _).2
  have hderiv (s t : ℝ) : HasDerivAt (X s ·) (L t ∘L X s t) t := (hΦ s _).1 t
  have hX : LinearPropagator L X :=
    ⟨hinit, IsFundamentalSolution.linear_cocycle hL hinit hderiv, hderiv⟩
  exact ⟨X, hX, hX.hasShiftInvariance_of_periodic hL hp⟩

/-- Uniformly over the fractional part of a period, the propagator is bounded by the
norm of the corresponding integer power of the monodromy. -/
theorem LinearPropagator.norm_le_monodromy_pow
    {L : ℝ → E →L[ℝ] E} {X : ℝ → ℝ → E →L[ℝ] E} {T : ℝ}
    (hX : LinearPropagator L X) (hT : 0 < T) (hshift : HasShiftInvariance X T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ≥ 0, ‖X 0 t‖ ≤ C * ‖monodromyOperator X T ^ ⌊t / T⌋₊‖ := by
  have hc : Continuous (X 0 ·) := continuous_iff_continuousAt.mpr fun t ↦
    (hX.hasDerivAt 0 t).continuousAt
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hc).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
  let n := ⌊t / T⌋₊
  let r := t - (n : ℝ) * T
  have hn : (n : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht hT.le)
  have hn' : t / T < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
  have hr : r ∈ Icc 0 T := by
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ hT).mp hn), by
      have hh := (div_lt_iff₀ hT).mp hn'
      dsimp [r]
      linarith⟩
  have he : r + n • T = t := by simp [r, nsmul_eq_mul]
  have hXeq : X 0 t = X 0 r ∘L monodromyOperator X T ^ n :=
    he ▸ monodromy_pow hX hshift n r
  rw [hXeq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right ((hC _ ⟨r, hr, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))

/-- Monodromy decay gives continuous-time operator decay, with no omission
of the times between periods. -/
theorem LinearPropagator.tendsto_zero_of_monodromy_powers
    {L : ℝ → E →L[ℝ] E} {X : ℝ → ℝ → E →L[ℝ] E} {T : ℝ}
    (hX : LinearPropagator L X) (hT : 0 < T) (hshift : HasShiftInvariance X T)
    (hM : Tendsto (fun n : ℕ ↦ ‖monodromyOperator X T ^ n‖) atTop (𝓝 0)) :
    Tendsto (X 0 ·) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hX.norm_le_monodromy_pow hT hshift
  have hfloor : Tendsto (fun t : ℝ ↦ ⌊t / T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT)
  have hlim := (hM.comp hfloor).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ (by simpa using hlim)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hC t ht

section Spectral

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Gelfand's formula bounds the norm of the powers by a decaying geometric
sequence as soon as the spectral radius is strictly below one. -/
theorem tendsto_norm_pow_zero_of_spectralRadius_lt_one (a : A)
    (hρ : spectralRadius ℂ a < 1) :
    Tendsto (fun n : ℕ ↦ ‖a ^ n‖) atTop (𝓝 0) := by
  have hfin : spectralRadius ℂ a ≠ ⊤ := ne_top_of_lt hρ
  have hreal : (spectralRadius ℂ a).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).2 hρ
  obtain ⟨q, hqρ, hq1⟩ := exists_between hreal
  have hq : 0 < q := ENNReal.toReal_nonneg.trans_lt hqρ
  have hρ' : spectralRadius ℂ a < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hq).mpr hqρ
  have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually_lt_const hρ'
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1)
  filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hroot : ‖a ^ n‖ ^ (1 / (n : ℝ)) < q := (ENNReal.ofReal_lt_ofReal_iff hq).mp hn
  have he := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hroot.le n
  rwa [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hnpos.ne'] at he

end Spectral

/-- For a complex-linear monodromy, strict spectral-radius contraction yields
continuous-time decay of the real-time linear propagator. -/
theorem LinearPropagator.tendsto_zero_of_complexMonodromy
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {L : ℝ → V →L[ℝ] V} {X : ℝ → ℝ → V →L[ℝ] V} {T : ℝ}
    (hX : LinearPropagator L X) (hT : 0 < T) (hL : Continuous L)
    (hp : IsPeriodicOperator L T) (M : V →L[ℂ] V)
    (hM : M.restrictScalars ℝ = monodromyOperator X T)
    (hρ : spectralRadius ℂ M < 1) :
    Tendsto (X 0 ·) atTop (𝓝 0) := by
  apply hX.tendsto_zero_of_monodromy_powers hT (hX.hasShiftInvariance_of_periodic hL hp)
  have he (n : ℕ) : (M ^ n).restrictScalars ℝ = (M.restrictScalars ℝ) ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      rfl
  have hnorm (n : ℕ) : ‖monodromyOperator X T ^ n‖ = ‖M ^ n‖ := by
    rw [← hM, ← he, ContinuousLinearMap.norm_restrictScalars]
  simpa only [hnorm] using tendsto_norm_pow_zero_of_spectralRadius_lt_one M hρ

section RealMatrix

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Powers of a real matrix tend to zero if its complexified matrix has spectral radius
strictly below one. This includes non-real eigenvalues and non-diagonalizable matrices. -/
theorem tendsto_realMatrix_pow_zero_of_spectralRadius_lt_one (M : Matrix ι ι ℝ)
    (hρ : spectralRadius ℂ ((RingHom.mapMatrix (algebraMap ℝ ℂ)) M) < 1) :
    Tendsto (fun n : ℕ ↦ M ^ n) atTop (𝓝 0) := by
  let Mc := (RingHom.mapMatrix (algebraMap ℝ ℂ)) M
  have hc : Tendsto (fun n : ℕ ↦ Mc ^ n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_pow_zero_of_spectralRadius_lt_one Mc hρ)
  let re (N : Matrix ι ι ℂ) : Matrix ι ι ℝ := N.map Complex.re
  have hRe : Continuous re := continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply i))
  have hre (n : ℕ) : re (Mc ^ n) = M ^ n := by
    dsimp only [Mc]
    rw [← map_pow]
    ext i j
    exact Complex.ofReal_re ((M ^ n) i j)
  have hz : re 0 = 0 := by
    ext i j
    simp [re]
  simpa only [Function.comp_def, hre, hz] using (hRe.tendsto 0).comp hc

variable [FiniteDimensional ℝ E]

/-- For a real finite-dimensional system it suffices to check the spectral radius
of the monodromy matrix after complexification. -/
theorem LinearPropagator.tendsto_zero_of_monodromy_matrix
    {L : ℝ → E →L[ℝ] E} {X : ℝ → ℝ → E →L[ℝ] E} {T : ℝ}
    (hX : LinearPropagator L X) (hT : 0 < T) (hL : Continuous L)
    (hp : IsPeriodicOperator L T) (b : Module.Basis ι ℝ E)
    (hρ : spectralRadius ℂ ((RingHom.mapMatrix (algebraMap ℝ ℂ))
      (LinearMap.toMatrixAlgEquiv b (monodromyOperator X T).toLinearMap)) < 1) :
    Tendsto (X 0 ·) atTop (𝓝 0) := by
  let M := monodromyOperator X T
  let toMatrix := (LinearMap.toMatrixAlgEquiv b).toRingHom.comp
    (ContinuousLinearMap.toLinearMapRingHom (R₁ := ℝ) (M₁ := E))
  let toOp := ((LinearMap.toMatrixAlgEquiv b).symm.toLinearEquiv.trans
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := E))).toLinearMap
  have hto : Continuous toOp := toOp.continuous_of_finiteDimensional
  have hMn : Tendsto (fun n : ℕ ↦ toMatrix M ^ n) atTop (𝓝 0) :=
    tendsto_realMatrix_pow_zero_of_spectralRadius_lt_one (toMatrix M) hρ
  have hcancel (n : ℕ) : toOp (toMatrix M ^ n) = M ^ n := by
    rw [← map_pow]
    change LinearMap.toContinuousLinearMap
      ((LinearMap.toMatrixAlgEquiv b).symm
        (LinearMap.toMatrixAlgEquiv b (M ^ n).toLinearMap)) = M ^ n
    rw [AlgEquiv.symm_apply_apply]
    rfl
  apply hX.tendsto_zero_of_monodromy_powers hT (hX.hasShiftInvariance_of_periodic hL hp)
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  simpa only [Function.comp_def, hcancel, map_zero] using (hto.tendsto 0).comp hMn

end RealMatrix

/-- The velocity of a periodic orbit solves its variational equation. A continuous
state derivative gives a global variational propagator with the neutral multiplier. -/
theorem IsPeriodicOrbit.exists_linearPropagator_with_multiplier_one [CompleteSpace E]
    {f : E → E} {φ : ℝ → E} {T : ℝ} (hφ : IsPeriodicOrbit f φ T)
    (hf : ContDiff ℝ 1 f) (hn : f (φ 0) ≠ 0) :
    ∃ X : ℝ → ℝ → E →L[ℝ] E,
      LinearPropagator (fun t ↦ fderiv ℝ f (φ t)) X ∧
        HasShiftInvariance X T ∧ IsFloquetMultiplier X T 1 := by
  let L (t : ℝ) := fderiv ℝ f (φ t)
  have hc : Continuous L := (hf.continuous_fderiv (by norm_num)).comp
    (continuous_iff_continuousAt.mpr fun t ↦ (hφ.isIntegralCurve t).continuousAt)
  have hp : IsPeriodicOperator L T := fun t ↦ congrArg (fderiv ℝ f) (hφ.periodic t)
  obtain ⟨X, hX, hshift⟩ := exists_linearPropagator_of_periodic hc hφ.pos_period.ne' hp
  have hv : IsIntegralCurve (fun t ↦ f (φ t)) (L · ·) := by
    intro t
    exact ((hf.differentiable (by norm_num) (φ t)).hasFDerivAt.comp_hasDerivAt t
      (hφ.isIntegralCurve t))
  have he := (hX.isFundamentalSolution.isIntegralCurve 0 (f (φ 0))).eq_of_uniformlyLocallyLipschitz
    (t₀ := 0) hc.uniformlyLocallyLipschitz_clm hv (by simp [hX.initial_apply])
  exact ⟨X, hX, hshift, periodic_orbit_isFloquetMultiplier_one hφ hn (congrFun he T)⟩

/-- The cocycle transfers operator decay at phase zero to every fixed initial time. -/
theorem LinearPropagator.tendsto_zero_at_of_initial
    {L : ℝ → E →L[ℝ] E} {X : ℝ → ℝ → E →L[ℝ] E}
    (hX : LinearPropagator L X) (hlim : Tendsto (X 0 ·) atTop (𝓝 0)) (s : ℝ) :
    Tendsto (X s ·) atTop (𝓝 0) := by
  have he (t : ℝ) : X 0 t * X s 0 = X s t := hX.comp s 0 t
  simpa only [he, zero_mul] using hlim.mul_const (X s 0)

/-- Continuous-time operator decay from an initial time gives Lyapunov stability there.
The finite prefix is controlled by continuity of the propagator. -/
theorem LinearPropagator.isStableOn_of_tendsto_zero
    {L : ℝ → E →L[ℝ] E} {X : ℝ → ℝ → E →L[ℝ] E} {s : ℝ}
    (hX : LinearPropagator L X) (hlim : Tendsto (X s ·) atTop (𝓝 0)) :
    (𝓝 (0 : E)).IsStableOn (fun t x ↦ X s t x) (Ici s) := by
  have hn := tendsto_zero_iff_norm_tendsto_zero.mp hlim
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hn.eventually_lt_const zero_lt_one)
  have hc : Continuous (X s ·) := continuous_iff_continuousAt.mpr fun t ↦
    (hX.hasDerivAt s t).continuousAt
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s) (b := R)).image hc).isBounded.exists_norm_le
  let K := max C 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (t : ℝ) (ht : s ≤ t) : ‖X s t‖ ≤ K := by
    rcases le_total R t with h | h
    · exact (hR t h).le.trans (le_max_right _ _)
    · exact (hC _ ⟨t, ⟨ht, h⟩, rfl⟩).trans (le_max_left _ _)
  rw [Metric.nhds_basis_ball.isStableOn_iff]
  intro ε hε
  refine ⟨ε / K, div_pos hε hK, fun t ht x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  calc
    ‖X s t x‖ ≤ ‖X s t‖ * ‖x‖ := (X s t).le_opNorm x
    _ ≤ K * ‖x‖ := mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
    _ < ε := by linarith [(lt_div_iff₀ hK).mp hx]

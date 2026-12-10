/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Stability.PoincareReturnMap
public import DynamicalSystems.Stability.FlowVariationalPropagator
public import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Compactness.Compact

/-!
# Nonlinear asymptotic orbital stability from transverse monodromy

The transverse return map contracts after finitely many returns under a strict
spectral bound. Return durations stay bounded above and away from zero. Continuity
on each uniformly bounded excursion converts geometric decay on the section into
continuous-time convergence to the orbit, and transfer through the flow covers
initial conditions near every phase of the orbit.
-/

@[expose] public noncomputable section

open Filter Set Function
open scoped Topology ContDiff NNReal BigOperators

namespace Poincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The state-space orbit of a flow through its base point. -/
def trajectorySet (Φ : Flow ℝ E) (x : E) : Set E := range (Φ · x)

/-- Orbital asymptotic stability is Lyapunov stability of the orbit set and convergence
of nearby forward trajectories to that set, without requiring convergence to a fixed phase. -/
def IsOrbitallyAsymptoticallyStable (Φ : Flow ℝ E) (x : E) : Prop :=
  (∀ U ∈ 𝓝ˢ (trajectorySet Φ x),
    ∀ᶠ y in 𝓝ˢ (trajectorySet Φ x), ∀ t ≥ 0, Φ t y ∈ U) ∧
  ∀ᶠ y in 𝓝ˢ (trajectorySet Φ x), Tendsto (Φ · y) atTop (𝓝ˢ (trajectorySet Φ x))

omit [NormedSpace ℝ E] in
private theorem eventually_excursion_mem (Φ : Flow ℝ E) (x : E) {B : ℝ}
    {U : Set E} (hU : U ∈ 𝓝ˢ (trajectorySet Φ x)) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 B, Φ t y ∈ U := by
  obtain ⟨O, hO, hΓO, hOU⟩ := mem_nhdsSet_iff_exists.mp hU
  let F : ℝ × E → E := fun p ↦ Φ p.1 p.2
  have hpre : Icc (0 : ℝ) B ×ˢ ({x} : Set E) ⊆ F ⁻¹' O := by
    rintro ⟨t, y⟩ ⟨_, hy⟩
    change Φ t y ∈ O
    change y ∈ ({x} : Set E) at hy
    rw [mem_singleton_iff.mp hy]
    exact hΓO ⟨t, rfl⟩
  obtain ⟨V, W, _, hW, hBV, hxW, hVW⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (hO.preimage Φ.cont') hpre
  filter_upwards [hW.mem_nhds (hxW (mem_singleton _))] with y hy
  intro t ht
  have h := hVW (show (t, y) ∈ V ×ˢ W from ⟨hBV ht, hy⟩)
  exact hOU h

private theorem exists_sample_interval {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (N : ℕ) {t : ℝ} (ht : a N ≤ t) : ∃ k ≥ N, a k ≤ t ∧ t < a (k + 1) := by
  have hfound : ∃ k : ℕ, t < a (N + k + 1) := by
    have hlarge : ∀ᶠ k in atTop, t < a k := (tendsto_atTop.1 ha (t + 1)).mono
      fun k hk ↦ (lt_add_of_pos_right t zero_lt_one).trans_le hk
    obtain ⟨k, hk, hkt⟩ := ((eventually_ge_atTop (N + 1)).and hlarge).exists
    refine ⟨k - (N + 1), ?_⟩
    rw [show N + (k - (N + 1)) + 1 = k by omega]
    exact hkt
  let n := Nat.find hfound
  refine ⟨N + n, Nat.le_add_right _ _, ?_, Nat.find_spec hfound⟩
  rcases Nat.eq_zero_or_pos n with hz | hn
  · simpa only [hz, add_zero] using ht
  · have hmin : ¬t < a (N + (n - 1) + 1) := Nat.find_min hfound (by omega)
    simpa only [show N + (n - 1) + 1 = N + n by omega] using le_of_not_gt hmin

section Returns

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ E] in
private theorem section_stability (Φ : Flow ℝ E) (x : E) {T : ℝ} (hT : 0 < T)
    (e : H → E) (he₀ : e 0 = x) (he : ContinuousAt e 0) (τ : E → ℝ) (hτ₀ : τ x = T)
    (hτ : ContinuousAt τ x) (P : H → H) (hP₀ : P 0 = 0) {D : H →L[ℝ] H}
    (hP : HasStrictFDerivAt P D 0) (hpow : Tendsto (fun n : ℕ ↦ D ^ n) atTop (𝓝 0))
    (hret : ∀ᶠ z : H in 𝓝 (0 : H), Φ (τ (e z)) (e z) = e (P z))
    {U : Set E} (hU : U ∈ 𝓝ˢ (trajectorySet Φ x)) :
    ∀ᶠ z : H in 𝓝 (0 : H), (∀ t ≥ 0, Φ t (e z) ∈ U) ∧
      Tendsto (Φ · (e z)) atTop (𝓝ˢ (trajectorySet Φ x)) := by
  obtain ⟨n, r, c, hn, hr, hc, _, _, _, hgeom⟩ :=
    exists_contracting_iterate hP₀ hP hpow (univ_mem : univ ∈ 𝓝 (0 : H))
  let C := P^[n]
  let btime (k : ℕ) (z : H) := ∑ i ∈ Finset.range k, τ (e ((P^[i]) z))
  have heP (k : ℕ) : Tendsto (P^[k]) (𝓝 (0 : H)) (𝓝 0) := by
    simpa only [Function.iterate_fixed hP₀] using (hP.iterate hP₀ k).continuousAt.tendsto
  have hblock (k : ℕ) : ∀ᶠ z : H in 𝓝 (0 : H), Φ (btime k z) (e z) = e ((P^[k]) z) := by
    induction k with
    | zero => exact Eventually.of_forall fun z ↦ by simp [btime, Φ.map_zero_apply]
    | succ k ih =>
      filter_upwards [ih, (heP k).eventually hret] with z h₁ h₂
      have ht : btime (k + 1) z = btime k z + τ (e ((P^[k]) z)) := Finset.sum_range_succ _ _
      rw [ht, add_comm, Φ.map_add, h₁, h₂, Function.iterate_succ_apply']
  have hbtime (k : ℕ) : ContinuousAt (btime k) (0 : H) := by
    induction k with
    | zero => simpa [btime] using (continuousAt_const (x := (0 : H)) (y := (0 : ℝ)))
    | succ k ih =>
      have hp := (hP.iterate hP₀ k).continuousAt
      have he' : ContinuousAt e ((P^[k]) 0) := by simpa only [Function.iterate_fixed hP₀] using he
      have hτ' : ContinuousAt τ ((e ∘ P^[k]) 0) := by
        simpa only [Function.comp_apply, Function.iterate_fixed hP₀, he₀] using hτ
      simpa only [btime, Finset.sum_range_succ, Pi.add_def, Function.comp_def] using
        ih.add (hτ'.comp (he'.comp hp))
  have hb₀ : btime n 0 = n * T := by simp [btime, Function.iterate_fixed hP₀, he₀, hτ₀]
  let a := (n : ℝ) * T / 2
  let B := (n : ℝ) * T * 2
  have ha : 0 < a := div_pos (mul_pos (by exact_mod_cast hn) hT) (by norm_num)
  have hb : a < btime n 0 ∧ btime n 0 < B := by
    have hp : 0 < (n : ℝ) * T := mul_pos (by exact_mod_cast hn) hT
    rw [hb₀]
    dsimp [a, B]
    constructor <;> linarith
  have hbound : ∀ᶠ z in 𝓝 (0 : H), btime n z ∈ Ioo a B :=
    (hbtime n).eventually_mem (Ioo_mem_nhds hb.1 hb.2)
  have hex : ∀ᶠ z in 𝓝 (0 : H), ∀ t ∈ Icc 0 B, Φ t (e z) ∈ U := by
    have he' : Tendsto e (𝓝 0) (𝓝 x) := by simpa only [he₀] using he.tendsto
    exact he'.eventually (eventually_excursion_mem Φ x hU)
  let Good := {z : H | z ∈ Metric.ball 0 r ∧ btime n z ∈ Ioo a B ∧
    Φ (btime n z) (e z) = e (C z) ∧ ∀ t ∈ Icc 0 B, Φ t (e z) ∈ U}
  have hGood : Good ∈ 𝓝 (0 : H) := by
    filter_upwards [Metric.ball_mem_nhds (0 : H) hr, hbound, hblock n, hex] with z hz h₁ h₂ h₃
    exact ⟨hz, h₁, h₂, h₃⟩
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hGood
  filter_upwards [Metric.ball_mem_nhds (0 : H) hR] with z hz
  let w (k : ℕ) := (C^[k]) z
  have hgeom' := hgeom z (hsub hz).1
  have hw (k : ℕ) : w k ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    exact ((hgeom' k).trans (mul_le_of_le_one_left (norm_nonneg z)
      (pow_le_one₀ c.coe_nonneg (by exact_mod_cast hc.le)))).trans_lt hz
  have hwtend : Tendsto w atTop (𝓝 0) := by
    apply squeeze_zero_norm hgeom'
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one c.coe_nonneg (by exact_mod_cast hc)).mul_const ‖z‖
  let aTime : ℕ → ℝ := Nat.rec 0 fun k d ↦ d + btime n (w k)
  have haTime (k : ℕ) : aTime (k + 1) = aTime k + btime n (w k) := rfl
  have hat (k : ℕ) : (k : ℝ) * a ≤ aTime k := by
    induction k with
    | zero => simp [aTime]
    | succ k ih =>
      have hb₁ := (hsub (hw k)).2.1.1
      rw [Nat.cast_succ, add_mul, one_mul, haTime]
      linarith
  have hTimeInf : Tendsto aTime atTop atTop := by
    apply tendsto_atTop_mono hat
    exact tendsto_natCast_atTop_atTop.atTop_mul_const ha
  have hTime (k : ℕ) : Φ (aTime k) (e z) = e (w k) := by
    induction k with
    | zero => simp [aTime, w, Φ.map_zero_apply]
    | succ k ih =>
      rw [haTime, add_comm, Φ.map_add, ih, (hsub (hw k)).2.2.1]
      simp only [w, Function.iterate_succ_apply']
  constructor
  · intro t ht
    obtain ⟨k, _, hleft, hright⟩ := exists_sample_interval hTimeInf 0 ht
    have hex' := (hsub (hw k)).2.2.2 (t - aTime k)
      ⟨by linarith, by linarith [haTime k, (hsub (hw k)).2.1.2]⟩
    simpa only [Function.comp_def, ← hTime k, ← Φ.map_add, sub_add_cancel] using hex'
  · apply tendsto_def.mpr
    intro V hV
    have hed : Tendsto e (𝓝 0) (𝓝 x) := by simpa only [he₀] using he.tendsto
    obtain ⟨K, hK⟩ := eventually_atTop.1
      ((hed.comp hwtend).eventually (eventually_excursion_mem Φ x (B := B) hV))
    filter_upwards [eventually_ge_atTop (aTime K)] with t ht
    change Φ t (e z) ∈ V
    obtain ⟨k, hk, hleft, hright⟩ := exists_sample_interval hTimeInf K ht
    have hex' := hK k hk (t - aTime k)
      ⟨by linarith, by linarith [haTime k, (hsub (hw k)).2.1.2]⟩
    simpa only [Function.comp_def, ← hTime k, ← Φ.map_add, sub_add_cancel] using hex'

end Returns

private theorem tendsto_transverse_powers {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (D : H →L[ℝ] H)
    (hD : spectralRadius ℂ ((LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ H)
      D.toLinearMap).map (algebraMap ℝ ℂ)) < 1) : Tendsto (fun n : ℕ ↦ D ^ n) atTop (𝓝 0) := by
  let b := Module.finBasis ℝ H
  let M := LinearMap.toMatrixAlgEquiv b D.toLinearMap
  let toOp := LinearMap.toContinuousLinearMap.comp (LinearMap.toMatrixAlgEquiv b).symm.toLinearMap
  have hto : Continuous toOp := toOp.continuous_of_finiteDimensional
  have hlim := tendsto_realMatrix_pow_zero_of_spectralRadius_lt_one M hD
  have hcancel (n : ℕ) : toOp (M ^ n) = D ^ n := by
    rw [show M ^ n = LinearMap.toMatrixAlgEquiv b (D ^ n).toLinearMap by
      rw [ContinuousLinearMap.toLinearMap_pow, map_pow]]
    change LinearMap.toContinuousLinearMap
      ((LinearMap.toMatrixAlgEquiv b).symm
        (LinearMap.toMatrixAlgEquiv b (D ^ n).toLinearMap)) = D ^ n
    rw [AlgEquiv.symm_apply_apply]
    rfl
  simpa only [Function.comp_def, hcancel, map_zero] using (hto.tendsto 0).comp hlim

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A periodic orbit of the actual flow is asymptotically orbitally stable when
the powers of its projected variational monodromy converge to zero. -/
theorem isOrbitallyAsymptoticallyStable_of_transverse_power_decay
    (Φ : Flow ℝ E) {f : E → E} (hf : ContDiff ℝ 1 f)
    (hsol : ∀ y, IsIntegralCurve (Φ · y) (fun _ ↦ f))
    (x : E) {T : ℝ} (hT : 0 < T) (hperiod : Φ T x = x)
    {X : ℝ → ℝ → E →L[ℝ] E} (hX : LinearPropagator (fun t ↦ fderiv ℝ f (Φ t x)) X)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ (f x) = 1)
    (hstable : Tendsto (fun n : ℕ ↦ transverseOperator ℓ (f x) hℓ
      (monodromyOperator X T) ^ n) atTop (𝓝 0)) : IsOrbitallyAsymptoticallyStable Φ x := by
  let M := monodromyOperator X T
  have hM : HasFDerivAt (Φ T) M x := (flow_spatial_derivative_eq_propagator Φ hf hsol x hX T).2
  have hD := hasStrictFDerivAt_flow_joint Φ (flow_contDiffAt_joint Φ hf hsol x hX T) hM
    (by simpa only [hperiod] using hsol x T)
  obtain ⟨τ, P, hτ₀, hτD, hhit, hP₀, hP, hret⟩ :=
    exists_affine_return_map Φ x T M ℓ (f x) hℓ hperiod hD
  let e (z : ℓ.ker) := x + (z : E)
  have he₀ : e 0 = x := by simp [e]
  have he : ContinuousAt e 0 := (continuous_const.add continuous_subtype_val).continuousAt
  have htau : ContinuousAt τ x := hτD.continuousAt
  have hnear (U : Set E) (hU : U ∈ 𝓝ˢ (trajectorySet Φ x)) :
      ∀ᶠ y in 𝓝 x, (∀ t ≥ 0, Φ t y ∈ U) ∧
        Tendsto (Φ · y) atTop (𝓝ˢ (trajectorySet Φ x)) := by
    let Q (y : E) := sectionProjection ℓ (f x) hℓ (Φ (τ y) y - x)
    have hQ : ContinuousAt Q x := (sectionProjection ℓ (f x) hℓ).continuous.continuousAt.comp
      ((Φ.cont'.continuousAt.comp (htau.prodMk continuousAt_id)).sub continuousAt_const)
    have hQ₀ : Q x = 0 := by simp [Q, hτ₀, hperiod]
    have hQ' : Tendsto Q (𝓝 x) (𝓝 0) := by simpa only [hQ₀] using hQ.tendsto
    have hτbound : ∀ᶠ y in 𝓝 x, τ y ∈ Ioo 0 (T + 1) := by
      apply htau.eventually_mem
      rw [hτ₀]
      exact Ioo_mem_nhds hT (by linarith)
    have hsection := section_stability Φ x hT e he₀ he τ hτ₀ htau P hP₀ hP hstable hret hU
    filter_upwards [hτbound, hhit, hQ'.eventually hsection,
      eventually_excursion_mem Φ x (B := T + 1) hU] with y hy hhy ⟨hstay, hconv⟩ hexcursion
    have hyhit : Φ (τ y) y = e (Q y) := by
      change Φ (τ y) y = x + (sectionProjection ℓ (f x) hℓ (Φ (τ y) y - x) : E)
      rw [sectionProjection_coe, hhy, zero_smul, sub_zero]
      abel
    have heq (s : ℝ) : Φ s y = Φ (s - τ y) (e (Q y)) := by
      rw [← hyhit, ← Φ.map_add, sub_add_cancel]
    exact ⟨fun s hs ↦ if h : s ≤ τ y then hexcursion s ⟨hs, h.trans hy.2.le⟩ else
      heq s ▸ hstay (s - τ y) (by linarith),
      (hconv.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).congr (fun s ↦ (heq s).symm)⟩
  have hext (U : Set E) (hU : U ∈ 𝓝ˢ (trajectorySet Φ x)) :
      ∀ᶠ y in 𝓝ˢ (trajectorySet Φ x), (∀ t ≥ 0, Φ t y ∈ U) ∧
        Tendsto (Φ · y) atTop (𝓝ˢ (trajectorySet Φ x)) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro _ ⟨s, rfl⟩
    have hp : Periodic (Φ · x) T := by
      intro t
      change Φ (t + T) x = Φ t x
      rw [Φ.map_add, hperiod]
    obtain ⟨n, hn⟩ := exists_nat_gt (-s / T)
    let b := s + n • T
    have hb : 0 ≤ b := by
      dsimp [b]
      rw [nsmul_eq_mul]
      have hh := (div_lt_iff₀ hT).mp hn
      linarith
    have hbx : Φ b x = Φ s x := (hp.nsmul n) s
    have hpre : Tendsto (Φ (-b)) (𝓝 (Φ s x)) (𝓝 x) := by
      rw [← hbx]
      have h := ((Φ.continuous_toFun (-b)).continuousAt (x := Φ b x)).tendsto
      simpa only [← Φ.map_add, neg_add_cancel, Φ.map_zero_apply] using h
    filter_upwards [hpre.eventually (hnear U hU)] with y ⟨hstay, hconv⟩
    have heq (t : ℝ) : Φ (t + b) (Φ (-b) y) = Φ t y := by
      rw [← Φ.map_add, add_neg_cancel_right]
    exact ⟨fun t ht ↦ heq t ▸ hstay (t + b) (add_nonneg ht hb),
      (hconv.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).congr heq⟩
  exact ⟨fun U hU ↦ (hext U hU).mono fun _ h ↦ h.1,
    (hext univ univ_mem).mono fun _ h ↦ h.2⟩

/-- A periodic orbit of the actual flow is asymptotically orbitally stable if the
projected variational monodromy has spectral radius below one. The section normal
is normalized against the nonzero orbit velocity. -/
theorem isOrbitallyAsymptoticallyStable_of_transverse_spectralRadius
    (Φ : Flow ℝ E) {f : E → E} (hf : ContDiff ℝ 1 f)
    (hsol : ∀ y, IsIntegralCurve (Φ · y) (fun _ ↦ f))
    (x : E) {T : ℝ} (hT : 0 < T) (hperiod : Φ T x = x)
    {X : ℝ → ℝ → E →L[ℝ] E} (hX : LinearPropagator (fun t ↦ fderiv ℝ f (Φ t x)) X)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ (f x) = 1)
    (hstable : spectralRadius ℂ ((LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ ℓ.ker)
      (transverseOperator ℓ (f x) hℓ (monodromyOperator X T)).toLinearMap).map
        (algebraMap ℝ ℂ)) < 1) : IsOrbitallyAsymptoticallyStable Φ x :=
  isOrbitallyAsymptoticallyStable_of_transverse_power_decay Φ hf hsol x hT hperiod hX ℓ hℓ
    (tendsto_transverse_powers _ hstable)

end Poincare

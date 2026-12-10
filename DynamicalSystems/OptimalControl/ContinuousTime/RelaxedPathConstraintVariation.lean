/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.CompactOccupationMayerPMP

/-! Actual first variations for finite mixtures of arbitrary compact-control laws. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory ProbabilityTheory DynamicalSystems ContinuousLinearMap
open scoped BoundedContinuousFunction Topology Interval NNReal

namespace OptimalControl

variable {E W U : Type*} [MeasurableSpace U] {T : ℝ}

/-- The clamped-time conditional average of a state field or derivative. -/
def relaxedPathField (hT : 0 < T) (F : E → U → W) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [StandardBorelSpace U] [Nonempty U]
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) (s : ℝ) (x : E) : W :=
  ∫ u, F x u ∂ρ.kernel (projIcc 0 T hT.le s)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MetricSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

omit [MeasurableSpace U] [CompleteSpace E] [BorelSpace U] [Nonempty U] in
private theorem relaxedPathField_tubeBound
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (γ : C(Icc 0 T, E)) :
    ∃ B ≥ 0, ∀ s : ControlTime T, ∀ x ∈ Metric.ball (γ s) 1, ∀ u,
      ‖F x u‖ ≤ B ∧ ‖DF x u‖ ≤ B := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn γ.continuous.continuousOn
  have hK := (isCompact_closedBall (0 : E) (R + 1)).prod (isCompact_univ (X := U))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hDF.continuousOn
  refine ⟨max C (max D 0), (le_max_right D 0).trans (le_max_right C _), ?_⟩
  intro s x hx u
  have hx' : x ∈ Metric.closedBall (0 : E) (R + 1) := by
    have hh : ‖x - γ s‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx'' := norm_add_le (x - γ s) (γ s)
    rw [sub_add_cancel] at hx''
    linarith [hR s (mem_univ s)]
  exact ⟨(hC (x,u) ⟨hx', mem_univ u⟩).trans (le_max_left _ _),
    (hD (x,u) ⟨hx', mem_univ u⟩).trans ((le_max_left _ _).trans (le_max_right C _))⟩

variable {K : Type*}

set_option maxHeartbeats 650000 in
-- Signed finite mixtures have a differentiable solution map at the reference path.
/-- A signed finite family of compact-control laws and affine initial values has
a local solution map with a strictly differentiable Volterra response. -/
theorem exists_relaxedPath_signedMixture_initialFirstVariation (hT : 0 < T)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (γ : C(Icc 0 T, E)) (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (hγ : IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
      (BoundedContinuousFunction.mkOfCompact γ) ρ)
    (I : Finset K) (σ : K → RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (J : EuclideanSpace ℝ I →L[ℝ] E) :
    let x₀ := γ (timeZero T hT.le)
    let avg := relaxedPathField hT F ρ
    let cmp := fun i s x ↦ relaxedPathField hT F (σ i) s x - avg s x
    let A := fun s ↦ relaxedPathField hT DF ρ s (γ (projIcc 0 T hT.le s))
    ∃ (solve : EuclideanSpace ℝ I → C(Icc 0 T, E))
      (Dsolve : EuclideanSpace ℝ I →L[ℝ] C(Icc 0 T, E)),
      solve 0 = γ ∧ HasStrictFDerivAt solve Dsolve 0 ∧
      (∀ᶠ θ in 𝓝 0, IsCaratheodorySolutionOn (fun t ↦ solve θ (projIcc 0 T hT.le t))
        (fun s x ↦ signedMixtureDynamics I avg cmp s (θ, x)) 0 (x₀ + J θ) (Icc 0 T)) ∧
      ∀ (η : EuclideanSpace ℝ I) (t : Icc (0 : ℝ) T),
        Dsolve η t = J η + ∫ s in 0..(t : ℝ), A s (Dsolve η (projIcc 0 T hT.le s)) +
          ∑ i : I, EuclideanSpace.proj i η • cmp i s (γ (projIcc 0 T hT.le s)) := by
  intro x₀ avg cmp A
  let dAvg := relaxedPathField hT DF ρ
  let dCmp (i : K) (s : ℝ) (x : E) := relaxedPathField hT DF (σ i) s x - dAvg s x
  let proj := projIcc 0 T hT.le
  have hInt (τ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
      (γ' : C(Icc 0 T, E)) :
      IntervalIntegrable (fun s ↦ relaxedPathField hT F τ s (γ' (proj s))) volume 0 T :=
    intervalIntegrable_relaxed_average hT hF τ γ'
  have hIntD (τ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
      (γ' : C(Icc 0 T, E)) :
      IntervalIntegrable (fun s ↦ relaxedPathField hT DF τ s (γ' (proj s))) volume 0 T :=
    intervalIntegrable_relaxed_average hT hDF τ γ'
  have hderAvg (τ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
      (s : ℝ) (x : E) :
      HasFDerivAt (relaxedPathField hT F τ s) (relaxedPathField hT DF τ s x) x :=
    hasFDerivAt_relaxed_average (τ.kernel (proj s)) hF hDF hder x
  have hcontD (τ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) (s : ℝ) :
      Continuous (relaxedPathField hT DF τ s) :=
    continuous_relaxed_average (τ.kernel (proj s)) hDF
  obtain ⟨B, hB₀, hB⟩ := relaxedPathField_tubeBound hF hDF γ
  have hb (τ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
      (s : ℝ) (x : E) (hx : x ∈ Metric.ball (γ (proj s)) 1) :
      ‖relaxedPathField hT F τ s x‖ ≤ B ∧ ‖relaxedPathField hT DF τ s x‖ ≤ B :=
    ⟨norm_relaxed_average_le (τ.kernel (proj s)) (fun u ↦ (hB (proj s) x hx u).1),
      norm_relaxed_average_le (τ.kernel (proj s)) (fun u ↦ (hB (proj s) x hx u).2)⟩
  have hz : IsCaratheodorySolutionOn (fun s ↦ γ (proj s)) avg 0 x₀ (Icc 0 T) :=
    (isRelaxedTrajectory_iff_caratheodory hT hF ρ γ x₀).mp hγ
  have hSmooth : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      let W := Metric.ball (γ (proj s)) 1
      ContinuousOn (dAvg s) W ∧
        (∀ x ∈ W, HasFDerivAt (avg s) (dAvg s x) x ∧ ‖dAvg s x‖ ≤ 2 * B) ∧
        ∀ i : I, ContinuousOn (dCmp i s) W ∧
          ∀ x ∈ W, HasFDerivAt (cmp i s) (dCmp i s x) x ∧
            ‖dCmp i s x‖ ≤ 2 * B ∧ ‖cmp i s x‖ ≤ 2 * B := by
    filter_upwards with s
    refine ⟨(hcontD ρ s).continuousOn, fun x hx ↦ ⟨hderAvg ρ s x,
      (hb ρ s x hx).2.trans (by linarith)⟩, ?_⟩
    intro i
    refine ⟨((hcontD (σ i) s).sub (hcontD ρ s)).continuousOn, fun x hx ↦
      ⟨(hderAvg (σ i) s x).sub (hderAvg ρ s x), ?_, ?_⟩⟩
    · exact (norm_sub_le _ _).trans (by linarith [(hb (σ i) s x hx).2, (hb ρ s x hx).2])
    · exact (norm_sub_le _ _).trans (by linarith [(hb (σ i) s x hx).1, (hb ρ s x hx).1])
  exact exists_signedMixture_initialFirstVariation hT.le I J γ avg cmp dAvg dCmp hz (hInt ρ)
    (fun i ζ ↦ (hInt (σ i) ζ).sub (hInt ρ ζ)) (hIntD ρ)
    (fun i ζ ↦ (hIntD (σ i) ζ).sub (hIntD ρ ζ)) 1 zero_lt_one (fun _ ↦ 2 * B)
    intervalIntegrable_const (Eventually.of_forall fun _ ↦ mul_nonneg (by norm_num) hB₀)
    hSmooth


/-- A finite family of compact-control laws gives a strictly differentiable
local solution map for their signed mixture extension. At each coordinate the
first variation is the Volterra response to the corresponding field difference. -/
theorem exists_relaxedPath_signedMixture_firstVariation (hT : 0 < T)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (γ : C(Icc 0 T, E)) (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (hγ : IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
      (BoundedContinuousFunction.mkOfCompact γ) ρ)
    (I : Finset K) (σ : K → RelaxedControl (ControlTime T) U (horizonProbability T hT)) :
    let x₀ := γ (timeZero T hT.le)
    let avg := relaxedPathField hT F ρ
    let cmp := fun i s x ↦ relaxedPathField hT F (σ i) s x - avg s x
    let A := fun s ↦ relaxedPathField hT DF ρ s (γ (projIcc 0 T hT.le s))
    ∃ (solve : EuclideanSpace ℝ I → C(Icc 0 T, E))
      (Dsolve : EuclideanSpace ℝ I →L[ℝ] C(Icc 0 T, E)),
      solve 0 = γ ∧ HasStrictFDerivAt solve Dsolve 0 ∧
      (∀ᶠ θ in 𝓝 0, IsCaratheodorySolutionOn (fun t ↦ solve θ (projIcc 0 T hT.le t))
        (fun s x ↦ signedMixtureDynamics I avg cmp s (θ, x)) 0 x₀ (Icc 0 T)) ∧
      ∀ (η : EuclideanSpace ℝ I) (t : Icc (0 : ℝ) T),
        Dsolve η t = ∫ s in 0..(t : ℝ), A s (Dsolve η (projIcc 0 T hT.le s)) +
          ∑ i : I, EuclideanSpace.proj i η • cmp i s (γ (projIcc 0 T hT.le s)) := by
  simpa only [zero_apply, zero_add, add_zero] using
    exists_relaxedPath_signedMixture_initialFirstVariation hT hF hDF hder γ ρ hγ I σ 0


omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Convex mixtures of fixed-horizon laws give the corresponding average fields
almost everywhere along any continuous path. -/
theorem exists_relaxedPath_average_mix (hT : 0 < T)
    {F : E → U → E} (hF : Continuous (Function.uncurry F))
    (ρ σ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ τ : RelaxedControl (ControlTime T) U (horizonProbability T hT),
      ∀ γ : C(Icc 0 T, E), ∀ᵐ s ∂volume.restrict (Ioc 0 T),
        relaxedPathField hT F τ s (γ (projIcc 0 T hT.le s)) =
          a • relaxedPathField hT F ρ s (γ (projIcc 0 T hT.le s)) +
          b • relaxedPathField hT F σ s (γ (projIcc 0 T hT.le s)) := by
  let w : Bool → ℝ := fun i ↦ ite i b a
  let k : Bool → RelaxedControl (ControlTime T) U (horizonProbability T hT) :=
    fun i ↦ ite i σ ρ
  have hw (i : Bool) : 0 ≤ w i := by cases i <;> simpa [w]
  have hs : ∑ i, w i = 1 := by simpa [Fintype.sum_bool, w, add_comm] using hab
  refine ⟨RelaxedControl.finiteMixture w hw hs k, fun γ ↦ ?_⟩
  have hInt : ∀ t : ControlTime T, ∀ i, Integrable (fun u ↦ F (γ t) u) ((k i).kernel t) := by
    intro t i
    exact (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq := RelaxedControl.average_finiteMixture_ae w hw hs k (fun t u ↦ F (γ t) u)
    (Eventually.of_forall hInt)
  have heq' := ae_horizonProbability_clamp hT heq
  filter_upwards [heq'] with s hs
  simpa [relaxedPathField, Fintype.sum_bool, w, k, add_comm] using hs

set_option maxHeartbeats 550000 in
-- Converting signed Volterra solutions to occupation trajectories needs clamped integrals.
/-- A compact-control radial law variation can be combined with an affine
variation of the initial state. -/
theorem exists_relaxedPath_radial_initialFirstVariation (hT : 0 < T)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (γ : C(Icc 0 T, E)) (ρ σ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (hγ : IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
      (BoundedContinuousFunction.mkOfCompact γ) ρ) (x₀dir : E) :
    let x₀ := γ (timeZero T hT.le)
    let avg := relaxedPathField hT F ρ
    let cmp := fun s x ↦ relaxedPathField hT F σ s x - avg s x
    let A := fun s ↦ relaxedPathField hT DF ρ s (γ (projIcc 0 T hT.le s))
    ∃ (solve : ℝ → C(Icc 0 T, E)) (v : C(Icc 0 T, E)),
      solve 0 = γ ∧ HasDerivAt solve v 0 ∧
      (∀ᶠ h in 𝓝[Ioi 0] 0, ∃ τ, IsRelaxedTrajectory hT (fun _ ↦ F) (x₀ + h • x₀dir)
        (BoundedContinuousFunction.mkOfCompact (solve h)) τ) ∧
      ∀ t : Icc (0 : ℝ) T, v t = x₀dir + ∫ s in 0..(t : ℝ), A s (v (projIcc 0 T hT.le s)) +
        cmp s (γ (projIcc 0 T hT.le s)) := by
  intro x₀ avg cmp A
  let I : Finset PUnit.{1} := Finset.univ
  let e : I := ⟨PUnit.unit, Finset.mem_univ _⟩
  let : Unique I := ⟨⟨e⟩, fun i ↦ Subsingleton.elim i e⟩
  let basis : EuclideanSpace ℝ I := EuclideanSpace.single e 1
  let emb : ℝ →L[ℝ] EuclideanSpace ℝ I := (1 : ℝ →L[ℝ] ℝ).smulRight basis
  have hemb (h : ℝ) : emb h = h • basis := by simp [emb]
  have hcoord (i : I) (h : ℝ) : EuclideanSpace.proj i (emb h) = h := by
    have he : i = e := Subsingleton.elim _ _
    subst i
    rw [hemb, map_smul]
    have hbasis : EuclideanSpace.proj e basis = 1 := by
      have hs := PiLp.single_apply 2 ℝ e (1 : ℝ) e
      simp only [ite_true, eq_self] at hs
      exact hs
    simp [hbasis]
  let J : EuclideanSpace ℝ I →L[ℝ] E := (EuclideanSpace.proj e).smulRight x₀dir
  have hJ (h : ℝ) : J (emb h) = h • x₀dir := by
    change EuclideanSpace.proj e (emb h) • x₀dir = _
    rw [hcoord]
  obtain ⟨solve, Dsolve, hbase, hD, hactual, hlin⟩ :=
    exists_relaxedPath_signedMixture_initialFirstVariation hT hF hDF hder γ ρ hγ I (fun _ ↦ σ) J
  have he : emb 0 = 0 := map_zero _
  have hd : HasDerivAt (solve ∘ emb) (Dsolve basis) 0 := by
    apply ((he.symm ▸ hD.hasFDerivAt).comp 0 emb.hasFDerivAt).hasDerivAt.congr_deriv
    simp [hemb]
  refine ⟨solve ∘ emb, Dsolve basis, by simp [he, hbase], hd, ?_, ?_⟩
  · have hp : ∀ᶠ h in 𝓝[Ioi (0 : ℝ)] 0, h ∈ Ioi 0 := self_mem_nhdsWithin
    have hs : ∀ᶠ h in 𝓝[Ioi (0 : ℝ)] 0, 0 ≤ h := hp.mono fun _ hx ↦ le_of_lt hx
    have hb : ∀ᶠ h in 𝓝[Ioi (0 : ℝ)] 0, h < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    have hact : ∀ᶠ h in 𝓝[Ioi (0 : ℝ)] 0,
        IsCaratheodorySolutionOn (fun t ↦ solve (emb h) (projIcc 0 T hT.le t))
          (fun s x ↦ signedMixtureDynamics I avg (fun _ ↦ cmp) s (emb h, x))
          0 (x₀ + h • x₀dir) (Icc 0 T) := by
      have ht : Tendsto emb (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
        have hce : ContinuousAt emb (0 : ℝ) := emb.continuous.continuousAt
        rw [← he]
        exact hce.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [hJ] using ht.eventually hactual
    filter_upwards [hs, hb, hact] with h hh hh' ha
    obtain ⟨τ, hτ⟩ := exists_relaxedPath_average_mix hT hF ρ σ (sub_nonneg.mpr hh'.le) hh
      (sub_add_cancel 1 h)
    refine ⟨τ, (isRelaxedTrajectory_iff_caratheodory hT hF τ (solve (emb h))
      (x₀ + h • x₀dir)).mpr ?_⟩
    intro t ht
    rw [ha t ht, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc le_rfl ht.2))
      (hτ (solve (emb h)))] with s hst
    rw [show (∫ u, F (solve (emb h) (projIcc 0 T hT.le s)) u
        ∂τ.kernel (projIcc 0 T hT.le s)) = _ from hst]
    rw [signedMixtureDynamics, Fintype.sum_unique, hcoord]
    simp only [avg, cmp, sub_smul, one_smul, smul_sub]
    abel
  · intro t
    have hb : EuclideanSpace.proj e basis = 1 := by
      simpa [hemb] using hcoord e 1
    have hJ₁ : J basis = x₀dir := by
      change EuclideanSpace.proj e basis • x₀dir = _
      rw [hb, one_smul]
    rw [hlin basis t, hJ₁]
    congr 1
    congr 1
    funext s
    rw [Fintype.sum_unique, show (default : I) = e from Subsingleton.elim _ _, hb, one_smul]

/-- Each compact-control comparison law generates an actual one-sided first
variation through mixtures with the reference law. -/
theorem exists_relaxedPath_radial_firstVariation (hT : 0 < T)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (γ : C(Icc 0 T, E)) (ρ σ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (hγ : IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
      (BoundedContinuousFunction.mkOfCompact γ) ρ) :
    let x₀ := γ (timeZero T hT.le)
    let avg := relaxedPathField hT F ρ
    let cmp := fun s x ↦ relaxedPathField hT F σ s x - avg s x
    let A := fun s ↦ relaxedPathField hT DF ρ s (γ (projIcc 0 T hT.le s))
    ∃ (solve : ℝ → C(Icc 0 T, E)) (v : C(Icc 0 T, E)),
      solve 0 = γ ∧ HasDerivAt solve v 0 ∧
      (∀ᶠ h in 𝓝[Ioi 0] 0, ∃ τ, IsRelaxedTrajectory hT (fun _ ↦ F) x₀
        (BoundedContinuousFunction.mkOfCompact (solve h)) τ) ∧
      ∀ t : Icc (0 : ℝ) T, v t = ∫ s in 0..(t : ℝ), A s (v (projIcc 0 T hT.le s)) +
        cmp s (γ (projIcc 0 T hT.le s)) := by
  simpa only [smul_zero, add_zero, zero_add] using
    exists_relaxedPath_radial_initialFirstVariation hT hF hDF hder γ ρ σ hγ 0

end OptimalControl

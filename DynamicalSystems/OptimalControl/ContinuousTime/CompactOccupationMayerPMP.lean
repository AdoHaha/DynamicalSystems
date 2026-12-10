/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.CompactRelaxedField
public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedMixture
public import DynamicalSystems.OptimalControl.ContinuousTime.SignedMixtureMayerComparison

/-!
# Compact occupation-control Mayer necessity

Actual optimality over occupation-measure trajectories supplies the finite
simplex comparisons in the free-initial-state Mayer multiplier theorem.
-/

public section

open Set Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction ContDiff RealInnerProductSpace Topology

namespace OptimalControl

variable {E M U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

omit [MeasurableSpace U] [BorelSpace U] [Nonempty U] in
private theorem occupationMayer_uniform_envelope {T : ℝ}
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (γ : C(Icc 0 T, E)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ControlTime T, ∀ x ∈ Metric.ball (γ s) 1, ∀ u,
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
    calc
      ‖x‖ = ‖(x - γ s) + γ s‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - γ s‖ + ‖γ s‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add hh.le (hR s (mem_univ _))
      _ = R + 1 := add_comm _ _
  exact ⟨(hC (x,u) ⟨hx', mem_univ u⟩).trans (le_max_left _ _),
    (hD (x,u) ⟨hx', mem_univ u⟩).trans ((le_max_left _ _).trans (le_max_right C _))⟩

set_option maxHeartbeats 600000 in
-- The finite simplex comparison instantiates several levels of dependent data.
/-- Derive the adjoint, endpoint transversality, and the integrated Hamiltonian
comparison against every relaxed law from optimality over actual occupation
trajectories and a regular endpoint equality. Initial states vary in an
arbitrary open subset, so the result applies to positive duration coordinates. -/
theorem exists_compactOccupationMayerPMP {T : ℝ} (hT : 0 < T)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (γ : C(Icc 0 T, E))
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (S : Set E) (hS : IsOpen S) (hxS : γ (timeZero T hT.le) ∈ S)
    (Φ : E × E → ℝ) (G : E × E → M) (DΦ : E × E →L[ℝ] ℝ) (DG : E × E →L[ℝ] M)
    (hsol : IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
      (BoundedContinuousFunction.mkOfCompact γ) ρ)
    (hΦ : ContDiffAt ℝ 1 Φ (γ (timeZero T hT.le), γ (timeEnd T hT.le)))
    (hG : ContDiffAt ℝ 1 G (γ (timeZero T hT.le), γ (timeEnd T hT.le)))
    (hΦ' : HasFDerivAt Φ DΦ (γ (timeZero T hT.le), γ (timeEnd T hT.le)))
    (hG' : HasFDerivAt G DG (γ (timeZero T hT.le), γ (timeEnd T hT.le)))
    (hregular : Function.Surjective DG)
    (hopt : ∀ (ζ : C(Icc 0 T, E)) (σ : RelaxedControl
      (ControlTime T) U (horizonProbability T hT)),
      ζ (timeZero T hT.le) ∈ S →
      IsRelaxedTrajectory hT (fun _ ↦ F) (ζ (timeZero T hT.le))
        (BoundedContinuousFunction.mkOfCompact ζ) σ →
      G (ζ (timeZero T hT.le), ζ (timeEnd T hT.le)) =
        G (γ (timeZero T hT.le), γ (timeEnd T hT.le)) →
      Φ (γ (timeZero T hT.le), γ (timeEnd T hT.le)) ≤
        Φ (ζ (timeZero T hT.le), ζ (timeEnd T hT.le))) :
    let proj := projIcc 0 T hT.le
    let A := fun s ↦ ∫ u, DF (γ (proj s)) u ∂ρ.kernel (proj s)
    ∃ (c : ℝ) (p : ℝ → E), 0 ≤ c ∧ Continuous p ∧ (c ≠ 0 ∨ p 0 ≠ 0 ∨ p T ≠ 0) ∧
      IntervalIntegrable (fun s ↦ (A s).adjoint (p s)) volume 0 T ∧
      (∀ s ∈ Icc 0 T, p s = p T + ∫ r in s..T, (A r).adjoint (p r)) ∧
      (∀ z : E × E, DG z = 0 →
        ⟪p 0, z.1⟫ - ⟪p T, z.2⟫ = c * DΦ z) ∧
      ∀ σ : RelaxedControl (ControlTime T) U (horizonProbability T hT),
        (∫ s in 0..T, ⟪p s, (∫ u, F (γ (proj s)) u ∂σ.kernel (proj s)) -
          (∫ u, F (γ (proj s)) u ∂ρ.kernel (proj s))⟫) ≤ 0 := by
  classical
  let Law := RelaxedControl (ControlTime T) U (horizonProbability T hT)
  let K := E ⊕ Law
  let proj := projIcc 0 T hT.le
  let x₀ := γ (timeZero T hT.le)
  let x₁ := γ (timeEnd T hT.le)
  let avg (σ : Law) (s : ℝ) (x : E) := ∫ u, F x u ∂σ.kernel (proj s)
  let dAvg (σ : Law) (s : ℝ) (x : E) := ∫ u, DF x u ∂σ.kernel (proj s)
  let cmp : K → Law := Sum.elim (fun _ ↦ ρ) id
  let V (i : K) (s : ℝ) (x : E) := avg (cmp i) s x - avg ρ s x
  let DV (i : K) (s : ℝ) (x : E) := dAvg (cmp i) s x - dAvg ρ s x
  let d (i : K) (s : ℝ) := V i s (γ (proj s))
  have hi (σ : Law) (ζ : C(Icc 0 T, E)) :
      IntervalIntegrable (fun s ↦ avg σ s (ζ (proj s))) volume 0 T :=
    intervalIntegrable_relaxed_average hT hF σ ζ
  have hi' (σ : Law) (ζ : C(Icc 0 T, E)) :
      IntervalIntegrable (fun s ↦ dAvg σ s (ζ (proj s))) volume 0 T :=
    intervalIntegrable_relaxed_average hT hDF σ ζ
  have hd (σ : Law) (s : ℝ) (x : E) : HasFDerivAt (avg σ s) (dAvg σ s x) x :=
    hasFDerivAt_relaxed_average (σ.kernel (proj s)) hF hDF hder x
  have hc' (σ : Law) (s : ℝ) : Continuous (dAvg σ s) :=
    continuous_relaxed_average (σ.kernel (proj s)) hDF
  obtain ⟨B, hB₀, hB⟩ := occupationMayer_uniform_envelope hF hDF γ
  have hb (σ : Law) (s : ℝ) (x : E) (hx : x ∈ Metric.ball (γ (proj s)) 1) :
      ‖avg σ s x‖ ≤ B ∧ ‖dAvg σ s x‖ ≤ B :=
    ⟨norm_relaxed_average_le (σ.kernel (proj s)) (fun u ↦ (hB (proj s) x hx u).1),
      norm_relaxed_average_le (σ.kernel (proj s)) (fun u ↦ (hB (proj s) x hx u).2)⟩
  have hz : IsCaratheodorySolutionOn (fun s ↦ γ (proj s)) (avg ρ) 0 x₀ (Icc 0 T) :=
    (isRelaxedTrajectory_iff_caratheodory hT hF ρ γ x₀).mp hsol
  change ∃ _, _
  apply exists_freeInitialMayerPMP_of_caratheodoryData hT.le (hi' ρ γ) (x₀,x₁)
    Φ G DΦ DG hΦ hG hΦ' hG' hregular d (fun i ↦ (hi (cmp i) γ).sub (hi ρ γ))
    (fun z ↦ by funext s; simp [d, V, cmp])
  intro η hη I
  apply signedMixtureMayerComparison hT.le I γ (avg ρ) V (dAvg ρ) DV Φ G η hz
    (hi ρ) (fun i ζ ↦ (hi (cmp i) ζ).sub (hi ρ ζ)) (hi' ρ)
    (fun i ζ ↦ (hi' (cmp i) ζ).sub (hi' ρ ζ)) 1 zero_lt_one (fun _ ↦ 2 * B)
    intervalIntegrable_const (Eventually.of_forall fun _ ↦ mul_nonneg (by norm_num) hB₀)
  · filter_upwards with s
    refine ⟨(hc' ρ s).continuousOn, fun x hx ↦ ⟨hd ρ s x,
      (hb ρ s x hx).2.trans (by linarith)⟩, ?_⟩
    intro i
    refine ⟨((hc' (cmp i) s).sub (hc' ρ s)).continuousOn, fun x hx ↦
      ⟨(hd (cmp i) s x).sub (hd ρ s x), ?_, ?_⟩⟩
    · exact (norm_sub_le _ _).trans (by linarith [(hb (cmp i) s x hx).2, (hb ρ s x hx).2])
    · exact (norm_sub_le _ _).trans (by linarith [(hb (cmp i) s x hx).1, (hb ρ s x hx).1])
  · let initial := signedMixtureInitial I x₀ (fun i ↦ η i 0)
    have hci : Continuous initial := continuous_const.add
      (continuous_finsetSum _ fun i _ ↦ (EuclideanSpace.proj i).continuous.smul continuous_const)
    have hi0 : initial 0 = x₀ := by simp [initial, signedMixtureInitial]
    have hneigh : ∀ᶠ p : EuclideanSpace ℝ I × C(Icc 0 T,E) in 𝓝 (0, γ),
        initial p.1 ∈ S := by
      have hh : ContinuousAt (fun p : EuclideanSpace ℝ I × C(Icc 0 T,E) ↦ initial p.1)
          (0, γ) := (hci.comp continuous_fst).continuousAt
      exact hh.eventually (hS.mem_nhds (by simpa only [hi0] using hxS))
    filter_upwards [hneigh] with p hpS
    intro hp hs hg
    obtain ⟨hpos, hsum⟩ := EndpointFamily.comparisonSimplex_coordinates I hp
    let w : Option I → ℝ := Option.elim' (1 - ∑ i : I, EuclideanSpace.proj i p.1)
      (fun i ↦ EuclideanSpace.proj i p.1)
    let laws : Option I → Law := Option.elim' ρ (fun i ↦ cmp i)
    have hw : ∀ i, 0 ≤ w i := by
      intro i
      cases i with
      | none => exact sub_nonneg.mpr hsum
      | some i => exact hpos i
    have hw1 : ∑ i, w i = 1 := by
      rw [Fintype.sum_option]
      change 1 - (∑ i : I, EuclideanSpace.proj i p.1) +
        (∑ i : I, EuclideanSpace.proj i p.1) = 1
      ring
    let σ := RelaxedControl.finiteMixture w hw hw1 laws
    have hma : ∀ᵐ s ∂(horizonProbability T hT).toMeasure,
        (∫ u, F (p.2 s) u ∂σ.kernel s) = ∑ i, w i • ∫ u, F (p.2 s) u ∂(laws i).kernel s :=
      RelaxedControl.average_finiteMixture_ae w hw hw1 laws (fun s ↦ F (p.2 s))
        (Eventually.of_forall fun s i ↦
          (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
    have hme : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
        avg σ s (p.2 (proj s)) = signedMixtureDynamics I (avg ρ) V s (p.1, p.2 (proj s)) := by
      filter_upwards [ae_horizonProbability_clamp hT hma] with s h
      rw [show avg σ s (p.2 (proj s)) = _ from h, Fintype.sum_option]
      change (1 - ∑ i : I, EuclideanSpace.proj i p.1) • avg ρ s (p.2 (proj s)) +
        (∑ i : I, EuclideanSpace.proj i p.1 • avg (cmp i) s (p.2 (proj s))) =
        avg ρ s (p.2 (proj s)) +
          ∑ i : I, EuclideanSpace.proj i p.1 •
            (avg (cmp i) s (p.2 (proj s)) - avg ρ s (p.2 (proj s)))
      simp only [sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      abel
    have hsσ : IsCaratheodorySolutionOn (fun s ↦ p.2 (proj s)) (avg σ) 0 (initial p.1)
        (Icc 0 T) := by
      intro t ht
      rw [hs t ht]
      congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact integral_congr_ae (ae_mono (Measure.restrict_mono_set volume
        (Ioc_subset_Ioc le_rfl ht.2)) (hme.mono fun s h ↦ h.symm))
    have hstart : p.2 (timeZero T hT.le) = initial p.1 := by
      simpa only [proj, timeZero, projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)] using
        hsσ.initial (left_mem_Icc.mpr hT.le)
    have hactual := (isRelaxedTrajectory_iff_caratheodory hT hF σ p.2 _).mpr hsσ
    change G (initial p.1, p.2 (timeEnd T hT.le)) = G (x₀,x₁) at hg
    change Φ (x₀,x₁) ≤ Φ (initial p.1, p.2 (timeEnd T hT.le))
    rw [← hstart] at hpS hactual hg ⊢
    exact hopt p.2 σ hpS hactual hg

end OptimalControl

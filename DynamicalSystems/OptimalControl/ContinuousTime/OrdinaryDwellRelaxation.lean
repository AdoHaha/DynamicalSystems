/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryDwellComparisons

/-! Transfer of ordinary optimality to simplex laws with a strictly feasible path. -/

public noncomputable section

open Set Filter MeasureTheory DynamicalSystems
open scoped Interval Topology

namespace OptimalControl

variable {ι E Ω Y : Type*} [Fintype ι] [Nonempty ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Ω] [CompactSpace Ω] {T : ℝ}

omit [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [CompleteSpace E] in
private theorem intervalIntegrable_simplexVelocity (F : ι → E) (w : ℝ → ι → ℝ)
    (hw : ∀ s, w s ∈ finiteActionSimplex ι) (hwm : ∀ i, StronglyMeasurable (fun s ↦ w s i))
    (a b : ℝ) : IntervalIntegrable (fun s ↦ ∑ i, w s i • F i) volume a b := by
  have hwI (i : ι) : IntervalIntegrable (fun s ↦ w s i) volume a b := by
    apply intervalIntegrable_iff.2
    have : IsFiniteMeasure (volume.restrict (uIoc a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
    refine Integrable.of_bound (hwm i).aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((hw s).1 i)]
    exact (Finset.single_le_sum (f := w s) (fun j _ ↦ (hw s).1 j) (Finset.mem_univ i)).trans_eq
      (hw s).2
  have hsum : (fun s ↦ ∑ i, w s i • F i) = ∑ i, (fun s ↦ w s i • F i : ℝ → E) := by
    funext s
    simp only [Finset.sum_apply]
  rw [hsum]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦
    ⟨(hwI i).1.smul_const (F i), (hwI i).2.smul_const (F i)⟩

set_option maxHeartbeats 650000 in
-- The interpolation preserves state integrals, terminal equalities and readout inequalities.
/-- Ordinary local optimality transfers to simplex controls for state-independent
finite velocities, a convex continuous readout, and a linear terminal equality
admitting a strictly feasible simplex path. -/
theorem isLocalMinOn_simplexTrajectories_of_ordinaryDwell
    (F : ι → E) (hT : 0 ≤ T) (x₀ : E)
    (γ : C(Icc 0 T, E)) (G : C(Icc 0 T, E) → C(Ω, ℝ)) (hG : Continuous G)
    (hcv : ∀ q, ConvexOn ℝ univ (fun z ↦ G z q))
    (J : E → ℝ) (hJ : Continuous J) (H : E →L[ℝ] Y)
    (hopt : ∀ᶠ z : C(Icc 0 T, E) in 𝓝 γ, G z ≤ 0 →
      H (z ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) →
      (∃ (u : ℝ → ι), Measurable u ∧
        ∀ t : Icc (0 : ℝ) T, z t = x₀ + ∫ s in 0..(t : ℝ), F (u s)) →
      J (γ ⟨T, hT, le_rfl⟩) ≤ J (z ⟨T, hT, le_rfl⟩))
    (η : C(Icc 0 T, E)) (wη : ℝ → ι → ℝ) (hwη : ∀ s, wη s ∈ finiteActionSimplex ι)
    (hmη : ∀ i, StronglyMeasurable (fun s ↦ wη s i))
    (hη : ∀ t : Icc (0 : ℝ) T, η t = x₀ + ∫ s in 0..(t : ℝ), ∑ i, wη s i • F i)
    (hηH : H (η ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩)) (hηG : ∀ q, G η q < 0) :
    ∀ᶠ z : C(Icc 0 T, E) in 𝓝 γ, G z ≤ 0 →
      H (z ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) →
      (∃ (w : ℝ → ι → ℝ), (∀ s, w s ∈ finiteActionSimplex ι) ∧
        (∀ i, StronglyMeasurable (fun s ↦ w s i)) ∧
        ∀ t : Icc (0 : ℝ) T, z t = x₀ + ∫ s in 0..(t : ℝ), ∑ i, w s i • F i) →
      J (γ ⟨T, hT, le_rfl⟩) ≤ J (z ⟨T, hT, le_rfl⟩) := by
  let finish : Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hopt
  filter_upwards [Metric.ball_mem_nhds γ hr] with z hz hzg hzH hzw
  obtain ⟨w, hw, hwm, hvolterra⟩ := hzw
  let φ (s : ℝ) := (1 - s) • z + s • η
  have hφ₀ : φ 0 = z := by simp [φ]
  have hφ : Continuous φ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have htend : Tendsto φ (𝓝 (0 : ℝ)) (𝓝 z) := by
    rw [← hφ₀]
    exact hφ.continuousAt.tendsto
  have hcost : Tendsto (fun s ↦ J (φ s finish)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (J (z finish))) :=
    ((hJ.comp (ContinuousMap.evalCLM ℝ (M := E) finish).continuous).continuousAt.tendsto.comp
      htend).mono_left nhdsWithin_le_nhds
  have : (𝓝[Ioi 0] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  apply ge_of_tendsto hcost
  have hin : ∀ᶠ s in 𝓝 (0 : ℝ), φ s ∈ Metric.ball γ r :=
    htend.eventually (Metric.isOpen_ball.mem_nhds hz)
  have hpos : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, (0 : ℝ) < s := self_mem_nhdsWithin
  have hlt : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 := eventually_lt_nhds zero_lt_one
  filter_upwards [hin.filter_mono nhdsWithin_le_nhds, hpos, hlt.filter_mono nhdsWithin_le_nhds]
    with s hs hs₀ hs₁
  have h₁ : 0 ≤ 1 - s := sub_nonneg.mpr hs₁.le
  have hGφ (q : Ω) : G (φ s) q < 0 := by
    apply ((hcv q).2 (mem_univ z) (mem_univ η) h₁ hs₀.le (sub_add_cancel 1 s)).trans_lt
    simp only [smul_eq_mul]
    change (1 - s) * G z q + s * G η q < 0
    have hq : G z q ≤ 0 := hzg q
    exact add_lt_add_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos h₁ hq)
      (mul_neg_of_pos_of_neg hs₀ (hηG q)) |>.trans_le (by simp)
  have hHφ : H (φ s finish) = H (γ finish) := by
    simp only [φ, ContinuousMap.add_apply, ContinuousMap.smul_apply, map_add, map_smul]
    rw [hzH, hηH, ← add_smul, sub_add_cancel, one_smul]
  let wφ (t : ℝ) := (1 - s) • w t + s • wη t
  have hwφ (t : ℝ) : wφ t ∈ finiteActionSimplex ι :=
    finiteActionSimplex_convex (hw t) (hwη t) h₁ hs₀.le (sub_add_cancel 1 s)
  have hmφ (i : ι) : StronglyMeasurable (fun t ↦ wφ t i) :=
    ((hwm i).const_smul (1 - s)).add ((hmη i).const_smul s)
  have hφv (t : Icc (0 : ℝ) T) : φ s t =
      x₀ + ∫ u in 0..(t : ℝ), ∑ i, wφ u i • F i := by
    have hwI : IntervalIntegrable (fun u ↦ (1 - s) • ∑ i, w u i • F i) volume 0 t :=
      (intervalIntegrable_simplexVelocity F w hw hwm 0 t).smul (1 - s)
    have hηI : IntervalIntegrable (fun u ↦ s • ∑ i, wη u i • F i) volume 0 t :=
      (intervalIntegrable_simplexVelocity F wη hwη hmη 0 t).smul s
    have hmix (u : ℝ) : ∑ i, wφ u i • F i =
        (1 - s) • (∑ i, w u i • F i) + s • ∑ i, wη u i • F i := by
      change ∑ i, ((1 - s) * w u i + s * wη u i) • F i = _
      simp only [add_smul, ← smul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    simp only [φ, ContinuousMap.add_apply, ContinuousMap.smul_apply, hvolterra t, hη t, hmix]
    rw [intervalIntegral.integral_add hwI hηI, intervalIntegral.integral_smul,
      intervalIntegral.integral_smul, smul_add, smul_add]
    have he : (1 - s) • x₀ + s • x₀ = x₀ := by rw [← add_smul, sub_add_cancel, one_smul]
    conv_rhs => rw [← he]
    abel
  have hr' : 0 < r - ‖φ s - γ‖ := by
    have : dist (φ s) γ < r := hs
    rw [dist_eq_norm] at this
    exact sub_pos.mpr this
  obtain ⟨u, y, hu, hyv, hyT, hyclose, hyG⟩ := exists_feasible_ordinary_dwell_trajectory
    F hT x₀ wφ hwφ hmφ (φ s) hφv G hG.continuousAt hGφ hr'
  have hy : y ∈ Metric.ball γ r := by
    rw [Metric.mem_ball, dist_eq_norm, ← sub_add_sub_cancel y (φ s) γ]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hj := hball hy (fun q ↦ (hyG q).le) (hyT ▸ hHφ) ⟨u, hu, hyv⟩
  simpa only [hyT] using hj

/-- The simplex-weight model for constant finite velocities. -/
abbrev constantActionDynamics (T : ℝ) (F : ι → E) :
    SmoothControlDynamics T E (ι → ℝ) :=
  finiteActionDynamics (fun i _ ↦ F i) (fun _ _ ↦ 0)
    (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
    (fun i _ x ↦ hasFDerivAt_const (F i) x)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
  [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]

set_option maxHeartbeats 650000 in
-- The simplex PMP is specialized after transferring the optimum through exact-endpoint dwell arcs.
/-- An ordinary optimum for a finite constant-velocity plant has a normal
state-constrained PMP. A strictly feasible simplex anchor and convex state
readouts transfer the optimum to simplex trajectories with the same linear
terminal equality. The Hamiltonian minimum compares the selected ordinary
action with every action in the finite set. -/
theorem exists_normal_ordinaryConstantActionPathConstraintPMP [DecidableEq ι]
    (F : ι → E) (hT : 0 ≤ T) (x₀ : E)
    (a : Icc (0 : ℝ) T → ι) (u : MeasurableControl T (ι → ℝ))
    (ha : ∀ t, u t = Pi.single (a t) (1 : ℝ))
    (γ : C(Icc (0 : ℝ) T, E)) (hγ : (constantActionDynamics T F).IsMeasurableTrajectory hT x₀ u γ)
    (κ : C(Ω, Icc (0 : ℝ) T)) (g : Ω × E → ℝ) (hg : Continuous g)
    (hcv : ∀ q, ConvexOn ℝ univ (fun x ↦ g (q, x)))
    (Dg : Ω × E → E →L[ℝ] ℝ) (hDg : Continuous Dg)
    (hgd : ∀ q x, HasFDerivAt (fun y ↦ g (q, y)) (Dg (q, x)) x)
    (J : E → ℝ) (hJc : Continuous J) (H : E →L[ℝ] Y) (J' : E →L[ℝ] ℝ)
    (hJ : HasFDerivAt J J' (γ ⟨T, hT, le_rfl⟩)) (hfeas : ∀ q, g (q, γ (κ q)) ≤ 0)
    (hopt : ∀ᶠ z : C(Icc (0 : ℝ) T, E) in 𝓝 γ, (∀ q, g (q, z (κ q)) ≤ 0) →
      H (z ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) →
      (∃ (v : ℝ → ι), Measurable v ∧
        ∀ t : Icc (0 : ℝ) T, z t = x₀ + ∫ s in 0..(t : ℝ), F (v s)) →
      J (γ ⟨T, hT, le_rfl⟩) ≤ J (z ⟨T, hT, le_rfl⟩))
    (η : C(Icc (0 : ℝ) T, E)) (wη : MeasurableControl T (ι → ℝ))
    (hwη : ∀ t, wη t ∈ finiteActionSimplex ι)
    (hη : (constantActionDynamics T F).IsMeasurableTrajectory hT x₀ wη η)
    (hηH : H (η ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩))
    (hηG : ∀ q, g (q, η (κ q)) < 0)
    (R : Y →L[ℝ] MeasurableControl T (ι → ℝ))
    (hRmem : ∀ᶠ y in 𝓝 (0 : Y), ∀ t, (u + R y) t ∈ finiteActionSimplex ι)
    (hR : ∀ y, ∃ v, (constantActionDynamics T F).IsMeasurableVariation hT u γ
      (R y) v ∧ H (v ⟨T, hT, le_rfl⟩) = y) :
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure Ω) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ q, g (q, γ (κ q)) ∂μ) = 0 ∧
      μ {q | g (q, γ (κ q)) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint Ω T hT κ (fun q ↦ Dg (q, γ (κ q))) μ (fun _ ↦ 0)
        (α • J' + l.comp H) p ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ j, p t (F (a (projIcc 0 T hT t))) ≤ p t (F j) := by
  let X := C(Icc (0 : ℝ) T, E)
  let W := MeasurableControl T (ι → ℝ)
  let cl := projIcc 0 T hT
  let G := pathReadout κ g hg
  let D := constantActionDynamics T F
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun z ↦
    (hasStrictFDerivAt_pathReadout κ g Dg hg hDg hgd z).continuousAt
  have hGcv (q : Ω) : ConvexOn ℝ univ (fun z : X ↦ G z q) := by
    refine ⟨convex_univ, fun z _ y _ a b ha hb hab ↦ ?_⟩
    simp only [G, pathReadout_apply]
    exact (hcv q).2 (mem_univ (z (κ q))) (mem_univ (y (κ q))) ha hb hab
  have hcoord (v : W) (i : ι) : StronglyMeasurable (fun s : ℝ ↦ v (cl s) i) :=
    (continuous_apply i).comp_stronglyMeasurable
      (v.stronglyMeasurable.comp_measurable continuous_projIcc.measurable)
  have hprefix (v : W) (z : X) (hz : D.IsMeasurableTrajectory hT x₀ v z)
      (t : Icc (0 : ℝ) T) : z t = x₀ + ∫ s in 0..(t : ℝ), ∑ i, v (cl s) i • F i := by
    have he := hz t t.2
    change z (cl t) = x₀ + ∫ s in 0..(t : ℝ), ∑ i, v (cl s) i • F i at he
    simpa only [cl, projIcc_of_mem hT t.2] using he
  have hrelax := isLocalMinOn_simplexTrajectories_of_ordinaryDwell F hT x₀ γ G hGc hGcv J hJc H
    hopt η (fun s ↦ wη (cl s)) (fun s ↦ hwη (cl s)) (hcoord wη) (hprefix wη η hη) hηH hηG
  have hhopt : ∀ᶠ z : W × X in 𝓝 (u, γ),
      (∀ t, z.1 t ∈ finiteActionSimplex ι) → D.IsMeasurableTrajectory hT x₀ z.1 z.2 →
      H (z.2 ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) →
      (∀ q, g (q, z.2 (κ q)) ≤ 0) → J (γ ⟨T, hT, le_rfl⟩) ≤ J (z.2 ⟨T, hT, le_rfl⟩) := by
    have hh := (continuous_snd.tendsto (u, γ)).eventually hrelax
    filter_upwards [hh] with z hz hzU htraj hEq hsafe
    exact hz hsafe hEq ⟨fun s ↦ z.1 (cl s), fun s ↦ hzU (cl s), hcoord z.1, hprefix z.1 z.2 htraj⟩
  have hu (t : Icc (0 : ℝ) T) : u t ∈ finiteActionSimplex ι :=
    ha t ▸ finiteActionSimplex_single (a t)
  have hinward : D.IsMeasurableVariation hT u γ (wη - u) (η - γ) := by
    have hstate (s : ℝ) : D.measurableStateCoefficient hT u γ s = 0 := by
      exact (finiteActionDynamics_stateCoefficient _ _ _ _ _ hT u γ s).trans (by simp)
    have hctrl (s : ℝ) (v : ι → ℝ) :
        D.measurableControlCoefficient hT u γ s v = ∑ i, v i • F i := by
      simp [D, SmoothControlDynamics.measurableControlCoefficient, finiteActionDynamics]
    intro t
    have hηI := intervalIntegrable_simplexVelocity F (fun s ↦ wη (cl s))
      (fun s ↦ hwη (cl s)) (hcoord wη) 0 t
    have hγI := intervalIntegrable_simplexVelocity F (fun s ↦ u (cl s))
      (fun s ↦ hu (cl s)) (hcoord u) 0 t
    simp only [hstate, zero_apply, zero_add, hctrl, MeasurableControl.sub_apply,
      Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
      ContinuousMap.sub_apply, hprefix wη η hη t, hprefix u γ hγ t, add_sub_add_left_eq_sub]
    exact (intervalIntegral.integral_sub hηI hγI).symm
  have hactive (q : Ω) (hq : g (q, γ (κ q)) = 0) : Dg (q, γ (κ q)) ((η - γ) (κ q)) < 0 := by
    let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap (γ (κ q)) (η (κ q))
    have hline₀ : line 0 = γ (κ q) := AffineMap.lineMap_apply_zero _ _
    have hline₁ : line 1 = η (κ q) := AffineMap.lineMap_apply_one _ _
    have hline : HasDerivAt line (η (κ q) - γ (κ q)) 0 := by
      have he : (line : ℝ → E) = fun s ↦ s • (η (κ q) - γ (κ q)) + γ (κ q) :=
        funext fun s ↦ AffineMap.lineMap_apply_module' _ _ s
      rw [he]
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (η (κ q) - γ (κ q))).add_const (γ (κ q))
    have hf : ConvexOn ℝ univ ((fun x ↦ g (q, x)) ∘ line) := by
      simpa only [preimage_univ] using (hcv q).comp_affineMap line
    have hd := (show HasFDerivAt (fun x ↦ g (q, x)) (Dg (q, γ (κ q))) (line 0) by
      rw [hline₀]; exact hgd q (γ (κ q))).comp_hasDerivAt 0 hline
    have hs := hf.le_slope_of_hasDerivWithinAt_Ioi (mem_univ 0) (mem_univ 1) zero_lt_one
      hd.hasDerivWithinAt
    have hb : Dg (q, γ (κ q)) ((η - γ) (κ q)) ≤ g (q, η (κ q)) := by
      simpa only [slope_def_field, Function.comp_apply, hline₁, hline₀, sub_zero, hq, div_one,
        ContinuousMap.sub_apply] using hs
    exact hb.trans_lt (hηG q)
  have hηeq : H ((η - γ) ⟨T, hT, le_rfl⟩) = 0 := by
    simp only [ContinuousMap.sub_apply, map_sub, hηH, sub_self]
  obtain ⟨α, l, μ, p, hα, hμ, hcomp, hsupp, hp, hmin⟩ :=
    exists_normal_finiteActionPathConstraintPMP (fun i _ ↦ F i) (fun _ _ ↦ 0)
      (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
      (fun i _ x ↦ hasFDerivAt_const (F i) x) hT x₀ u γ hu hγ κ g hg Dg hDg hgd
      J H J' H hJ H.hasStrictFDerivAt hfeas hhopt R hRmem hR
      ⟨wη, η - γ, hwη, hinward, hηeq, hactive⟩
  refine ⟨α, l, μ, p, hα, hμ, hcomp, hsupp, by simpa using hp, ?_⟩
  filter_upwards [hmin] with t ht
  intro j
  simpa [ha, Pi.single_apply, Finset.sum_ite_eq'] using ht j

end OptimalControl

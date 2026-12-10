/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryFiniteActionChatteringLocal
public import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryFiniteDwellFamilies

/-! Parameter-uniform chattering in a common state tube. -/

public noncomputable section

open Set Filter MeasureTheory DynamicalSystems
open scoped Interval Topology NNReal

namespace OptimalControl

variable {ι E P : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [MetricSpace P] [CompactSpace P] {T : ℝ}

set_option maxHeartbeats 650000 in
-- One clipping ball makes the switched fields bounded and globally spatially Lipschitz.
/-- A compact continuous family of relaxed trajectories of a finite-action
plant with jointly continuous spatial Jacobians has arbitrarily accurate
continuous ordinary approximations. The approximations solve the original
plant on the whole horizon. -/
theorem exists_continuous_chattering_approximation_of_continuousDerivative
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (DF : ι → ℝ × E → E →L[ℝ] E) (hDF : ∀ i, Continuous (DF i))
    (hd : ∀ i t x, HasFDerivAt (fun y ↦ F i (t, y)) (DF i (t, x)) x)
    (x₀ : E) (w : P → ℝ → ι → ℝ) (hw : ∀ p s, w p s ∈ finiteActionSimplex ι)
    (hwm : ∀ p i, StronglyMeasurable (fun s ↦ w p s i))
    (hwi : ∀ a b i, Continuous (fun p ↦ ∫ s in a..b, w p s i))
    (γ : P → C(Icc 0 T, E)) (hγc : Continuous γ)
    (hγ : ∀ p (t : Icc (0 : ℝ) T), γ p t = x₀ + ∫ s in 0..(t : ℝ),
      ∑ i, w p s i • F i (s, γ p (projIcc 0 T hT s)))
    (fallback : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : P → ℝ → ι) (z : P → C(Icc 0 T, E)), Continuous z ∧ ∀ p,
      Measurable (u p) ∧
      IsCaratheodorySolutionOn (fun s ↦ z p (projIcc 0 T hT s))
        (fun s x ↦ F (u p s) (s, x)) 0 x₀ (Icc 0 T) ∧ ‖z p - γ p‖ < ε := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hγc.continuousOn
  let R := max B 0 + 1
  have hR : 0 < R := by positivity
  have hTc : IsCompact (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hBf (i : ι) : ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.closedBall (0 : E) R,
      ‖F i (t, x)‖ ≤ C ∧ ‖DF i (t, x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hTc.exists_bound_of_continuousOn (hF i).continuousOn
    obtain ⟨D, hD⟩ := hTc.exists_bound_of_continuousOn (hDF i).continuousOn
    refine ⟨max C (max D 0), (le_max_right D 0).trans (le_max_right C _), fun t ht x hx ↦ ?_⟩
    exact ⟨(hC (t,x) ⟨ht,hx⟩).trans (le_max_left _ _),
      (hD (t,x) ⟨ht,hx⟩).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  choose C hC₀ hC using hBf
  let K : ℝ≥0 := ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC₀ i⟩
  have hCK (i : ι) : C i ≤ (K : ℝ) :=
    Finset.single_le_sum (f := C) (fun j _ ↦ hC₀ j) (Finset.mem_univ _)
  have hLip (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
      LipschitzOnWith K (fun x ↦ F i (t, x)) (Metric.closedBall 0 R) :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun x _ ↦ (hd i t x).hasFDerivWithinAt)
      (fun x hx ↦ ((hC i t ht x hx).2.trans (hCK i)))
  let cl := projIcc 0 T hT
  let f (i : ι) (p : ℝ × E) := F i (cl p.1, radialClip R p.2)
  have hf (i : ι) : Continuous (f i) := (hF i).comp
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      ((continuous_radialClip hR).comp continuous_snd))
  have hb (x : E) : radialClip R x ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_radialClip_le_radius hR x
  have hfK (i : ι) (s : ℝ) : LipschitzWith (K * 2) (fun x ↦ f i (s, x)) := by
    apply lipschitzOnWith_univ.mp
    exact (hLip i (cl s) (cl s).2).comp (lipschitzWith_radialClip hR).lipschitzOnWith
      (fun x _ ↦ hb x)
  have hfB (i : ι) (s : ℝ) (_ : s ∈ Icc 0 T) (x : E) : ‖f i (s, x)‖ ≤ (K : ℝ) :=
    ((hC i (cl s) (cl s).2 _ (hb x)).1).trans (hCK i)
  have hγNorm (p : P) (s : ℝ) : ‖γ p (cl s)‖ ≤ max B 0 :=
    (ContinuousMap.norm_coe_le_norm (γ p) (cl s)).trans
      ((hB p (mem_univ p)).trans (le_max_left _ _))
  have hclipγ (p : P) (s : ℝ) : radialClip R (γ p (cl s)) = γ p (cl s) :=
    radialClip_eq hR ((hγNorm p s).trans (by dsimp [R]; linarith))
  have hγ' (p : P) (t : Icc (0 : ℝ) T) : γ p t = x₀ +
      ∫ s in 0..(t : ℝ), ∑ i, w p s i • f i (s, γ p (cl s)) := by
    rw [hγ p t]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    have hst : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
    have he : (cl s : ℝ) = s := by simp [cl, projIcc_of_mem hT hst]
    simp [f, he, hclipγ, cl]
  obtain ⟨u, z, hzc, hz⟩ := exists_continuous_chattering_approximation hT f hf
    (K * 2) hfK K.coe_nonneg hfB x₀ w hw hwm hwi γ hγc hγ' fallback (lt_min hε one_pos)
  refine ⟨u, z, hzc, fun p ↦ ?_⟩
  obtain ⟨hu, hzp, hclose⟩ := hz p
  have hclipz (s : ℝ) : radialClip R (z p (cl s)) = z p (cl s) := by
    apply radialClip_eq hR
    have h := (ContinuousMap.norm_coe_le_norm (z p - γ p) (cl s)).trans_lt
      (hclose.trans_le (min_le_right _ _))
    rw [ContinuousMap.sub_apply] at h
    have he := norm_add_le (z p (cl s) - γ p (cl s)) (γ p (cl s))
    rw [sub_add_cancel] at he
    exact he.trans ((add_le_add h.le (hγNorm p s)).trans_eq (add_comm _ _))
  refine ⟨hu, ?_, hclose.trans_le (min_le_left _ _)⟩
  intro t ht
  have ht' := hzp t ht
  change z p (cl t) = x₀ + ∫ s in 0..t, f (u p s) (s, z p (cl s)) at ht'
  change z p (cl t) = x₀ + ∫ s in 0..t, F (u p s) (s, z p (cl s))
  rw [ht']
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hst : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have he : (cl s : ℝ) = s := by simp [cl, projIcc_of_mem hT hst]
  simp [f, he, hclipz, cl]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Integrating one coordinate of a bounded measurable simplex profile is
Lipschitz in the control's uniform norm. -/
theorem MeasurableControl.lipschitzWith_intervalIntegral_coordinate
    (hT : 0 ≤ T) (a b : ℝ) (i : ι) :
    LipschitzWith ⟨|b - a|, abs_nonneg _⟩
      (fun u : MeasurableControl T (ι → ℝ) ↦ ∫ s in a..b, u (projIcc 0 T hT s) i) := by
  let cl := projIcc 0 T hT
  let coord (u : MeasurableControl T (ι → ℝ)) (s : ℝ) := u (cl s) i
  have hnorm (u : MeasurableControl T (ι → ℝ)) (s : ℝ) : ‖coord u s‖ ≤ ‖u‖ :=
    (norm_le_pi_norm (u (cl s)) i).trans (u.norm_apply_le (cl s))
  have hi (u : MeasurableControl T (ι → ℝ)) : IntervalIntegrable (coord u) volume a b := by
    apply intervalIntegrable_iff.2
    have : IsFiniteMeasure (volume.restrict (uIoc a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
    have hm : StronglyMeasurable (coord u) :=
      (continuous_apply i).comp_stronglyMeasurable
        (u.stronglyMeasurable.comp_measurable continuous_projIcc.measurable)
    exact Integrable.of_bound hm.aestronglyMeasurable ‖u‖ (Eventually.of_forall (hnorm u))
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (∫ s in a..b, coord u s) (∫ s in a..b, coord v s) ≤ _
  rw [dist_eq_norm, dist_eq_norm, ← intervalIntegral.integral_sub (hi u) (hi v)]
  have he (s : ℝ) : coord u s - coord v s = coord (u - v) s := by
    simp only [coord, MeasurableControl.sub_apply, Pi.sub_apply]
  simp_rw [he]
  change ‖∫ s in a..b, coord (u - v) s‖ ≤ |b - a| * ‖u - v‖
  simpa only [mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ ↦ hnorm (u - v) s)
      (a := a) (b := b))

end OptimalControl

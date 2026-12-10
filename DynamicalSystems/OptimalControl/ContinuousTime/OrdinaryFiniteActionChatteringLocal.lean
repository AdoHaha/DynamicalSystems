/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.LocalizedControlExistence
public import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryFiniteActionChattering

/-! Localization of finite-action chattering to state tubes. -/

public noncomputable section

open Set Filter MeasureTheory DynamicalSystems
open scoped Interval Topology NNReal

namespace OptimalControl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction onto a positive closed ball is two-Lipschitz in any
real normed space. -/
theorem lipschitzWith_radialClip {R : ℝ} (hR : 0 < R) :
    LipschitzWith 2 (radialClip R : E → E) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := max R ‖x‖
  let b := max R ‖y‖
  have ha : 0 < a := hR.trans_le (le_max_left _ _)
  have hb : 0 < b := hR.trans_le (le_max_left _ _)
  have hA : 0 ≤ R / a := div_nonneg hR.le ha.le
  have hA' : R / a ≤ 1 := (div_le_one ha).2 (le_max_left _ _)
  have hB' : ‖y‖ / b ≤ 1 := (div_le_one hb).2 (le_max_right _ _)
  have hdist : |b - a| ≤ ‖x - y‖ := by
    change |max R ‖y‖ - max R ‖x‖| ≤ ‖x - y‖
    rw [max_comm R ‖y‖, max_comm R ‖x‖]
    exact (abs_max_sub_max_le_abs _ _ _).trans (by
      rw [abs_sub_comm ‖y‖ ‖x‖]
      exact abs_norm_sub_norm_le _ _)
  have he : radialClip R x - radialClip R y =
      (R / a) • (x - y) + (R / a - R / b) • y := by
    change (R / a) • x - (R / b) • y = _
    rw [smul_sub, sub_smul]
    abel
  have hab : |R / a - R / b| * ‖y‖ = (R / a * |b - a|) * (‖y‖ / b) := by
    have hsub : R / a - R / b = R / a * ((b - a) / b) := by
      field_simp
    simp only [hsub, abs_mul, abs_div, abs_of_pos hR, abs_of_pos ha, abs_of_pos hb]
    ring
  have hsmall : |R / a - R / b| * ‖y‖ ≤ ‖x - y‖ := by
    rw [hab]
    exact (mul_le_of_le_one_right (mul_nonneg hA (abs_nonneg _)) hB').trans
      ((mul_le_of_le_one_left (abs_nonneg _) hA').trans hdist)
  rw [dist_eq_norm, dist_eq_norm, he]
  calc
    _ ≤ ‖(R / a) • (x - y)‖ + ‖(R / a - R / b) • y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hA') hsmall
    _ = _ := by norm_num; ring

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [CompleteSpace E] {T : ℝ}

set_option maxHeartbeats 650000 in
-- The clipped and original integral equations agree throughout the retained tube.
/-- Ordinary trajectories approximate every relaxed finite-action trajectory
uniformly when the spatial Lipschitz bounds are uniform on bounded state sets
over the horizon. The original switched system needs no global growth bound. -/
theorem exists_switchedTrajectory_approximation_of_lipschitzOn
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (hLip : ∀ R > (0 : ℝ), ∃ K : ℝ≥0, ∀ i t, t ∈ Icc 0 T →
      LipschitzOnWith K (fun x ↦ F i (t, x)) (Metric.closedBall 0 R))
    (x₀ : E) (w : ℝ → ι → ℝ) (hw : ∀ s, w s ∈ finiteActionSimplex ι)
    (hwm : ∀ i, StronglyMeasurable (fun s ↦ w s i)) (γ : C(Icc 0 T, E))
    (hγ : ∀ t : Icc (0 : ℝ) T, γ t = x₀ + ∫ s in 0..(t : ℝ),
      ∑ i, w s i • F i (s, γ (projIcc 0 T hT s)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → ι) (z : C(Icc 0 T, E)), Measurable u ∧
      IsCaratheodorySolutionOn (fun s ↦ z (projIcc 0 T hT s))
        (fun s x ↦ F (u s) (s, x)) 0 x₀ (Icc 0 T) ∧ ‖z - γ‖ < ε := by
  let R := ‖γ‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨K, hK⟩ := hLip R hR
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
    exact (hK i (cl s) (cl s).2).comp (lipschitzWith_radialClip hR).lipschitzOnWith
      (fun x _ ↦ hb x)
  have hclipγ (s : ℝ) : radialClip R (γ (cl s)) = γ (cl s) :=
    radialClip_eq hR ((ContinuousMap.norm_coe_le_norm γ (cl s)).trans (by dsimp [R]; linarith))
  have hγ' (t : Icc (0 : ℝ) T) : γ t = x₀ +
      ∫ s in 0..(t : ℝ), ∑ i, w s i • f i (s, γ (cl s)) := by
    rw [hγ t]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    have hst : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
    have he : (cl s : ℝ) = s := by simp [cl, projIcc_of_mem hT hst]
    simp [f, he, hclipγ, cl]
  obtain ⟨u, z, hu, hz, hclose⟩ := exists_switchedTrajectory_approximation hT f hf
    (K * 2) hfK x₀ w hw hwm γ hγ' (lt_min hε one_pos)
  have hclipz (s : ℝ) : radialClip R (z (cl s)) = z (cl s) := by
    apply radialClip_eq hR
    have h := (ContinuousMap.norm_coe_le_norm (z - γ) (cl s)).trans_lt
      (hclose.trans_le (min_le_right _ _))
    rw [ContinuousMap.sub_apply] at h
    have he := norm_add_le (z (cl s) - γ (cl s)) (γ (cl s))
    rw [sub_add_cancel] at he
    exact he.trans ((add_le_add h.le (ContinuousMap.norm_coe_le_norm γ (cl s))).trans_eq
      (add_comm _ _))
  refine ⟨u, z, hu, ?_, hclose.trans_le (min_le_left _ _)⟩
  intro t ht
  have ht' := hz t ht
  change z (cl t) = x₀ + ∫ s in 0..t, f (u s) (s, z (cl s)) at ht'
  change z (cl t) = x₀ + ∫ s in 0..t, F (u s) (s, z (cl s))
  rw [ht']
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hst : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have he : (cl s : ℝ) = s := by simp [cl, projIcc_of_mem hT hst]
  simp [f, he, hclipz, cl]

/-- Joint continuity of the spatial Jacobian supplies the local Lipschitz
bounds needed for finite-action chattering in finite dimensions. -/
theorem exists_switchedTrajectory_approximation_of_continuousDerivative [FiniteDimensional ℝ E]
    (hT : 0 ≤ T) (F : ι → ℝ × E → E) (hF : ∀ i, Continuous (F i))
    (DF : ι → ℝ × E → E →L[ℝ] E) (hDF : ∀ i, Continuous (DF i))
    (hd : ∀ i t x, HasFDerivAt (fun y ↦ F i (t, y)) (DF i (t, x)) x)
    (x₀ : E) (w : ℝ → ι → ℝ) (hw : ∀ s, w s ∈ finiteActionSimplex ι)
    (hwm : ∀ i, StronglyMeasurable (fun s ↦ w s i)) (γ : C(Icc 0 T, E))
    (hγ : ∀ t : Icc (0 : ℝ) T, γ t = x₀ + ∫ s in 0..(t : ℝ),
      ∑ i, w s i • F i (s, γ (projIcc 0 T hT s)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → ι) (z : C(Icc 0 T, E)), Measurable u ∧
      IsCaratheodorySolutionOn (fun s ↦ z (projIcc 0 T hT s))
        (fun s x ↦ F (u s) (s, x)) 0 x₀ (Icc 0 T) ∧ ‖z - γ‖ < ε := by
  refine exists_switchedTrajectory_approximation_of_lipschitzOn hT F hF ?_ x₀ w hw hwm γ hγ hε
  intro R _
  have hB (i : ι) : ∃ B ≥ 0, ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.closedBall (0 : E) R,
      ‖DF i (t, x)‖ ≤ B := by
    have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : E) R) :=
      isCompact_Icc.prod (isCompact_closedBall (0 : E) R)
    obtain ⟨B, hBi⟩ := hcomp.exists_bound_of_continuousOn (hDF i).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun t ht x hx ↦ (hBi (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)⟩
  choose B hB₀ hBi using hB
  let K : ℝ≥0 := ⟨∑ i, B i, Finset.sum_nonneg fun i _ ↦ hB₀ i⟩
  refine ⟨K, fun i t ht ↦ (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun x _ ↦ (hd i t x).hasFDerivWithinAt) fun x hx ↦ ?_⟩
  exact (hBi i t ht x hx).trans
    (Finset.single_le_sum (f := B) (fun j _ ↦ hB₀ j) (Finset.mem_univ _))

end OptimalControl

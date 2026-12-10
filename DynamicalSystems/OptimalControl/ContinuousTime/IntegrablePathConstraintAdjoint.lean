/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.NonlinearPathConstraintAdjoint
import DynamicalSystems.Mathlib.Analysis.ODE.BackwardLinearAdjoint
import DynamicalSystems.Mathlib.Analysis.BoundedVariation.Add
import DynamicalSystems.Linear.Trajectory

/-!
# Path measure adjoints with integrable state coefficients

The costate is the sum of an absolutely continuous backward Volterra solution
and the open tail of the physical constraint normals. The tail gives all
jumps. Integral product differentiation and Fubini identify the resulting
costate with the terminal and path first variations.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory DynamicalSystems
open scoped Interval Topology

namespace OptimalControl

private theorem ac_ae_deriv_of_volterra {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {T : ℝ} (hT : 0 ≤ T)
    {f d : ℝ → W} (hd : IntervalIntegrable d volume 0 T)
    (hf : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in 0..t, d s) :
    AbsolutelyContinuousOnInterval f 0 T ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt f (d t) t := by
  constructor
  · have hprim := hd.absolutelyContinuousOnInterval_intervalIntegral_vector left_mem_uIcc
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f 0) 0 T := by
      simpa only [AbsolutelyContinuousOnInterval, dist_self, Finset.sum_const_zero] using
        (tendsto_const_nhds : Tendsto (fun _ ↦ (0 : ℝ)) _ (𝓝 0))
    exact (hc.fun_add hprim).congr (by
      intro t ht
      exact (hf t (uIcc_of_le hT ▸ ht)).symm)
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hder := ae_restrict_of_ae hd.ae_hasDerivAt_integral (s := Ioo 0 T)
    filter_upwards [hder, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have htI' : t ∈ uIcc 0 T := uIcc_of_le hT ▸ Ioo_subset_Icc_self htI
    apply ((ht htI' 0 left_mem_uIcc).const_add (f 0)).congr_of_eventuallyEq
    exact eventuallyEq_of_mem (Icc_mem_nhds htI.1 htI.2) hf

private theorem integral_clm_apply_of_volterra {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T)
    {r rd : ℝ → E →L[ℝ] ℝ} {x xd : ℝ → E}
    (hrd : IntervalIntegrable rd volume 0 T) (hxd : IntervalIntegrable xd volume 0 T)
    (hr : ∀ t ∈ Icc 0 T, r t = r 0 + ∫ s in 0..t, rd s)
    (hx : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in 0..t, xd s) :
    (∫ t in 0..T, rd t (x t) + r t (xd t)) = r T (x T) - r 0 (x 0) := by
  obtain ⟨hra, hr'⟩ := ac_ae_deriv_of_volterra hT hrd hr
  obtain ⟨hxa, hx'⟩ := ac_ae_deriv_of_volterra hT hxd hx
  have hp := hra.clm_apply hxa
  have he : deriv (fun t ↦ r t (x t)) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t ↦ rd t (x t) + r t (xd t) := by
    filter_upwards [hr', hx'] with t ht hs
    simpa only [add_comm] using (ht.clm_apply hs).deriv
  rw [← hp.integral_deriv_eq_sub, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT]
  exact integral_congr_ae he.symm

private theorem indexed_path_prefix {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : ℝ} (v : ℝ → W) (t : Icc (0 : ℝ) T) :
    ∫ s in Iio (t : ℝ), v s ∂volume.restrict (Icc 0 T) = ∫ s in 0..(t : ℝ), v s := by
  rw [Measure.restrict_restrict measurableSet_Iio, intervalIntegral.integral_of_le t.property.1]
  have he : Iio (t : ℝ) ∩ Icc 0 T = Ico 0 (t : ℝ) := by
    ext s
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans t.property.2⟩⟩
  rw [he, integral_Ico_eq_integral_Ioc]

variable {E Ω ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {T : ℝ}

set_option maxHeartbeats 600000 in
-- The proof assembles the adjoint, its measure balance, and the response pairing.
set_option maxSynthPendingDepth 12 in
/-- The response pairing with a free initial variation uses the left limit
of the initial costate. This includes any state constraint mass at time zero. -/
theorem exists_pathConstraintAdjoint_initialPairing_of_intervalIntegrable
    (hT : 0 ≤ T) (κ : Ω → Icc (0 : ℝ) T) (hκ : Continuous κ)
    (n : Ω → E →L[ℝ] ℝ) (hn : Continuous n) (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : ℝ → E →L[ℝ] E) (hA : IntervalIntegrable A volume 0 T) (terminal : E →L[ℝ] ℝ)
    (b : ι → ℝ → E) (η : ι → C(Icc (0 : ℝ) T, E))
    (hb : ∀ i, IntervalIntegrable (b i) volume 0 T)
    (hη : ∀ i (t : Icc (0 : ℝ) T), η i t = η i ⟨0, le_rfl, hT⟩ + ∫ s in 0..(t : ℝ),
      A s (η i (projIcc 0 T hT s)) + b i s) :
    ∃ p, IsPathMeasureAdjoint Ω T hT κ n μ A terminal p ∧
      ∀ i, terminal (η i ⟨T, hT, le_rfl⟩) + (∫ q, n q (η i (κ q)) ∂μ) =
        Function.leftLim p 0 (η i ⟨0, le_rfl, hT⟩) + ∫ s in Icc (0 : ℝ) T, p s (b i s) := by
  let κr (q : Ω) : ℝ := κ q
  let ν := volume.restrict (Icc (0 : ℝ) T)
  let m (t : ℝ) := ∫ q in {q | t < κr q}, n q ∂μ
  have hκr : Continuous κr := continuous_subtype_val.comp hκ
  have hnI : Integrable n μ := hn.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hmI : Integrable m ν := MeasureAdjoint.integrable_indexed_tail κr hκr hnI
  have hmB (t : ℝ) : ‖m t‖ ≤ ∫ q, ‖n q‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hnI.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
  have hmT : m T = 0 := by
    have he : {q | T < κr q} = ∅ := eq_empty_iff_forall_notMem.2 fun q h ↦
      not_lt_of_ge (κ q).property.2 h
    simp [m, he]
  let L : (E →L[ℝ] E) →L[ℝ] ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip
  have hL : IntervalIntegrable (fun t ↦ L (A t)) volume 0 T :=
    intervalIntegrable_iff.2 (L.integrable_comp hA.def')
  have hmA : IntervalIntegrable (fun t ↦ (m t).comp (A t)) volume 0 T := by
    have hAi : Integrable A ν := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hA
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
    exact (hAi.norm.mul_const (∫ q, ‖n q‖ ∂μ)).mono'
      ((continuous_fst.clm_comp continuous_snd).comp_aestronglyMeasurable
        (hmI.aestronglyMeasurable.prodMk hAi.aestronglyMeasurable))
      (Eventually.of_forall fun t ↦ ((m t).opNorm_comp_le (A t)).trans
        (by rw [mul_comm ‖A t‖]; exact mul_le_mul_of_nonneg_right (hmB t) (norm_nonneg _)))
  obtain ⟨r, hr, hrT, hrI, _, hrVol⟩ := exists_backward_linearVolterra hT hL hmA terminal
  let p (t : ℝ) := r t + m t
  have hsum (t : ℝ) : L (A t) (r t) + (m t).comp (A t) = (p t).comp (A t) := by
    simp [L, p, ContinuousLinearMap.add_comp]
  have hpI : IntervalIntegrable (fun t ↦ (p t).comp (A t)) volume 0 T := by
    simpa only [hsum] using hrI
  have hrV (t : ℝ) (ht : t ∈ Icc 0 T) :
      r t = r 0 + ∫ s in 0..t, -((p s).comp (A s)) := by
    rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]
    simpa only [hsum] using hrVol t ht
  have hrAC := (ac_ae_deriv_of_volterra hT hpI.neg hrV).1
  have hpT : p T = terminal := by simp [p, hrT, hmT]
  have hpint : Integrable p ν := (hr.continuousOn.integrableOn_compact isCompact_Icc).add hmI
  have hBV : BoundedVariationOn p (Icc 0 T) := by
    have hr' : BoundedVariationOn r (Icc 0 T) := by
      simpa only [uIcc_of_le hT] using hrAC.boundedVariationOn
    exact hr'.add ((MeasureAdjoint.boundedVariation_indexed_tail κr hκr hnI).mono
      (subset_univ _))
  refine ⟨p, ⟨hpT, hBV, fun t ↦ hr.continuousWithinAt.add
    (MeasureAdjoint.continuousWithinAt_indexed_tail κr hκr hnI t), ?_, ?_, hpint⟩, ?_⟩
  · intro a c ha hac hc
    have haI : a ∈ Icc 0 T := ⟨ha, hac.trans hc⟩
    have hcI : c ∈ Icc 0 T := ⟨ha.trans hac, hc⟩
    have hsub := intervalIntegral.integral_interval_sub_left
      (hpI.subinterval left_mem_uIcc (uIcc_of_le hT ▸ hcI))
      (hpI.subinterval left_mem_uIcc (uIcc_of_le hT ▸ haI))
    have hm := MeasureAdjoint.indexed_tail_sub κr hκr hnI hac
    change m a - m c = _ at hm
    change r c + m c - (r a + m a) = _
    rw [hrV a haI, hrV c hcI, intervalIntegral.integral_neg, intervalIntegral.integral_neg,
      ← hsub, ← hm]
    abel
  · intro t
    have hl : Function.leftLim p t = r t + ∫ q in {q | t ≤ κr q}, n q ∂μ := by
      apply leftLim_eq_of_tendsto
      exact (hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
        (MeasureAdjoint.tendsto_indexed_tail_left κr hκr hnI t)
    have hm := MeasureAdjoint.indexed_closed_tail_sub_open κr hκr hnI t
    rw [hl, ← hm]
    dsimp only [p, m]
    abel
  · intro i
    let x (t : ℝ) := η i (projIcc 0 T hT t)
    let xd (t : ℝ) := A t (x t) + b i t
    have hx₀ : x 0 = η i ⟨0, le_rfl, hT⟩ := by
      simp [x]
    have hxC : Continuous x := (η i).continuous.comp continuous_projIcc
    have hxd : IntervalIntegrable xd volume 0 T :=
      (intervalIntegrable_apply_of_continuousOn hT hA hxC.continuousOn).add (hb i)
    have hxV (t : ℝ) (ht : t ∈ Icc 0 T) : x t = x 0 + ∫ s in 0..t, xd s := by
      simpa only [hx₀, x, xd, projIcc_of_mem hT ht] using hη i (projIcc 0 T hT t)
    have hIBP := integral_clm_apply_of_volterra hT hpI.neg hxd hrV hxV
    have hIBP' : (∫ t, r t (b i t) - m t (A t (x t)) ∂ν) =
        terminal (x T) - r 0 (x 0) := by
      simp only [hrT, ← integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hT] at hIBP
      rw [← hIBP]
      apply integral_congr_ae
      exact Eventually.of_forall fun t ↦ by
        change r t (b i t) - m t (A t (x t)) =
          (-((p t).comp (A t))) (x t) + r t (xd t)
        simp only [xd, p, ContinuousLinearMap.comp_apply, neg_apply, add_apply, map_add]
        ring
    have hxi : Integrable xd ν := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hxd
    have hPath : (∫ q, n q (η i (κ q) - x 0) ∂μ) = ∫ t, m t (xd t) ∂ν := by
      rw [← MeasureAdjoint.integral_indexed_tail_pairing κr hκr hnI hxi]
      apply integral_congr_ae
      exact Eventually.of_forall fun q ↦ by
        have he : x (κ q) = η i (κ q) := by
          simp only [x, projIcc_of_mem hT (κ q).property]
        change n q (η i (κ q) - x 0) = n q (∫ s in Iio (κ q : ℝ), xd s ∂ν)
        rw [← he, indexed_path_prefix xd (κ q), hxV _ (κ q).property, add_sub_cancel_left]
    have hPathFull : ∫ q, n q (η i (κ q)) ∂μ =
        (∫ q, n q ∂μ) (x 0) + ∫ t, m t (xd t) ∂ν := by
      let ev := ContinuousLinearMap.apply ℝ ℝ (x 0)
      have hηn : Continuous (fun q ↦ n q (η i (κ q))) :=
        hn.clm_apply ((η i).continuous.comp hκ)
      have hηi : Integrable (fun q ↦ n q (η i (κ q))) μ :=
        hηn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hni : Integrable (fun q ↦ n q (x 0)) μ := ev.integrable_comp hnI
      rw [← hPath, show (∫ q, n q ∂μ) (x 0) = ∫ q, n q (x 0) ∂μ from
        ev.integral_comp_comm hnI |>.symm]
      simp only [map_sub]
      rw [integral_sub hηi hni]
      ring
    have hpInit : Function.leftLim p 0 = r 0 + ∫ q, n q ∂μ := by
      have he : {q | (0 : ℝ) ≤ κr q} = univ := eq_univ_of_forall (fun q ↦ (κ q).2.1)
      apply leftLim_eq_of_tendsto
      have ht := MeasureAdjoint.tendsto_indexed_tail_left κr hκr hnI 0
      rw [he, setIntegral_univ] at ht
      exact (hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add ht
    have hri : Integrable (fun t ↦ r t (b i t)) ν :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1
        (AffineIntegralResponse.intervalIntegrable_clm_apply hr (hb i))
    have hmi := MeasureAdjoint.integrable_indexed_tail_apply κr hκr hnI
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 (hb i))
    have hmAi := MeasureAdjoint.integrable_indexed_tail_apply κr hκr hnI
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).1
        (intervalIntegrable_apply_of_continuousOn hT hA hxC.continuousOn))
    have hPath' : ∫ t, m t (xd t) ∂ν =
        (∫ t, m t (A t (x t)) ∂ν) + ∫ t, m t (b i t) ∂ν := by
      simp only [xd, map_add]
      exact integral_add hmAi hmi
    have hTx : x T = η i ⟨T, hT, le_rfl⟩ := by
      simp [x]
    rw [← hTx, hPathFull, hPath', ← hx₀, hpInit, ← sub_add_cancel (terminal (x T)) (r 0 (x 0)),
      ← hIBP', integral_sub hri hmAi]
    simp only [p, add_apply]
    rw [integral_add hri hmi]
    ring

omit [CompleteSpace E] in
private theorem initialResponse_zero (hT : 0 ≤ T) (A : ℝ → E →L[ℝ] E)
    (b : ι → ℝ → E) (η : ι → C(Icc (0 : ℝ) T, E))
    (hη : ∀ i (t : Icc (0 : ℝ) T), η i t = ∫ s in 0..(t : ℝ),
      A s (η i (projIcc 0 T hT s)) + b i s) (i : ι) :
    η i ⟨0, le_rfl, hT⟩ = 0 := by
  simpa using hη i ⟨0, le_rfl, hT⟩

/-- The indexed path adjoint and its response pairing require only an
interval-integrable state coefficient and interval-integrable forcing. -/
theorem exists_pathConstraintAdjoint_pairing_of_intervalIntegrable
    (hT : 0 ≤ T) (κ : Ω → Icc (0 : ℝ) T) (hκ : Continuous κ)
    (n : Ω → E →L[ℝ] ℝ) (hn : Continuous n) (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : ℝ → E →L[ℝ] E) (hA : IntervalIntegrable A volume 0 T) (terminal : E →L[ℝ] ℝ)
    (b : ι → ℝ → E) (η : ι → C(Icc (0 : ℝ) T, E))
    (hb : ∀ i, IntervalIntegrable (b i) volume 0 T)
    (hη : ∀ i (t : Icc (0 : ℝ) T), η i t = ∫ s in 0..(t : ℝ),
      A s (η i (projIcc 0 T hT s)) + b i s) :
    ∃ p, IsPathMeasureAdjoint Ω T hT κ n μ A terminal p ∧
      ∀ i, terminal (η i ⟨T, hT, le_rfl⟩) + (∫ q, n q (η i (κ q)) ∂μ) =
        ∫ s in Icc (0 : ℝ) T, p s (b i s) := by
  have h₀ := initialResponse_zero hT A b η hη
  obtain ⟨p, hp, hpair⟩ := exists_pathConstraintAdjoint_initialPairing_of_intervalIntegrable
    hT κ hκ n hn μ A hA terminal b η hb (fun i t ↦ by simpa only [h₀ i, zero_add] using hη i t)
  exact ⟨p, hp, fun i ↦ by simpa only [h₀ i, map_zero, zero_add] using hpair i⟩

end OptimalControl

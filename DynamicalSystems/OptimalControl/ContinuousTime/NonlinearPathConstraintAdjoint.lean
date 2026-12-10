/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.AffineIntegralResponse
public import DynamicalSystems.Mathlib.Analysis.ODE.MeasureAdjointBalance
public import DynamicalSystems.Mathlib.Analysis.ODE.StateTransitionExistence
public import Mathlib.Topology.ContinuousMap.ContinuousMapZero
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded-variation adjoints for actual nonlinear first variations

The Volterra equation for a state variation gives its response through the
continuous linearized state transition. Pairing that response against the
compact indexed path measure constructs the measure adjoint. Testing all
continuous control directions then gives almost-everywhere stationarity.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval NNReal ContDiff

namespace OptimalControl

variable {E V Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {T : ℝ}

private theorem integral_prefix_Icc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : ℝ → W) (t : Icc (0 : ℝ) T) :
    ∫ s in Iio (t : ℝ), v s ∂volume.restrict (Icc 0 T) = ∫ s in 0..(t : ℝ), v s := by
  rw [Measure.restrict_restrict measurableSet_Iio, intervalIntegral.integral_of_le t.property.1]
  have he : Iio (t : ℝ) ∩ Icc 0 T = Ico 0 (t : ℝ) := by
    ext s
    constructor
    · exact fun h ↦ ⟨h.2.1, h.1⟩
    · exact fun h ↦ ⟨h.2, h.1, h.2.le.trans t.property.2⟩
  rw [he, integral_Ico_eq_integral_Ioc]

omit [FiniteDimensional ℝ E] in
/-- Variation of constants for a Volterra solution with integrable forcing. -/
theorem response_of_volterra_integrable (hT : 0 ≤ T) {A : ℝ → E →L[ℝ] E}
    {Phi : ℝ → ℝ → E →L[ℝ] E} (hPhi : IsStateTransition A Phi) (hA : Continuous A)
    {b : ℝ → E} (hb : IntervalIntegrable b volume 0 T) (η : C(Icc 0 T, E))
    (hη : ∀ t : Icc (0 : ℝ) T,
      η t = ∫ s in 0..(t : ℝ), A s (η (projIcc 0 T hT s)) + b s)
    (t : Icc (0 : ℝ) T) :
    η t = Phi t 0 (∫ s in 0..(t : ℝ), Phi 0 s (b s)) := by
  let y (s : ℝ) := η (projIcc 0 T hT s)
  have hy : Continuous y := η.continuous.comp continuous_projIcc
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      y s = (0 : E) + ∫ r in 0..s, A r (y r) + b r := by
    simpa only [zero_add, projIcc_of_mem hT hs, y] using hη (projIcc 0 T hT s)
  have hr := AffineIntegralResponse.eq_response_of_integral_eq hPhi hA hT (0 : E)
    hb hy.continuousOn he t t.property
  have ht : (t : ℝ) ∈ uIcc 0 T := by simp [uIcc_of_le hT]
  rw [AffineIntegralResponse.response_eq_reference hPhi _ _ _
    (hb.mono_set (uIcc_subset_uIcc_left ht)), zero_add] at hr
  simpa only [y, projIcc_of_mem hT t.property] using hr

omit [FiniteDimensional ℝ E] in
/-- Variation of constants for a Volterra solution specified on the compact horizon. -/
theorem response_of_volterra (hT : 0 ≤ T) {A : ℝ → E →L[ℝ] E}
    {Phi : ℝ → ℝ → E →L[ℝ] E} (hPhi : IsStateTransition A Phi) (hA : Continuous A)
    {b : ℝ → E} (hb : Continuous b) (η : C(Icc 0 T, E))
    (hη : ∀ t : Icc (0 : ℝ) T,
      η t = ∫ s in 0..(t : ℝ), A s (η (projIcc 0 T hT s)) + b s)
    (t : Icc (0 : ℝ) T) :
    η t = Phi t 0 (∫ s in 0..(t : ℝ), Phi 0 s (b s)) :=
  response_of_volterra_integrable hT hPhi hA (hb.intervalIntegrable _ _) η hη t

variable (Ω) in
/-- The state multiplier has the right-continuous BV representative with the
whole active time fiber in each jump. -/
structure IsNonlinearPathAdjoint (T : ℝ) (hT : 0 ≤ T)
    (κ : Ω → Icc (0 : ℝ) T) (n : Ω → E →L[ℝ] ℝ) (μ : Measure Ω)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (B : C(Icc (0 : ℝ) T, V →L[ℝ] E))
    (terminal : E →L[ℝ] ℝ) (p : ℝ → E →L[ℝ] ℝ) : Prop where
  terminal_eq : p T = terminal
  boundedVariation : BoundedVariationOn p (Icc 0 T)
  right_continuous : ∀ t, ContinuousWithinAt p (Ici t) t
  increment : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
    p b - p a = -(∫ s in a..b, (p s).comp (A (projIcc 0 T hT s))) -
      ∫ q in {q | a < (κ q : ℝ) ∧ (κ q : ℝ) ≤ b}, n q ∂μ
  jump : ∀ t, p t - Function.leftLim p t = -(∫ q in {q | (κ q : ℝ) = t}, n q ∂μ)
  stationarity : ∀ᵐ t ∂volume.restrict (Icc 0 T), (p t).comp (B (projIcc 0 T hT t)) = 0

variable (Ω) in
/-- The measure adjoint balance and integrability used to pair state
variations with measurable control directions. -/
structure IsPathMeasureAdjoint (T : ℝ) (hT : 0 ≤ T)
    (κ : Ω → Icc (0 : ℝ) T) (n : Ω → E →L[ℝ] ℝ) (μ : Measure Ω)
    (A : ℝ → E →L[ℝ] E)
    (terminal : E →L[ℝ] ℝ) (p : ℝ → E →L[ℝ] ℝ) : Prop where
  terminal_eq : p T = terminal
  boundedVariation : BoundedVariationOn p (Icc 0 T)
  right_continuous : ∀ t, ContinuousWithinAt p (Ici t) t
  increment : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
    p b - p a = -(∫ s in a..b, (p s).comp (A s)) -
      ∫ q in {q | a < (κ q : ℝ) ∧ (κ q : ℝ) ≤ b}, n q ∂μ
  jump : ∀ t, p t - Function.leftLim p t = -(∫ q in {q | (κ q : ℝ) = t}, n q ∂μ)
  integrable : Integrable p (volume.restrict (Icc 0 T))

/-- The same BV costate pairs the terminal and path variations with every
integrable inhomogeneity in a family of actual Volterra responses. -/
theorem exists_pathConstraintAdjoint_pairing {ι : Type*}
    (hT : 0 ≤ T) (κ : Ω → Icc (0 : ℝ) T) (hκ : Continuous κ)
    (n : Ω → E →L[ℝ] ℝ) (hn : Continuous n) (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (terminal : E →L[ℝ] ℝ)
    (b : ι → ℝ → E) (η : ι → C(Icc (0 : ℝ) T, E))
    (hb : ∀ i, IntervalIntegrable (b i) volume 0 T)
    (hη : ∀ i (t : Icc (0 : ℝ) T), η i t = ∫ s in 0..(t : ℝ),
      A (projIcc 0 T hT s) (η i (projIcc 0 T hT s)) + b i s) :
    ∃ p, IsPathMeasureAdjoint Ω T hT κ n μ
      (fun s ↦ A (projIcc 0 T hT s)) terminal p ∧
      ∀ i, terminal (η i ⟨T, hT, le_rfl⟩) + (∫ q, n q (η i (κ q)) ∂μ) =
        ∫ s in Icc (0 : ℝ) T, p s (b i s) := by
  let Ac (t : ℝ) := A (projIcc 0 T hT t)
  let κr (q : Ω) : ℝ := κ q
  let ν := volume.restrict (Icc (0 : ℝ) T)
  have hAc : Continuous Ac := A.continuous.comp continuous_projIcc
  have hκr : Continuous κr := continuous_subtype_val.comp hκ
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn A.continuous.continuousOn
  obtain ⟨Phi, hPhi⟩ := exists_stateTransition_of_continuous_bounded
    (K := ⟨max K 0, le_max_right _ _⟩) hAc fun t ↦
      (hK (projIcc 0 T hT t) (mem_univ _)).trans (le_max_left _ _)
  let W (q : Ω) := (n q).comp (Phi (κr q) 0)
  let terminalRef := terminal.comp (Phi T 0)
  let p := MeasureAdjoint.indexedPropagatedCostate κr Phi μ W terminalRef
  let tail (t : ℝ) := ∫ q in {q | t < κr q}, W q ∂μ
  have hP₀ : Continuous (Phi 0) := hPhi.continuous.comp (continuous_const.prodMk continuous_id)
  have hP₁ : Continuous (fun t ↦ Phi t 0) :=
    hPhi.continuous.comp (continuous_id.prodMk continuous_const)
  have hW : Integrable W μ :=
    (hn.clm_comp (hP₁.comp hκr)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hphysical (q : Ω) : (W q).comp (Phi 0 (κr q)) = n q := by
    simp only [W, ContinuousLinearMap.comp_assoc, hPhi.cocycle, hPhi.diag,
      ContinuousLinearMap.comp_id]
  have hpT : p T = terminal := by
    have hset : {q | T < κr q} = ∅ := eq_empty_iff_forall_notMem.2 fun q h ↦
      not_lt_of_ge (κ q).property.2 h
    simp only [p, MeasureAdjoint.indexedPropagatedCostate, hset,
      setIntegral_empty, add_zero,
      terminalRef, ContinuousLinearMap.comp_assoc, hPhi.cocycle, hPhi.diag,
      ContinuousLinearMap.comp_id]
  have htail : Integrable tail ν := MeasureAdjoint.integrable_indexed_tail κr hκr hW
  have hpint : Integrable p ν := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP₀.continuousOn
    have hl : Integrable (fun t ↦ terminalRef + tail t) ν :=
      (integrable_const terminalRef).add htail
    apply ((hl.norm).mul_const M).mono'
    · change AEStronglyMeasurable (fun t ↦ (terminalRef + tail t).comp (Phi 0 t)) ν
      exact (continuous_fst.clm_comp continuous_snd).comp_aestronglyMeasurable
          (hl.aestronglyMeasurable.prodMk hP₀.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) T) measurableSet_Icc]
        with t ht
      exact ((terminalRef + tail t).opNorm_comp_le (Phi 0 t)).trans
        (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _))
  have htest (i : ι) : terminal (η i ⟨T, hT, le_rfl⟩) + (∫ q, n q (η i (κ q)) ∂μ) =
      ∫ t, p t (b i t) ∂ν := by
    let F (t : ℝ) := Phi 0 t (b i t)
    have hF : IntervalIntegrable F volume 0 T :=
      AffineIntegralResponse.intervalIntegrable_clm_apply hP₀ (hb i)
    have hiF : Integrable F ν := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hF
    have hresp (t : Icc (0 : ℝ) T) : η i t = Phi t 0 (∫ s in Iio (t : ℝ), F s ∂ν) := by
      rw [integral_prefix_Icc]
      exact response_of_volterra_integrable hT hPhi hAc (hb i) (η i) (hη i) t
    have hret (q : Ω) : n q (η i (κ q)) = W q (∫ s in Iio (κr q), F s ∂ν) := by
      rw [hresp]
      rfl
    have hfull : (∫ s in Iio T, F s ∂ν) = ∫ s, F s ∂ν := by
      rw [Measure.restrict_restrict measurableSet_Iio]
      have he : Iio T ∩ Icc (0 : ℝ) T =ᵐ[volume] Icc (0 : ℝ) T := by
        filter_upwards [Measure.ae_ne volume T] with t ht
        apply propext
        constructor
        · exact fun h ↦ h.2
        · exact fun h ↦ ⟨lt_of_le_of_ne h.2 ht, h⟩
      rw [Measure.restrict_congr_set he]
    calc
      _ = terminalRef (∫ s, F s ∂ν) +
          ∫ q, W q (∫ s in Iio (κr q), F s ∂ν) ∂μ := by
        rw [hresp, hfull]
        simp_rw [hret]
        rfl
      _ = _ := by
        rw [MeasureAdjoint.integral_indexed_tail_pairing κr hκr hW hiF,
          ← terminalRef.integral_comp_comm hiF]
        exact (integral_add (terminalRef.integrable_comp hiF)
          (MeasureAdjoint.integrable_indexed_tail_apply κr hκr hW hiF)).symm
  refine ⟨p, ⟨hpT,
    MeasureAdjoint.indexed_propagated_boundedVariation κr hκr hW terminalRef hPhi hAc 0 T,
    MeasureAdjoint.indexed_propagated_right_continuous κr hκr hW terminalRef hPhi,
      ?_, ?_, hpint⟩, htest⟩
  · intro a b _ hab _
    simpa only [p, hphysical] using
      MeasureAdjoint.indexed_propagated_increment κr hκr hW terminalRef hPhi hAc hab
  · intro t
    have he := MeasureAdjoint.indexed_propagated_jump κr hκr hW terminalRef hPhi t
    rw [he]
    let L := (ContinuousLinearMap.compL ℝ E E ℝ).flip (Phi 0 t)
    change -(L (∫ q in {q | κr q = t}, W q ∂μ)) = _
    rw [← L.integral_comp_comm hW.integrableOn]
    congr 1
    refine setIntegral_congr_fun (isClosed_eq hκr continuous_const).measurableSet fun q hq ↦ ?_
    change κr q = t at hq
    change (W q).comp (Phi 0 t) = n q
    rw [← hq, hphysical]

/-- A stationary first variation satisfying the actual Volterra response equation
has a bounded-variation adjoint and pointwise control stationarity almost everywhere. -/
theorem exists_nonlinearPathAdjoint_of_volterra_stationarity
    (hT : 0 ≤ T) (κ : Ω → Icc (0 : ℝ) T) (hκ : Continuous κ)
    (n : Ω → E →L[ℝ] ℝ) (hn : Continuous n) (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (B : C(Icc (0 : ℝ) T, V →L[ℝ] E))
    (terminal : E →L[ℝ] ℝ) (η : C(Icc (0 : ℝ) T, V) → C(Icc (0 : ℝ) T, E))
    (hη : ∀ d (t : Icc (0 : ℝ) T), η d t = ∫ s in 0..(t : ℝ),
      A (projIcc 0 T hT s) (η d (projIcc 0 T hT s)) + B (projIcc 0 T hT s) (d (projIcc 0 T hT s)))
    (hstation : ∀ d, terminal (η d ⟨T, hT, le_rfl⟩) + ∫ q, n q (η d (κ q)) ∂μ = 0) :
    ∃ p, IsNonlinearPathAdjoint Ω T hT κ n μ A B terminal p := by
  let ν := volume.restrict (Icc (0 : ℝ) T)
  let Bc (t : ℝ) := B (projIcc 0 T hT t)
  let b (d : C(Icc (0 : ℝ) T, V)) (t : ℝ) := Bc t (d (projIcc 0 T hT t))
  have hBc : Continuous Bc := B.continuous.comp continuous_projIcc
  obtain ⟨p, hp, hpair⟩ := exists_pathConstraintAdjoint_pairing hT κ hκ n hn μ A terminal b η
    (fun d ↦ (hBc.clm_apply (d.continuous.comp continuous_projIcc)).intervalIntegrable _ _) hη
  have hcov : Integrable (fun t ↦ (p t).comp (Bc t)) ν := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc.continuousOn
    apply (hp.integrable.norm.mul_const M).mono'
    · exact (continuous_fst.clm_comp continuous_snd).comp_aestronglyMeasurable
        (hp.integrable.aestronglyMeasurable.prodMk hBc.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) T) measurableSet_Icc]
        with t ht
      exact ((p t).opNorm_comp_le (Bc t)).trans
        (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _))
  have htest (d : C(Icc (0 : ℝ) T, V)) :
      ∫ t, (p t).comp (Bc t) (d (projIcc 0 T hT t)) ∂ν = 0 :=
    (hpair d).symm.trans (hstation d)
  have hstat : ∀ᵐ t ∂ν, (p t).comp (Bc t) = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hcov.locallyIntegrable
    intro g hg _
    have hi : Integrable (fun t ↦ g t • (p t).comp (Bc t)) ν := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
      apply (hcov.norm.const_mul C).mono'
      · exact hg.continuous.aestronglyMeasurable.smul hcov.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) T) measurableSet_Icc]
          with t ht
        exact (norm_smul_le (g t) ((p t).comp (Bc t))).trans
          (mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _))
    ext u
    rw [ContinuousLinearMap.integral_apply hi, zero_apply]
    let d : C(Icc (0 : ℝ) T, V) := ⟨fun t ↦ g t • u,
      (hg.continuous.comp continuous_subtype_val).smul continuous_const⟩
    rw [← htest d]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) T) measurableSet_Icc]
      with t ht
    simp only [smul_apply, d, ContinuousMap.coe_mk,
      projIcc_of_mem hT ht, map_smul]
  exact ⟨p, hp.terminal_eq, hp.boundedVariation, hp.right_continuous, hp.increment, hp.jump,
    hstat⟩

end OptimalControl

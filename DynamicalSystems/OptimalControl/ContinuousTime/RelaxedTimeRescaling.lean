/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedTrajectories
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Time rescaling of relaxed controls and variable-endpoint Bolza problems

Berkovitz and Medhin, *Nonlinear Optimal Control Theory* (2012), §7.11,
equations (7.11.1)–(7.11.5), reduce the variable-endpoint relaxed problem to
unit time. This module proves the correspondence for compact control spaces
using the library's normalized occupation measures and Volterra trajectories.

Time rescaling transports the occupation measure and each Volterra integral,
preserves endpoint admissibility, and preserves the actual Bolza cost.
The augmented comparator ranges over all initial states and positive
durations of the clock system. The clock equations enforce duration consistency,
so the endpoint set can constrain just the physical time and state coordinates.

The statement concerns transport of the optimization problem. Necessary
conditions for the augmented free-initial Bolza problem require their own
maximum-principle theorem.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal

namespace OptimalControl

/-- Linear time rescaling between the unit interval and a positive horizon. -/
noncomputable def scaleControlTime (T : ℝ) (hT : 0 < T) : ControlTime 1 ≃ₜ ControlTime T where
  toFun := fun s ↦ ⟨T * s, mul_nonneg hT.le s.2.1, by
    simpa using mul_le_mul_of_nonneg_left s.2.2 hT.le⟩
  invFun := fun t ↦ ⟨(t : ℝ) / T, div_nonneg t.2.1 hT.le, (div_le_one hT).mpr t.2.2⟩
  left_inv := fun s ↦ Subtype.ext (mul_div_cancel_left₀ (s : ℝ) hT.ne')
  right_inv := fun t ↦ Subtype.ext (by
    change T * ((t : ℝ) / T) = t
    field_simp)
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.div_const T).subtype_mk _

@[simp]
theorem coe_scaleControlTime (T : ℝ) (hT : 0 < T) (s : ControlTime 1) :
    (scaleControlTime T hT s : ℝ) = T * s := rfl

@[simp]
theorem scaleControlTime_zero (T : ℝ) (hT : 0 < T) :
    scaleControlTime T hT (timeZero 1 zero_le_one) = timeZero T hT.le := by
  ext
  change T * 0 = 0
  simp

@[simp]
theorem scaleControlTime_end (T : ℝ) (hT : 0 < T) :
    scaleControlTime T hT (timeEnd 1 zero_le_one) = timeEnd T hT.le := by
  ext
  change T * 1 = T
  simp

theorem scaleControlTime_le_iff (T : ℝ) (hT : 0 < T) (r s : ControlTime 1) :
    scaleControlTime T hT r ≤ scaleControlTime T hT s ↔ r ≤ s :=
  (mul_le_mul_iff_right₀ hT)

theorem scaleControlTime_lt_iff (T : ℝ) (hT : 0 < T) (r s : ControlTime 1) :
    scaleControlTime T hT r < scaleControlTime T hT s ↔ r < s :=
  (mul_lt_mul_iff_right₀ hT)

private theorem map_horizonProbability_val (T : ℝ) (hT : 0 < T) :
    (horizonProbability T hT).toMeasure.map ((↑) : ControlTime T → ℝ) =
      (ENNReal.ofReal T)⁻¹ • volume.restrict (Icc 0 T) := by
  change Measure.map _ ((ENNReal.ofReal T)⁻¹ • horizonVolume T) = _
  rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable, map_horizonVolume]

private theorem map_restricted_volume_scale (T : ℝ) (hT : 0 < T) :
    (volume.restrict (Icc (0 : ℝ) 1)).map (T * ·) =
      (ENNReal.ofReal T)⁻¹ • volume.restrict (Icc 0 T) := by
  ext A hA
  rw [Measure.map_apply (measurable_const_mul T) hA,
    Measure.restrict_apply ((measurable_const_mul T) hA),
    Measure.smul_apply, Measure.restrict_apply hA]
  have hI : (T * ·) ⁻¹' Icc (0 : ℝ) T = Icc 0 1 := by
    ext s
    have h₀ : 0 ≤ T * s ↔ 0 ≤ s := by
      simpa only [mul_zero] using
        (mul_le_mul_iff_right₀ hT : T * 0 ≤ T * s ↔ 0 ≤ s)
    have h₁ : T * s ≤ T ↔ s ≤ 1 := by
      simpa only [mul_one] using
        (mul_le_mul_iff_right₀ hT : T * s ≤ T * 1 ↔ s ≤ 1)
    exact and_congr h₀ h₁
  rw [← hI, ← preimage_inter, Real.volume_preimage_mul_left hT.ne']
  rw [abs_of_pos (inv_pos.mpr hT), ENNReal.ofReal_inv_of_pos hT]
  rfl

/-- Rescaling unit time preserves the normalized Lebesgue marginal. -/
theorem map_horizonProbability_scale (T : ℝ) (hT : 0 < T) :
    (horizonProbability 1 zero_lt_one).toMeasure.map (scaleControlTime T hT) =
      (horizonProbability T hT).toMeasure := by
  let i : ControlTime T → ℝ := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe measurableSet_Icc
  apply hi.map_injective
  rw [Measure.map_map hi.measurable (scaleControlTime T hT).continuous.measurable]
  change ((horizonProbability 1 zero_lt_one).toMeasure.map
    ((T * ·) ∘ (Subtype.val : ControlTime 1 → ℝ))) = _
  rw [← Measure.map_map (measurable_const_mul T) measurable_subtype_coe]
  rw [map_horizonProbability_val, map_horizonProbability_val]
  simpa only [ENNReal.ofReal_one, inv_one, one_smul] using map_restricted_volume_scale T hT


section Controls

variable {τ σ U : Type*} [MeasurableSpace τ] [MeasurableSpace σ] [MeasurableSpace U]

/-- Push the time coordinate of an occupation measure through a measurable
equivalence that carries the prescribed marginal to the new one. -/
noncomputable def RelaxedControl.reindexTime (e : τ ≃ᵐ σ)
    {ν : ProbabilityMeasure τ} {η : ProbabilityMeasure σ}
    (he : ν.toMeasure.map e = η.toMeasure) (ρ : RelaxedControl τ U ν) :
    RelaxedControl σ U η := by
  let eU := e.prodCongr (MeasurableEquiv.refl U)
  refine ⟨ρ.1.map eU, ?_⟩
  apply Subtype.ext
  change Measure.map Prod.fst (Measure.map eU ρ.measure) = η.toMeasure
  rw [Measure.map_map measurable_fst eU.measurable]
  change Measure.map (e ∘ Prod.fst) ρ.measure = η.toMeasure
  rw [← Measure.map_map e.measurable measurable_fst]
  change Measure.map e ρ.measure.fst = η.toMeasure
  rw [ρ.fst_measure]
  exact he

@[simp]
theorem RelaxedControl.reindexTime_measure (e : τ ≃ᵐ σ)
    {ν : ProbabilityMeasure τ} {η : ProbabilityMeasure σ}
    (he : ν.toMeasure.map e = η.toMeasure) (ρ : RelaxedControl τ U ν) :
    (ρ.reindexTime e he).measure = ρ.measure.map (e.prodCongr (MeasurableEquiv.refl U)) := rfl

/-- Pulling a conditional law through a measurable time bijection agrees with
the disintegration of the reindexed occupation measure almost everywhere. -/
theorem RelaxedControl.kernel_reindexTime_ae [StandardBorelSpace U] [Nonempty U]
    (e : τ ≃ᵐ σ)
    {ν : ProbabilityMeasure τ} {η : ProbabilityMeasure σ}
    (he : ν.toMeasure.map e = η.toMeasure) (ρ : RelaxedControl τ U ν) :
    (ρ.reindexTime e he).kernel =ᵐ[η.toMeasure] fun s ↦ ρ.kernel (e.symm s) := by
  let κ := ρ.kernel.comap e.symm e.symm.measurable
  change (ρ.reindexTime e he).kernel =ᵐ[η.toMeasure] κ
  apply Kernel.ae_eq_of_compProd_eq
  rw [(ρ.reindexTime e he).disintegrate, reindexTime_measure, ← ρ.disintegrate]
  ext A hA
  rw [Measure.map_apply (e.prodCongr (MeasurableEquiv.refl U)).measurable hA,
    Measure.compProd_apply ((e.prodCongr (MeasurableEquiv.refl U)).measurable hA),
    Measure.compProd_apply hA, ← he, lintegral_map_equiv _ e]
  apply lintegral_congr
  intro t
  change ρ.kernel t (Prod.mk t ⁻¹' ((e.prodCongr (MeasurableEquiv.refl U)) ⁻¹' A)) =
    ρ.kernel (e.symm (e t)) (Prod.mk (e t) ⁻¹' A)
  rw [e.symm_apply_apply]
  rfl

theorem RelaxedControl.reindexTime_symm (e : τ ≃ᵐ σ)
    {ν : ProbabilityMeasure τ} {η : ProbabilityMeasure σ}
    (he : ν.toMeasure.map e = η.toMeasure) (he' : η.toMeasure.map e.symm = ν.toMeasure)
    (ρ : RelaxedControl τ U ν) :
    (ρ.reindexTime e he).reindexTime e.symm he' = ρ := by
  apply Subtype.ext
  apply Subtype.ext
  change ((ρ.reindexTime e he).reindexTime e.symm he').measure = ρ.measure
  rw [reindexTime_measure, reindexTime_measure, Measure.map_map
    (e.symm.prodCongr (MeasurableEquiv.refl U)).measurable
    (e.prodCongr (MeasurableEquiv.refl U)).measurable]
  have hid : (e.symm.prodCongr (MeasurableEquiv.refl U)) ∘
      (e.prodCongr (MeasurableEquiv.refl U)) = id := by
    funext z
    change (e.symm (e z.1), z.2) = z
    rw [e.symm_apply_apply, Prod.eta]
  rw [hid, Measure.map_id]

/-- The inverse rescaling sends the physical time marginal back to unit time. -/
theorem map_horizonProbability_scale_symm (T : ℝ) (hT : 0 < T) :
    (horizonProbability T hT).toMeasure.map (scaleControlTime T hT).symm =
      (horizonProbability 1 zero_lt_one).toMeasure := by
  let e := (scaleControlTime T hT).toMeasurableEquiv
  change (horizonProbability T hT).toMeasure.map e.symm = _
  rw [← map_horizonProbability_scale T hT]
  change ((horizonProbability 1 zero_lt_one).toMeasure.map e).map e.symm = _
  rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]

/-- The bijection of relaxed controls before and after a positive affine time
rescaling. Only the time coordinate of the occupation measure changes. -/
noncomputable def scaleRelaxedControl (T : ℝ) (hT : 0 < T) :
    RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one) ≃
      RelaxedControl (ControlTime T) U (horizonProbability T hT) where
  toFun := RelaxedControl.reindexTime (scaleControlTime T hT).toMeasurableEquiv
    (map_horizonProbability_scale T hT)
  invFun := RelaxedControl.reindexTime (scaleControlTime T hT).toMeasurableEquiv.symm
    (map_horizonProbability_scale_symm T hT)
  left_inv := RelaxedControl.reindexTime_symm _ _ _
  right_inv := RelaxedControl.reindexTime_symm (scaleControlTime T hT).toMeasurableEquiv.symm _ _

/-- Occupation integrals are preserved by the bijection with the integrand
pulled back to unit time. -/
theorem integral_scaleRelaxedControl {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : ℝ) (hT : 0 < T)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one))
    (g : ControlTime T × U → G) :
    (∫ z, g z ∂(scaleRelaxedControl T hT ρ).measure) =
      ∫ z, g (scaleControlTime T hT z.1, z.2) ∂ρ.measure :=
  integral_map_equiv ((scaleControlTime T hT).toMeasurableEquiv.prodCongr
    (MeasurableEquiv.refl U)) g

/-- Subinterval occupation integrals are transported to the matching
subinterval on the normalized horizon. -/
theorem setIntegral_scaleRelaxedControl_Ioc {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : ℝ) (hT : 0 < T)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one))
    (r s : ControlTime 1) (g : ControlTime T × U → G) :
    (∫ z in Ioc (scaleControlTime T hT r) (scaleControlTime T hT s) ×ˢ univ, g z
      ∂(scaleRelaxedControl T hT ρ).measure) =
      ∫ z in Ioc r s ×ˢ univ, g (scaleControlTime T hT z.1, z.2) ∂ρ.measure := by
  let e := (scaleControlTime T hT).toMeasurableEquiv.prodCongr (MeasurableEquiv.refl U)
  let A := Ioc (scaleControlTime T hT r) (scaleControlTime T hT s) ×ˢ (univ : Set U)
  have he : e ⁻¹' A = Ioc r s ×ˢ univ := by
    ext z
    change ((scaleControlTime T hT r < scaleControlTime T hT z.1 ∧
        scaleControlTime T hT z.1 ≤ scaleControlTime T hT s) ∧ z.2 ∈ univ) ↔
      ((r < z.1 ∧ z.1 ≤ s) ∧ z.2 ∈ univ)
    rw [scaleControlTime_lt_iff, scaleControlTime_le_iff]
  have h := setIntegral_map_equiv e g A (μ := ρ.measure)
  rw [he] at h
  exact h

end Controls


section Trajectory

variable {E U : Type*} [NormedAddCommGroup E] [MeasurableSpace U]

/-- Pull a bounded continuous path back to unit time. -/
noncomputable def normalizeControlPath (T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E) :
    ControlTime 1 →ᵇ E :=
  x.compContinuous ⟨scaleControlTime T hT, (scaleControlTime T hT).continuous⟩

@[simp]
theorem normalizeControlPath_apply (T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E)
    (s : ControlTime 1) :
    normalizeControlPath T hT x s = x (scaleControlTime T hT s) := rfl

/-- The change of time variable preserves the physical running cost, including
the duration multiplying the occupation average. -/
theorem integral_runningCost_normalizeControlPath (T : ℝ) (hT : 0 < T)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one))
    (x : ControlTime T →ᵇ E) (L : ControlTime T → E → U → ℝ) :
    T * (∫ z, L z.1 (x z.1) z.2 ∂(scaleRelaxedControl T hT ρ).measure) =
      ∫ z, T * L (scaleControlTime T hT z.1) (normalizeControlPath T hT x z.1) z.2
        ∂ρ.measure := by
  rw [integral_scaleRelaxedControl, integral_const_mul]
  rfl


variable [NormedSpace ℝ E]

/-- The entire relaxed trajectory equation, including every initial-to-time
integral, is equivalent under the affine time rescaling. -/
theorem isRelaxedTrajectory_normalizeControlPath_iff (T : ℝ) (hT : 0 < T)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one))
    (x : ControlTime T →ᵇ E) (x₀ : E) (f : ControlTime T → E → U → E) :
    IsRelaxedTrajectory hT f x₀ x (scaleRelaxedControl T hT ρ) ↔
      IsRelaxedTrajectory zero_lt_one (fun s y u ↦ T • f (scaleControlTime T hT s) y u)
        x₀ (normalizeControlPath T hT x) ρ := by
  have he (s : ControlTime 1) :=
    setIntegral_scaleRelaxedControl_Ioc T hT ρ (timeZero 1 zero_le_one) s
      (fun z ↦ f z.1 (x z.1) z.2)
  simp only [scaleControlTime_zero] at he
  constructor
  · intro h s
    simp only [normalizeControlPath_apply, one_smul, integral_smul]
    rw [← he s]
    exact h (scaleControlTime T hT s)
  · intro h t
    obtain ⟨s, rfl⟩ := (scaleControlTime T hT).surjective t
    rw [he s]
    simpa only [normalizeControlPath_apply, one_smul, integral_smul] using h s

end Trajectory


section Clock

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace U] [MetricSpace U] [BorelSpace U] [CompactSpace U]

/-- Clock time, physical state, and positive reference duration. -/
abbrev ClockState (E : Type*) := (ℝ × E) × ℝ

/-- The clock system in normalized time has equations `t′ = w`, `x′ = wf`,
and `w′ = 0`. Positivity of `w` is part of admissibility. -/
def clockAugmentedDynamics (f : ℝ → E → U → E) (q : ClockState E) (u : U) : ClockState E :=
  ((q.2, q.2 • f q.1.1 q.1.2 u), 0)

/-- Represent a physical path on the unit horizon, including its affine
physical clock and constant duration. -/
noncomputable def clockAugmentPath (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E) :
    ControlTime 1 →ᵇ ClockState E :=
  BoundedContinuousFunction.mkOfCompact ⟨fun s ↦
    ((a + T * s, normalizeControlPath T hT x s), T),
    ((continuous_const.add (continuous_const.mul continuous_subtype_val)).prodMk
      (normalizeControlPath T hT x).continuous).prodMk continuous_const⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
@[simp]
theorem clockAugmentPath_apply (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E)
    (s : ControlTime 1) :
    clockAugmentPath a T hT x s = ((a + T * s, normalizeControlPath T hT x s), T) := rfl

/-- Recover a physical path from the state coordinate of the clock system. -/
noncomputable def clockPhysicalPath (T : ℝ) (hT : 0 < T) (q : ControlTime 1 →ᵇ ClockState E) :
    ControlTime T →ᵇ E :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t ↦ (q ((scaleControlTime T hT).symm t)).1.2,
    (q.continuous.comp (scaleControlTime T hT).symm.continuous).fst.snd⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
@[simp]
theorem normalizeControlPath_clockPhysicalPath (T : ℝ) (hT : 0 < T)
    (q : ControlTime 1 →ᵇ ClockState E) (s : ControlTime 1) :
    normalizeControlPath T hT (clockPhysicalPath T hT q) s = (q s).1.2 := by
  change (q ((scaleControlTime T hT).symm (scaleControlTime T hT s))).1.2 = (q s).1.2
  rw [Homeomorph.symm_apply_apply]

omit [MetricSpace U] [BorelSpace U] [CompactSpace U] in
private theorem relaxedControl_unit_Ioc_real (ρ : RelaxedControl
    (ControlTime 1) U (horizonProbability 1 zero_lt_one)) (s : ControlTime 1) :
    ρ.measure.real (Ioc (timeZero 1 zero_le_one) s ×ˢ univ) = s := by
  rw [measureReal_def, ρ.measure_prod_univ measurableSet_Ioc]
  have h := scale_horizonProbability_real_Ioc 1 zero_lt_one (timeZero 1 zero_le_one) s s.2.1
  simpa only [one_mul, timeZero, sub_zero, measureReal_def] using h

omit [CompleteSpace E] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] in
private theorem continuous_clockAugmentedField {f : ℝ → E → U → E}
    (hf : Continuous (fun z : (ℝ × E) × U ↦ f z.1.1 z.1.2 z.2))
    (q : ControlTime 1 →ᵇ ClockState E) :
    Continuous (fun z : ControlTime 1 × U ↦ clockAugmentedDynamics f (q z.1) z.2) := by
  let hq := q.continuous.comp
    (continuous_fst : Continuous (Prod.fst : ControlTime 1 × U → ControlTime 1))
  exact (hq.snd.prodMk (hq.snd.smul (hf.comp (hq.fst.prodMk continuous_snd)))).prodMk
    continuous_const

private theorem integral_clockAugmentedField {f : ℝ → E → U → E}
    (hf : Continuous (fun z : (ℝ × E) × U ↦ f z.1.1 z.1.2 z.2))
    (q : ControlTime 1 →ᵇ ClockState E) (d : ℝ) (hd : ∀ s, (q s).2 = d)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one))
    (s : ControlTime 1) :
    (∫ z in Ioc (timeZero 1 zero_le_one) s ×ˢ univ, clockAugmentedDynamics f (q z.1) z.2
        ∂ρ.measure) =
      (((s : ℝ) * d, d • ∫ z in Ioc (timeZero 1 zero_le_one) s ×ˢ univ,
        f (q z.1).1.1 (q z.1).1.2 z.2 ∂ρ.measure), 0) := by
  let g : ControlTime 1 × U → E := fun z ↦ f (q z.1).1.1 (q z.1).1.2 z.2
  let A := Ioc (timeZero 1 zero_le_one) s ×ˢ (univ : Set U)
  have hc : Continuous g := hf.comp
    ((q.continuous.comp continuous_fst).fst.prodMk continuous_snd)
  have hg : Integrable g (ρ.measure.restrict A) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  simp only [clockAugmentedDynamics, hd]
  change (∫ z in A, ((d, d • g z), (0 : ℝ)) ∂ρ.measure) = _
  have hgd : Integrable (fun z ↦ d • g z) (ρ.measure.restrict A) := hg.smul d
  rw [integral_pair ((integrable_const d).prodMk hgd)
      (integrable_const (0 : ℝ)), integral_pair (integrable_const d) hgd]
  simp only [integral_smul, integral_zero]
  rw [setIntegral_const, relaxedControl_unit_Ioc_real, smul_eq_mul]

/-- The physical dynamics and the clock-augmented dynamics are equivalent for
the corresponding paths and occupation measures, as in BM (7.11.1)–(7.11.4). -/
theorem isRelaxedTrajectory_clockAugmentPath_iff (a T : ℝ) (hT : 0 < T)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one))
    (x : ControlTime T →ᵇ E) (x₀ : E) (f : ℝ → E → U → E)
    (hf : Continuous (fun z : (ℝ × E) × U ↦ f z.1.1 z.1.2 z.2)) :
    IsRelaxedTrajectory zero_lt_one (fun _ ↦ clockAugmentedDynamics f)
        ((a, x₀), T) (clockAugmentPath a T hT x) ρ ↔
      IsRelaxedTrajectory hT (fun τ ↦ f (a + τ)) x₀ x (scaleRelaxedControl T hT ρ) := by
  rw [isRelaxedTrajectory_normalizeControlPath_iff]
  have hd (s : ControlTime 1) : (clockAugmentPath a T hT x s).2 = T := rfl
  constructor
  · intro h s
    have hs := congrArg (fun z : ClockState E ↦ z.1.2) (h s)
    rw [one_smul, integral_clockAugmentedField hf _ _ hd] at hs
    simpa only [clockAugmentPath_apply, Prod.snd_add, Prod.fst_add, coe_scaleControlTime,
      integral_smul, one_smul] using hs
  · intro h s
    specialize h s
    rw [one_smul, integral_smul] at h
    rw [one_smul, integral_clockAugmentedField hf _ _ hd]
    simp only [clockAugmentPath_apply, Prod.mk_add_mk, add_zero]
    rw [mul_comm (s : ℝ) T]
    exact congrArg (fun y ↦ ((a + T * s, y), T)) h

/-- Every solution of the clock system has constant duration and the
corresponding affine clock. This is derived from the augmented dynamics. -/
theorem clockAugmentedTrajectory_clock_eq (a d : ℝ) (x₀ : E)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one))
    (q : ControlTime 1 →ᵇ ClockState E) (f : ℝ → E → U → E)
    (hf : Continuous (fun z : (ℝ × E) × U ↦ f z.1.1 z.1.2 z.2))
    (hq : IsRelaxedTrajectory zero_lt_one (fun _ ↦ clockAugmentedDynamics f) ((a, x₀), d) q ρ) :
    ∀ s, (q s).2 = d ∧ (q s).1.1 = a + d * s := by
  have hd (s : ControlTime 1) : (q s).2 = d := by
    let π := ContinuousLinearMap.snd ℝ (ℝ × E) ℝ
    let A := Ioc (timeZero 1 zero_le_one) s ×ˢ (univ : Set U)
    let g : ControlTime 1 × U → ClockState E := fun z ↦ clockAugmentedDynamics f (q z.1) z.2
    have hg : Integrable g (ρ.measure.restrict A) :=
      (continuous_clockAugmentedField hf q).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace g)
    have h := hq s
    rw [one_smul] at h
    have he := congrArg π h
    rw [map_add, ← π.integral_comp_comm hg] at he
    change (q s).2 = d + ∫ _ in A, (0 : ℝ) ∂ρ.measure at he
    simpa only [integral_zero, add_zero] using he
  intro s
  refine ⟨hd s, ?_⟩
  have h := hq s
  rw [one_smul, integral_clockAugmentedField hf q d hd] at h
  have hs := congrArg (fun z : ClockState E ↦ z.1.1) h
  simpa only [Prod.mk_add_mk, mul_comm (s : ℝ) d] using hs

/-- An augmented trajectory of positive duration is exactly the augmentation of
its recovered physical path. -/
theorem eq_clockAugmentPath_of_relaxedTrajectory (a d : ℝ) (hd : 0 < d) (x₀ : E)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one))
    (q : ControlTime 1 →ᵇ ClockState E) (f : ℝ → E → U → E)
    (hf : Continuous (fun z : (ℝ × E) × U ↦ f z.1.1 z.1.2 z.2))
    (hq : IsRelaxedTrajectory zero_lt_one (fun _ ↦ clockAugmentedDynamics f) ((a, x₀), d) q ρ) :
    q = clockAugmentPath a d hd (clockPhysicalPath d hd q) := by
  apply BoundedContinuousFunction.ext
  intro s
  obtain ⟨hw, ht⟩ := clockAugmentedTrajectory_clock_eq a d x₀ ρ q f hf hq s
  rw [clockAugmentPath_apply, normalizeControlPath_clockPhysicalPath, ← ht, ← hw]


/-- The physical variable-endpoint problem compares paths at any positive
duration and imposes the endpoint set on physical time and state. -/
def IsVariableTimeRelaxedAdmissible (f : ℝ → E → U → E) (B : Set ((ℝ × E) × (ℝ × E)))
    (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E)
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) : Prop :=
  IsRelaxedTrajectory hT (fun τ ↦ f (a + τ)) (x (timeZero T hT.le)) x ρ ∧
    ((a, x (timeZero T hT.le)), (a + T, x (timeEnd T hT.le))) ∈ B

/-- Admissibility for the fixed-unit-horizon clock system. The endpoint set
constrains the physical clock and state. The duration coordinates are free in
the endpoint set, since their equality to elapsed time follows from dynamics. -/
def IsClockAugmentedRelaxedAdmissible (f : ℝ → E → U → E) (B : Set ((ℝ × E) × (ℝ × E)))
    (q : ControlTime 1 →ᵇ ClockState E)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one)) : Prop :=
  0 < (q (timeZero 1 zero_le_one)).2 ∧
    IsRelaxedTrajectory zero_lt_one (fun _ ↦ clockAugmentedDynamics f)
      (q (timeZero 1 zero_le_one)) q ρ ∧
    ((q (timeZero 1 zero_le_one)).1, (q (timeEnd 1 zero_le_one)).1) ∈ B

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem clockAugmentPath_left (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E) :
    clockAugmentPath a T hT x (timeZero 1 zero_le_one) = ((a, x (timeZero T hT.le)), T) := by
  rw [clockAugmentPath_apply, normalizeControlPath_apply, scaleControlTime_zero]
  change ((a + T * 0, x (timeZero T hT.le)), T) = _
  simp

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem clockAugmentPath_right (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E) :
    clockAugmentPath a T hT x (timeEnd 1 zero_le_one) = ((a + T, x (timeEnd T hT.le)), T) := by
  rw [clockAugmentPath_apply, normalizeControlPath_apply, scaleControlTime_end]
  change ((a + T * 1, x (timeEnd T hT.le)), T) = _
  simp

/-- Endpoints and relaxed admissibility agree under the clock augmentation. -/
theorem isClockAugmentedRelaxedAdmissible_iff (f : ℝ → E → U → E)
    (B : Set ((ℝ × E) × (ℝ × E)))
    (hf : Continuous (fun z : (ℝ × E) × U ↦ f z.1.1 z.1.2 z.2))
    (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one)) :
    IsClockAugmentedRelaxedAdmissible f B (clockAugmentPath a T hT x) ρ ↔
      IsVariableTimeRelaxedAdmissible f B a T hT x (scaleRelaxedControl T hT ρ) := by
  simp only [IsClockAugmentedRelaxedAdmissible, IsVariableTimeRelaxedAdmissible,
    clockAugmentPath_left, clockAugmentPath_right, hT, true_and,
    isRelaxedTrajectory_clockAugmentPath_iff a T hT ρ x _ f hf]

/-- Physical Bolza cost, with elapsed time restoring the occupation integral
to a Lebesgue integral in physical time. -/
noncomputable def variableTimeCost (L : ℝ → E → U → ℝ) (g : (ℝ × E) → (ℝ × E) → ℝ)
    (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E)
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) : ℝ :=
  g (a, x (timeZero T hT.le)) (a + T, x (timeEnd T hT.le)) +
    T * ∫ z, L (a + z.1) (x z.1) z.2 ∂ρ.measure

/-- Bolza cost for the augmented path. The factor `w` in the running cost
accounts for change of time variable. -/
noncomputable def clockAugmentedCost (L : ℝ → E → U → ℝ) (g : (ℝ × E) → (ℝ × E) → ℝ)
    (q : ControlTime 1 →ᵇ ClockState E)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one)) : ℝ :=
  g (q (timeZero 1 zero_le_one)).1 (q (timeEnd 1 zero_le_one)).1 +
    ∫ z, (q z.1).2 * L (q z.1).1.1 (q z.1).1.2 z.2 ∂ρ.measure

omit [NormedSpace ℝ E] [CompleteSpace E] [MetricSpace U] [BorelSpace U] [CompactSpace U] in
/-- The actual Bolza costs coincide under time augmentation, as in BM (7.11.5). -/
theorem clockAugmentedCost_eq_variableTimeCost (L : ℝ → E → U → ℝ)
    (g : (ℝ × E) → (ℝ × E) → ℝ)
    (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one)) :
    clockAugmentedCost L g (clockAugmentPath a T hT x) ρ =
      variableTimeCost L g a T hT x (scaleRelaxedControl T hT ρ) := by
  unfold clockAugmentedCost variableTimeCost
  rw [clockAugmentPath_left, clockAugmentPath_right]
  simp_rw [clockAugmentPath_apply]
  rw [integral_runningCost_normalizeControlPath T hT ρ x (fun τ ↦ L (a + τ))]
  simp only [coe_scaleControlTime]

/-- A physical comparator over variable initial and terminal times is
equivalent to a comparator over all positive-duration clock trajectories on
the fixed unit horizon. The clock formulation leaves the initial clock and
duration free to vary between competitors. -/
theorem variableTimeBolza_optimality_iff_clockAugmented
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (g : (ℝ × E) → (ℝ × E) → ℝ)
    (B : Set ((ℝ × E) × (ℝ × E)))
    (hf : Continuous (fun z : (ℝ × E) × U ↦ f z.1.1 z.1.2 z.2))
    (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one)) :
    (∀ a' T' (hT' : 0 < T') (y : ControlTime T' →ᵇ E)
      (σ : RelaxedControl (ControlTime T') U (horizonProbability T' hT')),
      IsVariableTimeRelaxedAdmissible f B a' T' hT' y σ →
        variableTimeCost L g a T hT x (scaleRelaxedControl T hT ρ) ≤
          variableTimeCost L g a' T' hT' y σ) ↔
    (∀ q (σ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one)),
      IsClockAugmentedRelaxedAdmissible f B q σ →
        clockAugmentedCost L g (clockAugmentPath a T hT x) ρ ≤ clockAugmentedCost L g q σ) := by
  constructor
  · intro h q σ hq
    let a' := (q (timeZero 1 zero_le_one)).1.1
    let T' := (q (timeZero 1 zero_le_one)).2
    have hT' : 0 < T' := hq.1
    let y := clockPhysicalPath T' hT' q
    have he : q = clockAugmentPath a' T' hT' y :=
      eq_clockAugmentPath_of_relaxedTrajectory a' T' hT'
        (q (timeZero 1 zero_le_one)).1.2 σ q f hf hq.2.1
    have haug : IsClockAugmentedRelaxedAdmissible f B (clockAugmentPath a' T' hT' y) σ :=
      he ▸ hq
    have hphys := (isClockAugmentedRelaxedAdmissible_iff f B hf a' T' hT' y σ).mp haug
    rw [he, clockAugmentedCost_eq_variableTimeCost, clockAugmentedCost_eq_variableTimeCost]
    exact h a' T' hT' y _ hphys
  · intro h a' T' hT' y σ hσ
    let σ' := (scaleRelaxedControl T' hT').symm σ
    have he : scaleRelaxedControl T' hT' σ' = σ := Equiv.apply_symm_apply _ _
    have hphys : IsVariableTimeRelaxedAdmissible f B a' T' hT' y
        (scaleRelaxedControl T' hT' σ') := he.symm ▸ hσ
    have haug := (isClockAugmentedRelaxedAdmissible_iff f B hf a' T' hT' y σ').mpr hphys
    have hc := h (clockAugmentPath a' T' hT' y) σ' haug
    rwa [clockAugmentedCost_eq_variableTimeCost, clockAugmentedCost_eq_variableTimeCost, he] at hc

end Clock

end OptimalControl

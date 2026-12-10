/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.NonconvexPathConstraintPMP

open Set Filter MeasureTheory OptimalControl ContinuousLinearMap
open scoped Topology Interval

namespace NonconvexPathConstraintRegression

noncomputable section

private abbrev Time := Icc (0 : ℝ) 1
private abbrev W := Bool → ℝ
private abbrev U := MeasurableControl 1 W
private theorem hT : (0 : ℝ) ≤ 1 := zero_le_one
private def mid : Time := ⟨1 / 2, by norm_num, by norm_num⟩
private def finish : Time := ⟨1, zero_le_one, le_rfl⟩
private def κ : C(Unit, Time) := ContinuousMap.const _ mid

private def action (i : Bool) (_ : Time × ℝ) := if i then (1 : ℝ) else -1
private def plant : SmoothControlDynamics 1 ℝ W :=
  finiteActionDynamics action (fun _ _ ↦ 0) (fun _ ↦ continuous_const)
    (fun _ ↦ continuous_const) (fun i t x ↦ hasFDerivAt_const (action i (t, x)) x)

private theorem plant_field (s : Time) (w : W) (x : ℝ) :
    plant.field (s, w, x) = w true - w false := by
  simp [plant, finiteActionDynamics, action, sub_eq_add_neg, add_comm]

private def step (t : ℝ) : ℝ := (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ 1) t
private theorem step_nonneg (t : ℝ) : 0 ≤ step t :=
  indicator_nonneg (fun _ _ ↦ zero_le_one) t
private theorem step_le_one (t : ℝ) : step t ≤ 1 := by
  unfold step
  by_cases ht : t ∈ Ioc (1 / 2 : ℝ) 1
  · rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht]; exact zero_le_one

private def weights (t : Time) (i : Bool) : ℝ :=
  if i then (1 + step t) / 2 else (1 - step t) / 2
private theorem weights_mem (t : Time) : weights t ∈ finiteActionSimplex Bool := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · cases i <;> simp only [weights, Bool.false_eq_true, ite_false, ite_true] <;>
      linarith [step_nonneg t, step_le_one t]
  · simp [weights]
    ring

private def law : U :=
  MeasurableControl.ofFunction weights
    (by
      have hs : StronglyMeasurable (fun t : Time ↦ step t) :=
        ((stronglyMeasurable_const (b := (1 : ℝ))).indicator measurableSet_Ioc).comp_measurable
          continuous_subtype_val.measurable
      have hc : Continuous (fun x : ℝ ↦ fun i : Bool ↦
          if i then (1 + x) / 2 else (1 - x) / 2) := by
        apply continuous_pi
        intro i
        cases i <;> simp <;> fun_prop
      exact hc.comp_stronglyMeasurable hs)
    ⟨1, fun t ↦ by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
      have hn := (weights_mem t).1 i
      have hh := Finset.single_le_sum (f := weights t) (fun j _ ↦ (weights_mem t).1 j)
        (Finset.mem_univ i)
      rwa [Real.norm_of_nonneg hn, ← (weights_mem t).2]⟩

private def path : C(Time, ℝ) :=
  ⟨fun t ↦ max ((t : ℝ) - 1 / 2) 0,
    (continuous_subtype_val.sub continuous_const).max continuous_const⟩

private theorem integral_step (t : Time) :
    (∫ s in 0..(t : ℝ), step s) = path t := by
  rw [intervalIntegral.integral_of_le t.property.1]
  unfold step
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have he : Ioc (1 / 2 : ℝ) 1 ∩ Ioc 0 t = Ioc (1 / 2 : ℝ) t := by
    ext s
    exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans t.property.2⟩,
      (by norm_num : (0 : ℝ) ≤ 1 / 2).trans_lt h.1, h.2⟩⟩
  rw [he, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Ioc]
  exact ENNReal.toReal_ofReal'

private theorem actual : plant.IsMeasurableTrajectory hT 0 law path := by
  intro t ht
  change path (projIcc 0 1 hT t) = 0 + ∫ s in 0..t, plant.field
    (projIcc 0 1 hT s, law (projIcc 0 1 hT s), path (projIcc 0 1 hT s))
  rw [show projIcc 0 1 hT t = (⟨t, ht⟩ : Time) from projIcc_of_mem hT ht]
  rw [← integral_step ⟨t, ht⟩, zero_add]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  change step s = plant.field
    (projIcc 0 1 hT s, law (projIcc 0 1 hT s), path (projIcc 0 1 hT s))
  rw [plant_field]
  change step s = weights (projIcc 0 1 hT s) true - weights (projIcc 0 1 hT s) false
  rw [projIcc_of_mem hT ⟨hs.1, hs.2.trans ht.2⟩]
  simp [weights]
  ring

private theorem path_mid : path mid = 0 := by
  norm_num [path, mid]
private theorem path_finish : path finish = 1 / 2 := by
  norm_num [path, finish]

private theorem law_bound (v : U) (hv : ∀ t, v t ∈ finiteActionSimplex Bool)
    (γ : C(Time, ℝ)) {r s : ℝ} (hrs : r ≤ s) :
    IntervalIntegrable (fun t ↦ plant.field
      (projIcc 0 1 hT t, v (projIcc 0 1 hT t), γ (projIcc 0 1 hT t))) volume r s := by
  let w (t : ℝ) := v (projIcc 0 1 hT t)
  have hm : StronglyMeasurable w := v.stronglyMeasurable.comp_measurable
    continuous_projIcc.measurable
  have hmf : StronglyMeasurable (fun t ↦ w t true - w t false) :=
    ((continuous_apply true).comp_stronglyMeasurable hm).sub
      ((continuous_apply false).comp_stronglyMeasurable hm)
  simp_rw [plant_field]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
  apply (integrable_const (1 : ℝ)).mono' hmf.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  change ‖w t true - w t false‖ ≤ 1
  have hs := (hv (projIcc 0 1 hT t)).2
  rw [Fintype.sum_bool] at hs
  rw [Real.norm_eq_abs, abs_le]
  have h₀ := (hv (projIcc 0 1 hT t)).1 false
  have h₁ := (hv (projIcc 0 1 hT t)).1 true
  exact ⟨by linarith, by linarith⟩

private theorem optimal (v : U) (hv : ∀ t, v t ∈ finiteActionSimplex Bool)
    (γ : C(Time, ℝ)) (hγ : plant.IsMeasurableTrajectory hT 0 v γ) (hm : γ mid ≤ 0) :
    γ finish ≤ path finish := by
  let F' (t : ℝ) := plant.field
    (projIcc 0 1 hT t, v (projIcc 0 1 hT t), γ (projIcc 0 1 hT t))
  have h₁ := hγ (1 / 2) mid.property
  have h₂ := hγ 1 finish.property
  change γ (projIcc 0 1 hT (1 / 2)) = 0 + ∫ s in 0..(1 / 2 : ℝ), F' s at h₁
  change γ (projIcc 0 1 hT 1) = 0 + ∫ s in 0..(1 : ℝ), F' s at h₂
  rw [show projIcc 0 1 hT (1 / 2) = mid from projIcc_of_mem hT mid.property, zero_add] at h₁
  rw [show projIcc 0 1 hT 1 = finish from projIcc_of_mem hT finish.property, zero_add] at h₂
  change γ mid = ∫ s in 0..(1 / 2 : ℝ), F' s at h₁
  change γ finish = ∫ s in 0..(1 : ℝ), F' s at h₂
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (law_bound v hv γ mid.property.1) (law_bound v hv γ mid.property.2)
  change (∫ s in 0..(1 / 2 : ℝ), F' s) + (∫ s in (1 / 2 : ℝ)..1, F' s) = _ at hsplit
  rw [← hsplit, ← h₁] at h₂
  rw [path_finish, h₂]
  have hle : (∫ s in (1 / 2 : ℝ)..1, F' s) ≤ ∫ _s in (1 / 2 : ℝ)..1, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on mid.property.2 (law_bound v hv γ mid.property.2)
      intervalIntegrable_const
    intro s _
    let t := projIcc 0 1 hT s
    change plant.field (t, v t, γ t) ≤ 1
    rw [plant_field]
    have hs := (hv t).2
    rw [Fintype.sum_bool] at hs
    linarith [(hv t).1 false]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
  linarith

private theorem A_zero : plant.measurableStateCoefficient hT law path = 0 := by
  funext t
  ext
  simp [plant, finiteActionDynamics, SmoothControlDynamics.measurableStateCoefficient]

private theorem B_formula (t : ℝ) (v : W) :
    plant.measurableControlCoefficient hT law path t v = v true - v false := by
  simp [plant, finiteActionDynamics, action, SmoothControlDynamics.measurableControlCoefficient,
    sub_eq_add_neg, add_comm]

private def inwardControl : U :=
  MeasurableControl.ofFunction (fun _ ↦ Pi.single false (1 : ℝ)) stronglyMeasurable_const
    ⟨1, fun _ ↦ by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
      cases i <;> simp⟩

private def inwardResponse : C(Time, ℝ) :=
  ⟨fun t ↦ -(t : ℝ) - path t, continuous_subtype_val.neg.sub path.continuous⟩

private theorem inward : plant.IsMeasurableVariation hT law path
    (inwardControl - law) inwardResponse := by
  intro t
  have he (s : ℝ) :
      plant.measurableControlCoefficient hT law path s
        ((inwardControl - law) (projIcc 0 1 hT s)) = -1 - step (projIcc 0 1 hT s) := by
    rw [B_formula]
    change ((Pi.single (M := fun _ ↦ ℝ) false 1) true - weights (projIcc 0 1 hT s) true) -
      ((Pi.single (M := fun _ ↦ ℝ) false 1) false - weights (projIcc 0 1 hT s) false) = _
    simp [weights]
    ring
  simp only [A_zero, Pi.zero_apply, zero_apply, zero_add, he]
  have hstep : IntervalIntegrable step volume 0 (t : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1]
    apply (integrable_const (1 : ℝ)).mono'
    · exact (stronglyMeasurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
    · exact Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (step_nonneg s)]
        exact step_le_one s
  trans ∫ s in 0..(t : ℝ), (-1 : ℝ) - step s
  · rw [intervalIntegral.integral_sub intervalIntegrable_const hstep, integral_step t,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_neg_one]
    rfl
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    change -1 - step s = -1 - step (projIcc 0 1 hT s)
    rw [projIcc_of_mem hT ⟨hs.1, hs.2.trans t.property.2⟩]

/-- The state-constrained minimum among mixtures of the actions −1 and 1
approaches the active midpoint bound and uses action 1 afterward. The
normal maximum principle compares the weighted Hamiltonian to both actions. -/
theorem optimum_has_normal_actionPMP :
    ∃ (α : ℝ) (μ : Measure Unit) (p : ℝ → ℝ →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧
      IsPathMeasureAdjoint Unit 1 hT κ (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) μ
        (fun _ ↦ 0) (α • (-ContinuousLinearMap.id ℝ ℝ)) p ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 1), ∀ j : Bool,
        (∑ i, weights (projIcc 0 1 hT t) i * p t (action i (projIcc 0 1 hT t,
          path (projIcc 0 1 hT t)))) ≤
        p t (action j (projIcc 0 1 hT t, path (projIcc 0 1 hT t))) := by
  let H : ℝ → PUnit.{1} := fun _ ↦ 0
  let R : PUnit.{1} →L[ℝ] U := 0
  have hRmem : ∀ᶠ y in 𝓝 (0 : PUnit.{1}), ∀ t, (law + R y) t ∈ finiteActionSimplex Bool :=
    Eventually.of_forall fun y t ↦ by
      have he : law + R y = law := by simp [R]
      rw [he]
      change weights t ∈ finiteActionSimplex Bool
      exact weights_mem t
  have hR (y : PUnit.{1}) : ∃ v, plant.IsMeasurableVariation hT law path (R y) v ∧ (0 : ℝ →L[ℝ] PUnit.{1})
      (v finish) = y := by
    refine ⟨0, ?_, Subsingleton.elim _ _⟩
    intro t
    simp [R]
  have hin : ∃ w v, (∀ t, w t ∈ finiteActionSimplex Bool) ∧
      plant.IsMeasurableVariation hT law path (w - law) v ∧ (0 : ℝ →L[ℝ] PUnit.{1}) (v finish) = 0 ∧
      ∀ q : Unit, path (κ q) = 0 → v (κ q) < 0 := by
    refine ⟨inwardControl, inwardResponse, fun _ ↦ finiteActionSimplex_single false,
      inward, by simp, fun q _ ↦ ?_⟩
    change -(mid : ℝ) - path mid < 0
    rw [path_mid]
    norm_num [mid]
  obtain ⟨α, _, μ, p, hα, hμ, _, _, hp, hmin⟩ :=
    exists_normal_finiteActionPathConstraintPMP action (fun _ _ ↦ 0) (fun _ ↦ continuous_const)
      (fun _ ↦ continuous_const) (fun i t x ↦ hasFDerivAt_const (action i (t, x)) x)
      hT 0 law path weights_mem actual κ Prod.snd continuous_snd
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) continuous_const
      (fun _ _ ↦ hasFDerivAt_id _) (fun x ↦ -x) H (-ContinuousLinearMap.id ℝ ℝ) 0
      ((hasFDerivAt_id _).neg) (hasStrictFDerivAt_const 0 _) (fun _ ↦ path_mid.le)
      (Eventually.of_forall fun z hu htr _ hg ↦ neg_le_neg (optimal z.1 hu z.2 htr (hg ())))
      R hRmem hR hin
  exact ⟨α, μ, p, hα, hμ, by simpa using hp, hmin⟩

#print axioms optimum_has_normal_actionPMP
#print axioms OptimalControl.exists_normal_finiteActionPathConstraintPMP

end
end NonconvexPathConstraintRegression

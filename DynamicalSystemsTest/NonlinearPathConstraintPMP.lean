/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.NonlinearPathConstraintPMP
import Mathlib.Analysis.Calculus.FDeriv.Pow

open MeasureTheory Set Filter OptimalControl
open scoped Topology Interval

noncomputable section

private abbrev E := ℝ × ℝ
private abbrev Time := Icc (0 : ℝ) 1
private theorem hT : (0 : ℝ) ≤ 1 := zero_le_one
private def finish : Time := ⟨1, hT, le_rfl⟩
private def fst : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
private def snd : E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
private def dx : ℝ × E →L[ℝ] ℝ := fst.comp (ContinuousLinearMap.snd ℝ ℝ E)
private def du : ℝ × E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E

private def plant : SmoothControlDynamics 1 E ℝ where
  field z := (z.2.2.1 ^ 2 + z.2.1, z.2.2.1 ^ 2)
  field_continuous := by fun_prop
  derivative z := (((2 * z.2.2.1) • dx) + du).prod ((2 * z.2.2.1) • dx)
  derivative_continuous := by
    change Continuous (fun z : Time × (ℝ × E) ↦
      (((2 * z.2.2.1) • dx) + du).prod ((2 * z.2.2.1) • dx))
    have hd : Continuous (fun z : Time × (ℝ × E) ↦ (2 * z.2.2.1) • dx) := by fun_prop
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((hd.add continuous_const).prodMk hd)
  hasFDerivAt_field := by
    intro t q
    have hx : HasFDerivAt (fun z : ℝ × E ↦ z.2.1 ^ 2) ((2 * q.2.1) • dx) q := by
      have h := (dx.hasFDerivAt (x := q)).pow 2
      change HasFDerivAt (fun z : ℝ × E ↦ z.2.1 ^ 2) _ q at h
      simpa [dx, fst, nsmul_eq_mul] using h
    exact (hx.add du.hasFDerivAt).prodMk hx

private def κ : C(Unit, Time) := ContinuousMap.const _ ⟨1 / 2, by norm_num, by norm_num⟩

private theorem reference_isTrajectory : plant.IsTrajectory hT 0 0 0 := by
  intro t ht
  change (0 : C(Time, E)) (projIcc 0 1 hT t) = 0 + ∫ s in 0..t,
    plant.field (projIcc 0 1 hT s, (0 : C(Time, ℝ)) (projIcc 0 1 hT s),
      (0 : C(Time, E)) (projIcc 0 1 hT s))
  simp [plant, ContinuousMap.zero_apply]
  rfl

private theorem cost_nonnegative {u : C(Time, ℝ)} {γ : C(Time, E)}
    (hγ : plant.IsTrajectory hT 0 u γ) : 0 ≤ snd (γ finish) := by
  have he := hγ 1 finish.property
  change γ (projIcc 0 1 hT 1) = (0 : E) + ∫ t in (0 : ℝ)..1,
    plant.field (projIcc 0 1 hT t, u (projIcc 0 1 hT t), γ (projIcc 0 1 hT t)) at he
  rw [projIcc_of_mem hT (show (1 : ℝ) ∈ Icc 0 1 from finish.property), zero_add] at he
  have hint : IntervalIntegrable (fun t ↦ plant.field (projIcc 0 1 hT t,
      u (projIcc 0 1 hT t), γ (projIcc 0 1 hT t))) volume 0 1 :=
    (plant.field_continuous.comp (continuous_projIcc.prodMk
      ((u.continuous.comp continuous_projIcc).prodMk
        (γ.continuous.comp continuous_projIcc)))).intervalIntegrable _ _
  rw [show γ finish = _ from he, ← snd.intervalIntegral_comp_comm hint]
  exact intervalIntegral.integral_nonneg_of_forall hT fun _ ↦ sq_nonneg _

private def response (d : C(Time, ℝ)) : C(Time, E) :=
  ⟨fun t ↦ (∫ s in 0..(t : ℝ), d (projIcc 0 1 hT s), 0),
    ((intervalIntegral.differentiable_integral_of_continuous
      (a := 0) (d.continuous.comp continuous_projIcc)).continuous.comp
        continuous_subtype_val).prodMk continuous_const⟩

private theorem response_isVariation (d : C(Time, ℝ)) :
    plant.IsVariation hT 0 0 d (response d) := by
  intro t
  let f (s : ℝ) : E := (d (projIcc 0 1 hT s), 0)
  have hi : IntervalIntegrable f volume 0 t :=
    ((d.continuous.comp continuous_projIcc).prodMk continuous_const).intervalIntegrable _ _
  have he : (∫ s in 0..(t : ℝ), f s) = (∫ s in 0..(t : ℝ), d (projIcc 0 1 hT s), 0) := by
    apply Prod.ext
    · change fst (∫ s in 0..(t : ℝ), f s) = _
      rw [← fst.intervalIntegral_comp_comm hi]
      rfl
    · change snd (∫ s in 0..(t : ℝ), f s) = _
      rw [← snd.intervalIntegral_comp_comm hi]
      simp [f, snd]
  change response d t = _
  rw [show response d t = _ from he.symm]
  apply intervalIntegral.integral_congr
  intro s _
  change f s = (plant.stateCoefficient 0 0 (projIcc 0 1 hT s))
    (response d (projIcc 0 1 hT s)) + (plant.controlCoefficient 0 0 (projIcc 0 1 hT s))
      (d (projIcc 0 1 hT s))
  simp [f, plant, SmoothControlDynamics.stateCoefficient, SmoothControlDynamics.controlCoefficient,
    ContinuousMap.zero_apply, dx, du, fst]

private theorem tangent_endpoint_surjective (a : ℝ) :
    ∃ d v, plant.IsVariation hT 0 0 d v ∧ fst (v finish) = a := by
  let d : C(Time, ℝ) := ContinuousMap.const _ a
  refine ⟨d, response d, response_isVariation d, ?_⟩
  simp [response, d, fst, finish, intervalIntegral.integral_const]

private theorem inward_at_midpoint :
    ∃ d v, plant.IsVariation hT 0 0 d v ∧ fst (v finish) = 0 ∧ fst (v (κ ())) < 0 := by
  let d : C(Time, ℝ) := ⟨fun t ↦ 2 * (t : ℝ) - 1, by fun_prop⟩
  have hd (t : Time) : fst (response d t) = (t : ℝ) ^ 2 - t := by
    change (∫ s in 0..(t : ℝ), d (projIcc 0 1 hT s)) = _
    have he : (∫ s in 0..(t : ℝ), d (projIcc 0 1 hT s)) = ∫ s in 0..(t : ℝ), 2 * s - 1 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      change d (projIcc 0 1 hT s) = 2 * s - 1
      rw [projIcc_of_mem hT ⟨hs.1, hs.2.trans t.property.2⟩]
      rfl
    rw [he]
    have hp (s : ℝ) : HasDerivAt (fun r : ℝ ↦ r ^ 2 - r) (2 * s - 1) s := by
      have he := (hasDerivAt_pow (x := s) 2).sub (hasDerivAt_id s)
      change HasDerivAt (fun r : ℝ ↦ r ^ 2 - r) _ s at he
      simpa using he
    have hc : Continuous (fun r : ℝ ↦ 2 * r - 1) := by fun_prop
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hp s)
      (hc.intervalIntegrable (0 : ℝ) (t : ℝ))
  refine ⟨d, response d, response_isVariation d, ?_, ?_⟩
  · rw [hd]; norm_num [finish]
  · rw [hd]; norm_num [κ]

/-- The state equation `x' = x² + u` has the active midpoint constraint `x(1/2) ≤ 0`,
fixed endpoint `x(1)=0`, and actual nonnegative Mayer cost `r(1)=∫x²`.
The zero solution admits a normal BV adjoint and the Hamiltonian minimum. -/
theorem nonlinear_plant_midpoint_constraint_has_normal_pmp :
    ∃ (α : ℝ) (l : ℝ →L[ℝ] ℝ) (μ : Measure Unit) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧
      IsNonlinearPathAdjoint Unit 1 hT κ (fun _ ↦ fst) μ (plant.stateCoefficient 0 0)
        (plant.controlCoefficient 0 0) (α • snd + l.comp fst) p ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ w : ℝ, p t (0, 0) ≤ p t (w, 0) := by
  obtain ⟨α, l, μ, p, hα, hμ, _, _, hadj, hmin⟩ := plant.exists_normal_pathConstraintPMP
    hT 0 0 0 reference_isTrajectory κ (fun q : Unit × E ↦ fst q.2)
    (fst.continuous.comp continuous_snd) (fun _ ↦ fst) continuous_const
    (fun _ _ ↦ fst.hasFDerivAt) snd fst snd fst snd.hasFDerivAt fst.hasStrictFDerivAt
    (fun _ ↦ by simp [fst, ContinuousMap.zero_apply])
    (Eventually.of_forall fun z htraj _ _ ↦ by
      simpa [finish, snd, ContinuousMap.zero_apply] using cost_nonnegative htraj)
    tangent_endpoint_surjective (by
      obtain ⟨d, v, hv, he, hi⟩ := inward_at_midpoint
      exact ⟨d, v, hv, he, fun q _ ↦ by cases q; exact hi⟩)
  refine ⟨α, l, μ, p, hα, hμ, hadj, ?_⟩
  filter_upwards [hmin] with t ht
  have he (w : ℝ) : p t (w, 0) = w * p t (1, 0) := by
    rw [show (w, 0) = w • ((1, 0) : E) by simp, map_smul, smul_eq_mul]
  have hconv : ConvexOn ℝ univ (fun w : ℝ ↦ p t (w, 0)) := by
    rw [show (fun w : ℝ ↦ p t (w, 0)) = (fun w ↦ w * p t (1, 0)) from funext he]
    refine ⟨convex_univ, ?_⟩
    intro a ha b hb r s hr hs hrs
    dsimp only
    simp only [smul_eq_mul]
    apply le_of_eq
    ring
  have hfield (s : Time) (w : ℝ) : plant.field (s, w, (0 : C(Time, E)) s) = (w, 0) := by
    simp [plant, ContinuousMap.zero_apply]
  dsimp only at ht
  rw [show (fun w : ℝ ↦ p t (plant.field (projIcc 0 1 hT t, w, (0 : C(Time, E)) _))) =
    (fun w ↦ p t (w, 0)) from funext fun w ↦ congrArg (p t) (hfield _ w)] at ht
  intro w
  simpa [plant, ContinuousMap.zero_apply] using ht hconv w

#print axioms OptimalControl.SmoothControlDynamics.exists_normal_pathConstraintPMP
#print axioms nonlinear_plant_midpoint_constraint_has_normal_pmp

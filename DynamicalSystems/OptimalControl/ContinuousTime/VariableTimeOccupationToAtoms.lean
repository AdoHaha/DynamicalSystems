/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedAdmissible
public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedTimeRescaling
import DynamicalSystems.OptimalControl.ContinuousTime.AffineControlPath
import DynamicalSystems.OptimalControl.ContinuousTime.NonconvexControlExistence
import DynamicalSystems.OptimalControl.ContinuousTime.OccupationFiniteAtoms
import DynamicalSystems.OptimalControl.ContinuousTime.OccupationHamiltonianMinimum
import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedTrajectoryIntegral

/-!
# Finite-atomic realization of variable-time occupation controls

For continuous fields on a fixed compact control space, the measurable
finite-atomic representation preserves the physical trajectory, its time
interval and its Bolza objective.
-/

public section

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction Interval

namespace OptimalControl

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

private theorem integrableOn_shift_horizon {V : Type*} [NormedAddCommGroup V]
    {a d : ℝ} (hd : 0 ≤ d) {v : ℝ → V} (hv : IntervalIntegrable v volume 0 d) :
    IntegrableOn (fun t ↦ v (t - a)) (Icc a (a + d)) := by
  have hi := hv.comp_sub_right a
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right hd)).mp
  simpa only [zero_add, add_comm d a] using hi

/-- Finite-atomic realization preserves every point of the occupation path, so
closed or active state restrictions can be imposed on the given path. -/
theorem exists_finiteRelaxedAdmissiblePair_of_variableTimeRelaxedAdmissible_of_state_mem
    (P : FiniteRelaxedBolzaData E U)
    (hcontrol : P.controlGraph = univ) (hf : Continuous P.dynamics)
    (hl : Continuous P.runningCost) {a d : ℝ} (hd : 0 < d)
    {x : ControlTime d →ᵇ E}
    {ρ : RelaxedControl (ControlTime d) U (horizonProbability d hd)}
    (ha : a ∈ Icc P.a P.b) (hb : a + d ∈ Icc P.a P.b)
    (hstate : ∀ s : ControlTime d, (a + s, x s) ∈ P.stateDomain)
    (hx : IsVariableTimeRelaxedAdmissible (fun t y u ↦ P.dynamics (t, y, u))
      {e | (e.1.1, e.1.2, e.2.1, e.2.2) ∈ P.boundary} a d hd x ρ) :
    ∃ q : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P,
      (q.startTime : ℝ) = a ∧ (q.endTime : ℝ) = a + d ∧
      q.path = (fun t ↦ x (projIcc 0 d hd.le (t - a))) ∧
      q.objective = variableTimeCost (fun t y u ↦ P.runningCost (t, y, u))
        (fun v w ↦ P.terminalCost (v.1, v.2, w.1, w.2)) a d hd x ρ := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let N := Module.finrank ℝ (E × ℝ) + 1
  let f (s : ControlTime d) (y : E) (u : U) := P.dynamics (a + s, y, u)
  let l (s : ControlTime d) (y : E) (u : U) := P.runningCost (a + s, y, u)
  let K (z : ControlTime d × U) : ℝ := l z.1 (x z.1) z.2
  let Z (z : ControlTime d × U) : E × ℝ := (f z.1 (x z.1) z.2, K z)
  let V (s : ControlTime d) : E := ∫ u, f s (x s) u ∂ρ.kernel s
  let L (s : ControlTime d) : ℝ := ∫ u, K (s, u) ∂ρ.kernel s
  have hf₀ : Continuous (fun z : (ControlTime d × E) × U ↦ f z.1.1 z.1.2 z.2) :=
    hf.comp ((continuous_const.add (continuous_subtype_val.comp continuous_fst.fst)).prodMk
      (continuous_fst.snd.prodMk continuous_snd))
  have hK : Continuous K :=
    hl.comp ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      ((x.continuous.comp continuous_fst).prodMk continuous_snd))
  have hZ : Continuous Z :=
    (hf₀.comp ((continuous_fst.prodMk (x.continuous.comp continuous_fst)).prodMk
      continuous_snd)).prodMk hK
  have hZsec (s : ControlTime d) : Continuous (fun u ↦ Z (s, u)) :=
    hZ.comp (continuous_const.prodMk continuous_id)
  obtain ⟨u, hu, hmoment⟩ := ρ.exists_finiteAtoms_average Z hZ.measurable hZsec
  have hVeq (s : ControlTime d) :
      finiteRelaxedVelocity N P.dynamics (a + s, x s, u s) = V s := by
    have h := congrArg (ContinuousLinearMap.fst ℝ E ℝ) (hmoment s).2.2
    rw [map_sum] at h
    change (∑ i, (ContinuousLinearMap.fst ℝ E ℝ) ((u s).1 i • Z (s, (u s).2 i))) =
      (integratedVelocityCost f l x ρ s).1 at h
    rw [integratedVelocityCost_fst f l x ρ s (hZsec s).fst (hZsec s).snd] at h
    simpa only [V, finiteRelaxedVelocity, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.coe_fst', Z, f] using h
  have hLeq (s : ControlTime d) :
      finiteRelaxedRunningCost N P.runningCost (a + s, x s, u s) = L s := by
    have h := congrArg (ContinuousLinearMap.snd ℝ E ℝ) (hmoment s).2.2
    rw [map_sum] at h
    change (∑ i, (ContinuousLinearMap.snd ℝ E ℝ) ((u s).1 i • Z (s, (u s).2 i))) =
      (integratedVelocityCost f l x ρ s).2 at h
    rw [integratedVelocityCost_snd f l x ρ s (hZsec s).fst (hZsec s).snd] at h
    simpa only [L, finiteRelaxedRunningCost, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.coe_snd', Z, K, l, smul_eq_mul] using h
  obtain ⟨hVi, hxprim, _, _⟩ := relaxedTrajectory_clamp_integral hd hf₀ hx.1
  have hKi : Integrable K ρ.measure :=
    hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hLbound (s : ControlTime d) : ‖L s‖ ≤ M := by
    simpa [Measure.real, L] using norm_integral_le_of_norm_le_const
      (μ := ρ.kernel s) (f := fun u ↦ K (s, u))
      (Eventually.of_forall fun u ↦ hM (s, u) (mem_univ _))
  have hLi := intervalIntegrable_horizon_extend hd
    (ρ.stronglyMeasurable_average hK.stronglyMeasurable).measurable hLbound
  let elapsed (t : ℝ) := projIcc 0 d hd.le (t - a)
  let path (t : ℝ) := x (elapsed t)
  let control (t : ℝ) := u (elapsed t)
  let velocity (t : ℝ) := finiteRelaxedVelocity N P.dynamics (t, path t, control t)
  let cost (t : ℝ) := finiteRelaxedRunningCost N P.runningCost (t, path t, control t)
  have helapsed : Continuous elapsed :=
    continuous_projIcc.comp (continuous_id.sub continuous_const)
  have hshift (t : ℝ) (ht : t ∈ Icc a (a + d)) : t - a ∈ Icc 0 d :=
    ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add.mpr (by simpa only [add_comm d a] using ht.2)⟩
  have htime (t : ℝ) (ht : t ∈ Icc a (a + d)) : a + (elapsed t : ℝ) = t := by
    simp only [elapsed, projIcc_of_mem hd.le (hshift t ht), add_sub_cancel]
  have hvelocity : EqOn velocity (fun t ↦ V (elapsed t)) (Icc a (a + d)) := by
    intro t ht
    have h := hVeq (elapsed t)
    rw [htime t ht] at h
    exact h
  have hcost : EqOn cost (fun t ↦ L (elapsed t)) (Icc a (a + d)) := by
    intro t ht
    have h := hLeq (elapsed t)
    rw [htime t ht] at h
    exact h
  have hvelocity_i : IntegrableOn velocity (Icc a (a + d)) :=
    (integrableOn_shift_horizon hd.le hVi).congr_fun hvelocity.symm measurableSet_Icc
  have hcost_i : IntegrableOn cost (Icc a (a + d)) :=
    (integrableOn_shift_horizon hd.le hLi).congr_fun hcost.symm measurableSet_Icc
  have hprim (t : ℝ) (ht : t ∈ Icc a (a + d)) :
      path t = x (timeZero d hd.le) + ∫ s in a..t, velocity s := by
    have hcomp : (∫ s in a..t, velocity s) = ∫ s in a..t, V (elapsed s) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact hvelocity.mono (Icc_subset_Icc_right ht.2)
    rw [hcomp, intervalIntegral.integral_comp_sub_right (f := fun s ↦ V (projIcc 0 d hd.le s)),
      sub_self]
    exact hxprim (t - a) (hshift t ht)
  have hlaw (s t : ℝ) (hs : s ∈ Icc a (a + d)) (ht : t ∈ Icc a (a + d)) (hst : s ≤ t) :
      path t - path s = ∫ z in Ioc s t, velocity z := by
    have hvi (r : ℝ) (hr : r ∈ Icc a (a + d)) : IntervalIntegrable velocity volume a r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
        (hvelocity_i.mono_set ((Ioc_subset_Icc_self).trans (Icc_subset_Icc_right hr.2)))
    rw [hprim t ht, hprim s hs, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hvi t ht) (hvi s hs),
      intervalIntegral.integral_of_le hst]
  have hleft : path a = x (timeZero d hd.le) := by
    change x (projIcc 0 d hd.le (a - a)) = _
    rw [sub_self, projIcc_of_mem hd.le (left_mem_Icc.mpr hd.le)]
    rfl
  have hright : path (a + d) = x (timeEnd d hd.le) := by
    change x (projIcc 0 d hd.le (a + d - a)) = _
    rw [add_sub_cancel_left, projIcc_of_mem hd.le (right_mem_Icc.mpr hd.le)]
    rfl
  let q : FiniteRelaxedAdmissiblePair N P :=
    { startTime := ⟨a, ha⟩
      endTime := ⟨a + d, hb⟩
      time_lt := lt_add_of_pos_right _ hd
      path := path
      control := control
      measurable_control := hu.comp helapsed.measurable
      continuous_path := (x.continuous.comp helapsed).continuousOn
      state_mem := fun t ht ↦ by
        have h := hstate (elapsed t)
        rw [htime t ht] at h
        exact h
      graph_mem := Eventually.of_forall fun t ↦
        ⟨(hmoment (elapsed t)).1, (hmoment (elapsed t)).2.1,
          fun _ ↦ hcontrol ▸ mem_univ _⟩
      velocity_integrable := hvelocity_i
      cost_integrable := hcost_i
      integral_law := fun s hs t ht hst ↦ hlaw s t hs ht hst
      boundary_mem := by
        change (a, path a, a + d, path (a + d)) ∈ P.boundary
        rw [hleft, hright]
        exact hx.2 }
  refine ⟨q, rfl, rfl, rfl, ?_⟩
  change P.terminalCost (a, path a, a + d, path (a + d)) + (∫ t in Icc a (a + d), cost t) =
    P.terminalCost (a, x (timeZero d hd.le), a + d, x (timeEnd d hd.le)) +
      d * ∫ z, K z ∂ρ.measure
  rw [hleft, hright, setIntegral_congr_fun measurableSet_Icc hcost,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hd.le),
    intervalIntegral.integral_comp_sub_right (f := fun s ↦ L (projIcc 0 d hd.le s)),
    sub_self, add_sub_cancel_left, ← integral_horizon_eq_intervalIntegral hd L,
    smul_eq_mul, ρ.integral_kernel hKi]

/-- Every admissible occupation path for a fixed compact control space
is represented by an admissible finite relaxed pair with the same physical
times, clamped trajectory and objective. The physical problem may constrain
its endpoints within the common time interval. -/
theorem exists_finiteRelaxedAdmissiblePair_of_variableTimeRelaxedAdmissible
    (P : FiniteRelaxedBolzaData E U) (hstate : P.stateDomain = univ)
    (hcontrol : P.controlGraph = univ) (hf : Continuous P.dynamics)
    (hl : Continuous P.runningCost) {a d : ℝ} (hd : 0 < d)
    {x : ControlTime d →ᵇ E}
    {ρ : RelaxedControl (ControlTime d) U (horizonProbability d hd)}
    (ha : a ∈ Icc P.a P.b) (hb : a + d ∈ Icc P.a P.b)
    (hx : IsVariableTimeRelaxedAdmissible (fun t y u ↦ P.dynamics (t, y, u))
      {e | (e.1.1, e.1.2, e.2.1, e.2.2) ∈ P.boundary} a d hd x ρ) :
    ∃ q : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P,
      (q.startTime : ℝ) = a ∧ (q.endTime : ℝ) = a + d ∧
      q.path = (fun t ↦ x (projIcc 0 d hd.le (t - a))) ∧
      q.objective = variableTimeCost (fun t y u ↦ P.runningCost (t, y, u))
        (fun v w ↦ P.terminalCost (v.1, v.2, w.1, w.2)) a d hd x ρ :=
  exists_finiteRelaxedAdmissiblePair_of_variableTimeRelaxedAdmissible_of_state_mem
    P hcontrol hf hl hd ha hb (fun _ ↦ hstate ▸ mem_univ _) hx

end OptimalControl

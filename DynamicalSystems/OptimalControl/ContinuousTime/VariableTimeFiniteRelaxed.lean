/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedAdmissible
import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedOccupation
import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedTimeRescaling
import DynamicalSystems.OptimalControl.ContinuousTime.OccupationHamiltonianMinimum

/-! Exact transport from real-time finite atomic pairs to occupation trajectories. -/

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Interval

namespace OptimalControl

private theorem integral_shift_clamp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℝ} (hd : 0 < d) (a : ℝ) (v : ℝ → X) (s : ControlTime d) :
    (∫ τ in (0 : ℝ)..(s : ℝ), v (a + projIcc 0 d hd.le τ)) =
      ∫ t in Ioc a (a + s), v t := by
  calc
    _ = ∫ τ in (0 : ℝ)..(s : ℝ), v (a + τ) := by
      simp only [intervalIntegral.integral_of_le s.2.1]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      change v (a + (projIcc 0 d hd.le t : ℝ)) = v (a + t)
      rw [projIcc_of_mem hd.le (Ioc_subset_Icc_self (Ioc_subset_Ioc_right s.2.2 ht))]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_left, add_zero,
        intervalIntegral.integral_of_le (by linarith [s.2.1])]

private theorem ae_horizon_shift {d : ℝ} (hd : 0 < d) (a : ℝ) {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Icc a (a + d)), p t) :
    ∀ᵐ τ : ControlTime d ∂(horizonProbability d hd).toMeasure, p (a + τ) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft a
  have he : e ⁻¹' Icc a (a + d) = Icc 0 d := by
    ext s
    change (a ≤ a + s ∧ a + s ≤ a + d) ↔ (0 ≤ s ∧ s ≤ d)
    simp
  have hmap : (volume.restrict (Icc 0 d)).map e = volume.restrict (Icc a (a + d)) := by
    rw [← he, ← e.restrict_map]
    change ((volume.map (fun x : ℝ ↦ a + x)).restrict _) = _
    rw [(measurePreserving_add_left volume a).map_eq]
  have hb : ∀ᵐ s ∂volume.restrict (Icc 0 d), p (a + s) :=
    e.measurableEmbedding.ae_map_iff.mp (hmap.symm ▸ hp)
  have hc : ∀ᵐ τ : ControlTime d ∂horizonVolume d, p (a + τ) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).ae_map_iff.mp
      ((map_horizonVolume d).symm ▸ hb)
  exact Measure.ae_smul_measure hc (ENNReal.ofReal d)⁻¹

namespace FiniteRelaxedAdmissiblePair

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U]
variable {P : FiniteRelaxedBolzaData E U} {N : ℕ} (p : FiniteRelaxedAdmissiblePair N P)

/-- Elapsed time of the finite-atomic trajectory. -/
def duration : ℝ := (p.endTime : ℝ) - p.startTime

/-- An admissible finite-atomic trajectory has positive duration. -/
theorem duration_pos : 0 < p.duration := sub_pos.mpr p.time_lt

/-- Translating the final elapsed time gives the original final time. -/
@[simp] theorem start_add_duration : (p.startTime : ℝ) + p.duration = p.endTime := by
  unfold duration
  ring

private theorem shiftedTime_mem (s : ControlTime p.duration) :
    (p.startTime : ℝ) + s ∈ Icc (p.startTime : ℝ) p.endTime := by
  refine ⟨le_add_of_nonneg_right s.2.1, ?_⟩
  calc
    _ ≤ (p.startTime : ℝ) + p.duration := by linarith [s.2.2]
    _ = _ := p.start_add_duration

/-- The finite-atomic trajectory in elapsed time, preserving both endpoints. -/
noncomputable def occupationPath : ControlTime p.duration →ᵇ E :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun s ↦ p.path (p.startTime + s),
      p.continuous_path.comp_continuous
        (continuous_const.add continuous_subtype_val) p.shiftedTime_mem⟩

@[simp] theorem occupationPath_apply (s : ControlTime p.duration) :
    p.occupationPath s = p.path (p.startTime + s) := rfl

private theorem shiftedControl_measurable :
    Measurable (fun s : ControlTime p.duration ↦ p.control (p.startTime + s)) :=
  p.measurable_control.comp (continuous_const.add
    (continuous_subtype_val (p := fun s : ℝ ↦ s ∈ Icc 0 p.duration))).measurable

private theorem shiftedControl_simplex :
    ∀ᵐ s : ControlTime p.duration ∂(horizonProbability p.duration p.duration_pos).toMeasure,
      (∀ i, 0 ≤ (p.control (p.startTime + s)).1 i) ∧
        ∑ i, (p.control (p.startTime + s)).1 i = 1 :=
  ae_horizon_shift p.duration_pos p.startTime
    (p := fun t ↦ (∀ i, 0 ≤ (p.control t).1 i) ∧ ∑ i, (p.control t).1 i = 1)
    (by rw [p.start_add_duration]; exact p.graph_mem.mono fun _ h ↦ ⟨h.1, h.2.1⟩)

variable [Nonempty U]

/-- The occupation measure of the original finite-atomic control, in elapsed time. -/
noncomputable def occupation :
    RelaxedControl (ControlTime p.duration) U (horizonProbability p.duration p.duration_pos) :=
  RelaxedControl.ofFiniteAtoms _ _ p.shiftedControl_measurable

variable [CompleteSpace E]
  [MetricSpace U] [BorelSpace U] [CompactSpace U]

/-- The occupation dynamics and endpoint tuple are those of the finite-atomic pair. -/
theorem occupation_admissible (hf : Continuous P.dynamics) :
    IsVariableTimeRelaxedAdmissible (fun t x u ↦ P.dynamics (t, x, u))
      {z | (z.1.1, z.1.2, z.2.1, z.2.2) ∈ P.boundary}
      p.startTime p.duration p.duration_pos p.occupationPath p.occupation := by
  let f : ControlTime p.duration × U → E :=
    fun z ↦ P.dynamics (p.startTime + z.1, p.occupationPath z.1, z.2)
  have hfc : Continuous f :=
    hf.comp ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      ((p.occupationPath.continuous.comp continuous_fst).prodMk continuous_snd))
  have hfi : Integrable f p.occupation.measure :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · intro s
    change p.occupationPath s = p.occupationPath (timeZero p.duration p.duration_pos.le) +
      p.duration • ∫ z in Ioc (timeZero p.duration p.duration_pos.le) s ×ˢ univ,
        f z ∂p.occupation.measure
    simp only [occupation]
    rw [RelaxedControl.setIntegral_ofFiniteAtoms _ _ _ p.shiftedControl_simplex
      measurableSet_Ioc f hfi.integrableOn]
    change p.occupationPath s = p.occupationPath (timeZero p.duration p.duration_pos.le) +
      p.duration • ∫ τ in Ioc (timeZero p.duration p.duration_pos.le) s,
        p.velocity (p.startTime + τ) ∂horizonProbability p.duration p.duration_pos
    rw [integral_horizon_prefix p.duration_pos, integral_shift_clamp p.duration_pos,
      occupationPath_apply, occupationPath_apply]
    have hl := p.integral_law p.startTime (left_mem_Icc.mpr p.time_lt.le)
      (p.startTime + s) (p.shiftedTime_mem s) (le_add_of_nonneg_right s.2.1)
    simp only [timeZero, add_zero]
    change p.path (p.startTime + s) - p.path p.startTime =
      ∫ t in Ioc (p.startTime : ℝ) (p.startTime + s), p.velocity t at hl
    rw [← hl, add_sub_cancel]
  · simpa [timeZero, timeEnd] using p.boundary_mem

omit [CompleteSpace E] in
/-- The time translation and occupation measure preserve the exact Bolza cost. -/
theorem occupation_cost (hc : Continuous P.runningCost) :
    variableTimeCost (fun t x u ↦ P.runningCost (t, x, u))
      (fun z w ↦ P.terminalCost (z.1, z.2, w.1, w.2))
      p.startTime p.duration p.duration_pos p.occupationPath p.occupation = p.objective := by
  let f : ControlTime p.duration × U → ℝ :=
    fun z ↦ P.runningCost (p.startTime + z.1, p.occupationPath z.1, z.2)
  have hfc : Continuous f :=
    hc.comp ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      ((p.occupationPath.continuous.comp continuous_fst).prodMk continuous_snd))
  have hfi : Integrable f p.occupation.measure :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold variableTimeCost
  change _ + p.duration * (∫ z, f z ∂p.occupation.measure) = _
  simp only [occupation]
  rw [RelaxedControl.integral_ofFiniteAtoms _ _ _ p.shiftedControl_simplex f hfi]
  change _ + p.duration • (∫ τ : ControlTime p.duration, p.cost (p.startTime + τ)
    ∂horizonProbability p.duration p.duration_pos) = _
  have hshift := integral_shift_clamp p.duration_pos p.startTime p.cost
    (timeEnd p.duration p.duration_pos.le)
  change (∫ τ in (0 : ℝ)..p.duration, p.cost (p.startTime +
    projIcc 0 p.duration p.duration_pos.le τ)) =
      ∫ t in Ioc (p.startTime : ℝ) (p.startTime + p.duration), p.cost t at hshift
  rw [integral_horizon_eq_intervalIntegral p.duration_pos, hshift, ← integral_Icc_eq_integral_Ioc]
  simp [objective, endpointData, timeZero, timeEnd]

end FiniteRelaxedAdmissiblePair

end OptimalControl

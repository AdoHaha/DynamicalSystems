/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeFiniteRelaxed
import DynamicalSystems.OptimalControl.ContinuousTime.ClockPMPAlgebra
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Physical and clock-augmented finite-atomic Bolza problems. -/

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ENNReal Interval

namespace OptimalControl

private theorem affineTime_quasiMeasurePreserving (a d : ℝ) (hd : d ≠ 0) :
    Measure.QuasiMeasurePreserving (fun s : ℝ ↦ a + d * s) volume volume :=
  (measurePreserving_add_left volume a).quasiMeasurePreserving.comp
    (by
      refine ⟨continuous_const.mul continuous_id |>.measurable, ?_⟩
      rw [Real.map_volume_mul_left hd]
      exact fun s hs ↦ by simp [Measure.smul_apply, hs])

private theorem intervalIntegrable_comp_affine {E : Type*} [NormedAddCommGroup E]
    {a d l r : ℝ} (hd : d ≠ 0) {f : ℝ → E}
    (hf : IntervalIntegrable f volume (a + d * l) (a + d * r)) :
    IntervalIntegrable (fun s ↦ f (a + d * s)) volume l r := by
  have h := (hf.comp_add_left a).comp_mul_left (c := d)
  convert h using 1 <;> symm <;> apply (div_eq_iff hd).2 <;> ring

private theorem ae_affineTime_restrict {a d l r : ℝ} (hd : 0 < d) {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Icc (a + d * l) (a + d * r)), p t) :
    ∀ᵐ s ∂volume.restrict (Icc l r), p (a + d * s) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hp ⊢
  filter_upwards [(affineTime_quasiMeasurePreserving a d hd.ne').ae hp] with s hs hI
  exact hs ⟨by gcongr; exact hI.1, by gcongr; exact hI.2⟩

private theorem integral_Ioc_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a d l r : ℝ} (hd : 0 < d) (hlr : l ≤ r) (v : ℝ → E) :
    d • (∫ s in Ioc l r, v (a + d * s)) = ∫ t in Ioc (a + d * l) (a + d * r), v t := by
  rw [← intervalIntegral.integral_of_le hlr, ← intervalIntegral.integral_of_le
    (show a + d * l ≤ a + d * r by gcongr)]
  exact intervalIntegral.smul_integral_comp_add_mul v d a

/-- The clock state uses the Hilbert product norm to support the finite-atomic
Bolza adjoint theorem. Its underlying coordinates are physical time, physical
state, and duration. -/
abbrev BolzaClockState (E : Type*) := WithLp 2 (WithLp 2 (ℝ × E) × ℝ)

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U]

/-- Linear coordinates for the clock state. -/
noncomputable def bolzaClockCoordinates : BolzaClockState E ≃L[ℝ] ClockState E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × E)) ℝ).trans
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))

@[simp] theorem bolzaClockCoordinates_apply (z : BolzaClockState E) :
    bolzaClockCoordinates z = ((z.fst.fst, z.fst.snd), z.snd) := rfl

/-- Lift physical time and state directions with zero duration variation. -/
noncomputable def bolzaClockPhysicalLift : (ℝ × E) →L[ℝ] BolzaClockState E :=
  (bolzaClockCoordinates (E := E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (ℝ × E) ℝ)

/-- The duration direction can vary independently of the physical endpoint. -/
noncomputable def bolzaClockDurationLift : ℝ →L[ℝ] BolzaClockState E :=
  (bolzaClockCoordinates (E := E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (ℝ × E) ℝ)

/-- Projection from augmented endpoints to the original physical endpoints. -/
noncomputable def bolzaClockEndpoints :
    BolzaClockState E × BolzaClockState E →L[ℝ] ((ℝ × E) × (ℝ × E)) :=
  clockEndpointProjection.comp
    ((bolzaClockCoordinates (E := E)).prodCongr
      (bolzaClockCoordinates (E := E))).toContinuousLinearMap

@[simp] theorem bolzaClockEndpoints_apply (z : BolzaClockState E × BolzaClockState E) :
    bolzaClockEndpoints z = ((z.1.fst.fst, z.1.fst.snd), (z.2.fst.fst, z.2.fst.snd)) := rfl

theorem bolzaClockEndpoints_surjective :
    Function.Surjective (bolzaClockEndpoints (E := E)) :=
  clockEndpointProjection_surjective.comp
    ((bolzaClockCoordinates (E := E)).prodCongr (bolzaClockCoordinates (E := E))).surjective

namespace FiniteRelaxedBolzaData

/-- The normalized fixed-interval Bolza problem. The original constraint
graph is evaluated at the physical clock state, along with the original
state domain and endpoint set. -/
noncomputable def clockAugment (P : FiniteRelaxedBolzaData E U) :
    FiniteRelaxedBolzaData (BolzaClockState E) U where
  a := 0
  b := 1
  time_order := zero_le_one
  stateDomain := {z | 0 < z.2.snd ∧ (z.2.fst.fst, z.2.fst.snd) ∈ P.stateDomain ∧
    z.2.fst.fst ∈ Icc P.a P.b}
  controlGraph := {z | (z.2.1.fst.fst, z.2.1.fst.snd, z.2.2) ∈ P.controlGraph}
  dynamics := fun z ↦ (bolzaClockCoordinates (E := E)).symm
    (clockAugmentedDynamics (fun t x u ↦ P.dynamics (t, x, u))
      (bolzaClockCoordinates z.2.1) z.2.2)
  runningCost := fun z ↦ z.2.1.snd * P.runningCost (z.2.1.fst.fst, z.2.1.fst.snd, z.2.2)
  boundary := {z | (z.2.1.fst.fst, z.2.1.fst.snd,
    z.2.2.2.fst.fst, z.2.2.2.fst.snd) ∈ P.boundary}
  terminalCost := fun z ↦ P.terminalCost
    (z.2.1.fst.fst, z.2.1.fst.snd, z.2.2.2.fst.fst, z.2.2.2.fst.snd)

variable (P : FiniteRelaxedBolzaData E U)

omit [MeasurableSpace U] in
private theorem clockAugment_velocity (N : ℕ) (s : ℝ) (z : BolzaClockState E)
    (u : FiniteRelaxedControl N U) :
    bolzaClockCoordinates (finiteRelaxedVelocity N P.clockAugment.dynamics (s, z, u)) =
      ((∑ i, u.1 i * z.snd,
        z.snd • finiteRelaxedVelocity N P.dynamics (z.fst.fst, z.fst.snd, u)), 0) := by
  simp only [finiteRelaxedVelocity, map_sum, map_smul, clockAugment,
    ContinuousLinearEquiv.apply_symm_apply, clockAugmentedDynamics, bolzaClockCoordinates_apply,
    Prod.smul_mk, smul_eq_mul, mul_zero]
  apply Prod.ext
  · apply Prod.ext
    · simp only [Prod.fst_sum]
    · simp only [Prod.fst_sum, Prod.snd_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  · simp only [Prod.snd_sum, Finset.sum_const_zero]

omit [MeasurableSpace U] in
private theorem clockAugment_cost (N : ℕ) (s : ℝ) (z : BolzaClockState E)
    (u : FiniteRelaxedControl N U) :
    finiteRelaxedRunningCost N P.clockAugment.runningCost (s, z, u) =
      z.snd * finiteRelaxedRunningCost N P.runningCost (z.fst.fst, z.fst.snd, u) := by
  simp only [finiteRelaxedRunningCost, clockAugment, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end FiniteRelaxedBolzaData

namespace FiniteRelaxedAdmissiblePair

variable [CompleteSpace E] {N : ℕ} {P : FiniteRelaxedBolzaData E U}
  (p : FiniteRelaxedAdmissiblePair N P)

private abbrev toClockTime (s : ℝ) : ℝ := (p.startTime : ℝ) + p.duration * s

omit [CompleteSpace E] in
private theorem toClockTime_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    p.toClockTime s ∈ Icc (p.startTime : ℝ) p.endTime := by
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg p.duration_pos.le hs.1)
  · rw [← p.start_add_duration]
    change (p.startTime : ℝ) + p.duration * s ≤ (p.startTime : ℝ) + p.duration
    linarith only [mul_le_of_le_one_right p.duration_pos.le hs.2]

omit [CompleteSpace E] in
private theorem clockWeights :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      (p.toClockTime s, p.path (p.toClockTime s), p.control (p.toClockTime s)) ∈
        finiteRelaxedControlGraph N P.controlGraph :=
  ae_affineTime_restrict p.duration_pos (p := fun t ↦
    (t, p.path t, p.control t) ∈ finiteRelaxedControlGraph N P.controlGraph)
    (by simpa only [mul_zero, mul_one, add_zero, p.start_add_duration] using p.graph_mem)

omit [CompleteSpace E] in
private theorem ordinaryVelocity_reindex :
    IntegrableOn (fun s ↦ p.duration • p.velocity (p.toClockTime s)) (Icc (0 : ℝ) 1) := by
  have hp : IntervalIntegrable p.velocity volume p.startTime p.endTime :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le p.time_lt.le).2 p.velocity_integrable
  have hp' := intervalIntegrable_comp_affine (a := (p.startTime : ℝ)) (l := 0) (r := 1)
    (f := p.velocity) p.duration_pos.ne'
    (by simpa only [mul_zero, mul_one, add_zero, p.start_add_duration] using hp)
  have hi : IntegrableOn (fun s ↦ p.velocity (p.toClockTime s)) (Icc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hp'
  exact Integrable.smul _ hi

omit [CompleteSpace E] in
private theorem ordinaryCost_reindex :
    IntegrableOn (fun s ↦ p.duration * p.cost (p.toClockTime s)) (Icc (0 : ℝ) 1) := by
  have hp : IntervalIntegrable p.cost volume p.startTime p.endTime :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le p.time_lt.le).2 p.cost_integrable
  have hp' := intervalIntegrable_comp_affine (a := (p.startTime : ℝ)) (l := 0) (r := 1)
    (f := p.cost) p.duration_pos.ne'
    (by simpa only [mul_zero, mul_one, add_zero, p.start_add_duration] using hp)
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hp').const_mul _

private noncomputable def clockPath (s : ℝ) : BolzaClockState E :=
  (bolzaClockCoordinates (E := E)).symm ((p.toClockTime s, p.path (p.toClockTime s)), p.duration)

omit [CompleteSpace E] in
private theorem clockVelocity :
    (fun s ↦ bolzaClockCoordinates (finiteRelaxedVelocity N P.clockAugment.dynamics
      (s, p.clockPath s, p.control (p.toClockTime s)))) =ᵐ[volume.restrict (Icc 0 1)]
      (fun s ↦ ((p.duration, p.duration • p.velocity (p.toClockTime s)), (0 : ℝ))) := by
  filter_upwards [p.clockWeights] with s h
  have hw : ∑ i, (p.control (p.toClockTime s)).1 i = 1 := h.2.1
  rw [P.clockAugment_velocity]
  change ((∑ i, (p.control (p.toClockTime s)).1 i * p.duration,
      p.duration • p.velocity (p.toClockTime s)), 0) = _
  rw [← Finset.sum_mul, hw, one_mul]

omit [CompleteSpace E] in
private theorem coordinateClockVelocityIntegrable :
    IntegrableOn (fun s ↦ bolzaClockCoordinates (finiteRelaxedVelocity N P.clockAugment.dynamics
      (s, p.clockPath s, p.control (p.toClockTime s)))) (Icc (0 : ℝ) 1) := by
  exact (((integrable_const p.duration).prodMk p.ordinaryVelocity_reindex).prodMk
    (integrable_const (0 : ℝ))).congr p.clockVelocity.symm

set_option maxHeartbeats 650000 in
-- The fixed-clock pair carries the actual dynamics and cost on every subinterval.
/-- An actual finite-atomic physical pair lifts to the normalized clock
problem without compactness or continuity in the control variable. -/
noncomputable def clockLift : FiniteRelaxedAdmissiblePair N P.clockAugment where
  startTime := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  endTime := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  time_lt := zero_lt_one
  path := p.clockPath
  control := fun s ↦ p.control (p.toClockTime s)
  measurable_control := p.measurable_control.comp
    (continuous_const.add (continuous_const.mul continuous_id)).measurable
  continuous_path := by
    have hc : Continuous p.toClockTime := continuous_const.add (continuous_const.mul continuous_id)
    exact (bolzaClockCoordinates (E := E)).symm.continuous.comp_continuousOn
      ((hc.continuousOn.prodMk (p.continuous_path.comp hc.continuousOn
        fun _ hs ↦ p.toClockTime_mem hs)).prodMk continuousOn_const)
  state_mem := fun _ hs ↦
    ⟨p.duration_pos, p.state_mem _ (p.toClockTime_mem hs),
      Icc_subset_Icc p.startTime.2.1 p.endTime.2.2 (p.toClockTime_mem hs)⟩
  graph_mem := p.clockWeights
  velocity_integrable := by
    have h := (bolzaClockCoordinates (E := E)).symm.toContinuousLinearMap.integrable_comp
      p.coordinateClockVelocityIntegrable
    simpa only [IntegrableOn, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply] using h
  cost_integrable := by
    simp_rw [P.clockAugment_cost]
    exact p.ordinaryCost_reindex
  integral_law := by
    intro l hl r hr hlr
    have hi := p.coordinateClockVelocityIntegrable.mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hl.1 hr.2))
    have hj := (bolzaClockCoordinates (E := E)).symm.toContinuousLinearMap.integrable_comp hi
    have hfi : IntegrableOn (fun s ↦ finiteRelaxedVelocity N P.clockAugment.dynamics
        (s, p.clockPath s, p.control (p.toClockTime s))) (Ioc l r) := by
      simpa only [IntegrableOn, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply] using hj
    apply (bolzaClockCoordinates (E := E)).injective
    rw [map_sub]
    have hcomm := (bolzaClockCoordinates (E := E)).toContinuousLinearMap.integral_comp_comm hfi
    simp only [ContinuousLinearEquiv.coe_coe] at hcomm
    rw [← hcomm]
    have he := p.clockVelocity.filter_mono
      (ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc hl.1 hr.2)) le_rfl))
    rw [integral_congr_ae he]
    have hv := p.ordinaryVelocity_reindex.mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hl.1 hr.2))
    let f (s : ℝ) : ClockState E := ((p.duration, p.duration • p.velocity (p.toClockTime s)), 0)
    have hpr : IntegrableOn f (Ioc l r) :=
      ((integrable_const _).prodMk hv).prodMk (integrable_const _)
    change ((p.toClockTime r, p.path (p.toClockTime r)), p.duration) -
      ((p.toClockTime l, p.path (p.toClockTime l)), p.duration) = ∫ s in Ioc l r, f s
    apply Prod.ext
    · apply Prod.ext
      · have ht := ((fst ℝ ℝ E).comp (fst ℝ (ℝ × E) ℝ)).integral_comp_comm hpr
        change (∫ _s in Ioc l r, p.duration) = (∫ s in Ioc l r, f s).1.1 at ht
        rw [← ht, integral_const, measureReal_restrict_apply_univ, measureReal_def,
          Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr), smul_eq_mul]
        change p.toClockTime r - p.toClockTime l = (r - l) * p.duration
        dsimp only [toClockTime]
        ring
      · have hv' := ((snd ℝ ℝ E).comp (fst ℝ (ℝ × E) ℝ)).integral_comp_comm hpr
        change (∫ s in Ioc l r, p.duration • p.velocity (p.toClockTime s)) =
          (∫ s in Ioc l r, f s).1.2 at hv'
        rw [← hv']
        change p.path (p.toClockTime r) - p.path (p.toClockTime l) =
          ∫ s in Ioc l r, p.duration • p.velocity (p.toClockTime s)
        rw [integral_smul, integral_Ioc_comp_affine p.duration_pos hlr]
        apply p.integral_law _ (p.toClockTime_mem hl) _ (p.toClockTime_mem hr)
        dsimp only [toClockTime]
        gcongr
        exact p.duration_pos.le
    · have hzero := (snd ℝ (ℝ × E) ℝ).integral_comp_comm hpr
      change (∫ _s in Ioc l r, (0 : ℝ)) = (∫ s in Ioc l r, f s).2 at hzero
      rw [← hzero]
      simp
  boundary_mem := by
    change (p.toClockTime 0, p.path (p.toClockTime 0), p.toClockTime 1, p.path (p.toClockTime 1))
      ∈ P.boundary
    simpa only [toClockTime, mul_zero, mul_one, add_zero, p.start_add_duration] using p.boundary_mem

/-- The normalized pair retains the exact objective. -/
theorem clockLift_objective : p.clockLift.objective = p.objective := by
  unfold objective
  have h (s : ℝ) : p.clockLift.cost s = p.duration * p.cost (p.toClockTime s) := by
    change finiteRelaxedRunningCost N P.clockAugment.runningCost
        (s, p.clockPath s, p.control (p.toClockTime s)) = _
    rw [P.clockAugment_cost]
    rfl
  simp only [h, show (p.clockLift.startTime : ℝ) = 0 from rfl,
    show (p.clockLift.endTime : ℝ) = 1 from rfl]
  congr 1
  · change P.terminalCost
      (p.toClockTime 0, p.path (p.toClockTime 0), p.toClockTime 1, p.path (p.toClockTime 1)) = _
    simp only [toClockTime, mul_zero, mul_one, add_zero, start_add_duration, endpointData]
  · rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    change (∫ s in Ioc (0 : ℝ) 1, p.duration • p.cost (p.toClockTime s)) = _
    rw [integral_smul, integral_Ioc_comp_affine p.duration_pos zero_le_one]
    simp only [mul_zero, mul_one, add_zero, start_add_duration]

/-- The state of the lifted trajectory at a normalized time. -/
@[simp] theorem clockLift_coordinates (s : ℝ) :
    bolzaClockCoordinates (p.clockLift.path s) =
      (((p.startTime : ℝ) + p.duration * s, p.path (p.startTime + p.duration * s)), p.duration) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- The lifted control is the original atomic law evaluated at physical time. -/
@[simp] theorem clockLift_control (s : ℝ) :
    p.clockLift.control s = p.control (p.startTime + p.duration * s) := rfl

variable (q : FiniteRelaxedAdmissiblePair N P.clockAugment)

private noncomputable def clockDurationMap : BolzaClockState E →L[ℝ] ℝ :=
  (snd ℝ (ℝ × E) ℝ).comp (bolzaClockCoordinates (E := E)).toContinuousLinearMap

private noncomputable def clockTimeMap : BolzaClockState E →L[ℝ] ℝ :=
  (fst ℝ ℝ E).comp ((fst ℝ (ℝ × E) ℝ).comp
    (bolzaClockCoordinates (E := E)).toContinuousLinearMap)

private noncomputable def clockStateMap : BolzaClockState E →L[ℝ] E :=
  (snd ℝ ℝ E).comp ((fst ℝ (ℝ × E) ℝ).comp
    (bolzaClockCoordinates (E := E)).toContinuousLinearMap)

private theorem clockLinearIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    (L : BolzaClockState E →L[ℝ] V) {l r : ℝ}
    (hl : l ∈ Icc (q.startTime : ℝ) q.endTime) (hr : r ∈ Icc (q.startTime : ℝ) q.endTime)
    (hlr : l ≤ r) :
    L (q.path r) - L (q.path l) = ∫ s in Ioc l r, L (q.velocity s) := by
  have hi := q.velocity_integrable.mono_set (Ioc_subset_Icc_self.trans
    (Icc_subset_Icc hl.1 hr.2))
  rw [← map_sub, q.integral_law l hl r hr hlr, ← L.integral_comp_comm hi]
  rfl

/-- At every time of a clock trajectory the duration is its initial
duration. -/
theorem clockDuration_constant (s : ℝ) (hs : s ∈ Icc (q.startTime : ℝ) q.endTime) :
    (q.path s).snd = (q.path q.startTime).snd := by
  have hi := q.clockLinearIntegral (clockDurationMap (E := E))
    (left_mem_Icc.mpr q.time_lt.le) hs hs.1
  have hv (r : ℝ) : clockDurationMap (q.velocity r) = 0 := by
    change (bolzaClockCoordinates (q.velocity r)).2 = 0
    rw [velocity, P.clockAugment_velocity]
  simp only [hv, integral_zero] at hi
  exact sub_eq_zero.mp hi

/-- The physical clock runs at constant positive speed. -/
theorem clockTime_affine (s : ℝ) (hs : s ∈ Icc (q.startTime : ℝ) q.endTime) :
    (q.path s).fst.fst =
      (q.path q.startTime).fst.fst + (q.path q.startTime).snd * (s - q.startTime) := by
  have hi := q.clockLinearIntegral (clockTimeMap (E := E))
    (left_mem_Icc.mpr q.time_lt.le) hs hs.1
  have he : (fun r ↦ clockTimeMap (q.velocity r)) =ᵐ[volume.restrict (Ioc (q.startTime : ℝ) s)]
      (fun _ ↦ (q.path q.startTime).snd) := by
    have hsubset : Ioc (q.startTime : ℝ) s ⊆ Icc (q.startTime : ℝ) q.endTime :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    filter_upwards [q.graph_mem.filter_mono (ae_mono (Measure.restrict_mono hsubset le_rfl)),
      ae_restrict_mem measurableSet_Ioc] with r hG hr
    change (bolzaClockCoordinates (q.velocity r)).1.1 = _
    rw [velocity, P.clockAugment_velocity, ← Finset.sum_mul, hG.2.1, one_mul]
    exact q.clockDuration_constant r (hsubset hr)
  rw [integral_congr_ae he, integral_const, measureReal_restrict_apply_univ,
    measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.1),
    smul_eq_mul] at hi
  change (q.path s).fst.fst - (q.path q.startTime).fst.fst =
    (s - q.startTime) * (q.path q.startTime).snd at hi
  linarith only [hi, mul_comm (s - (q.startTime : ℝ)) (q.path q.startTime).snd]

private theorem inverseTime_affine (a d t : ℝ) :
    (t - a) / d = -(a / d) + d⁻¹ * t := by
  rw [sub_div, div_eq_inv_mul t]
  ring

private theorem left_inverseTime (a d : ℝ) : (a - a) / d = 0 := by simp

private theorem right_inverseTime (a d : ℝ) (hd : d ≠ 0) : (a + d - a) / d = 1 := by
  simp [hd]

private theorem to_inverseTime (a d t : ℝ) (hd : d ≠ 0) :
    a + d * ((t - a) / d) = t := by
  rw [mul_comm d, div_mul_cancel₀ _ hd]
  ring

private theorem intervalIntegrable_comp_inverseTime {V : Type*} [NormedAddCommGroup V]
    {a d : ℝ} (hd : 0 < d) {f : ℝ → V} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun t ↦ f ((t - a) / d)) volume a (a + d) := by
  simp_rw [inverseTime_affine]
  refine intervalIntegrable_comp_affine (inv_ne_zero hd.ne') ?_
  rw [← inverseTime_affine, ← inverseTime_affine, left_inverseTime, right_inverseTime a d hd.ne']
  exact hf

private theorem ae_comp_inverseTime {a d : ℝ} (hd : 0 < d) {f : ℝ → Prop}
    (hf : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), f s) :
    ∀ᵐ t ∂volume.restrict (Icc a (a + d)), f ((t - a) / d) := by
  simp_rw [inverseTime_affine]
  refine ae_affineTime_restrict (inv_pos.mpr hd) ?_
  rw [← inverseTime_affine, ← inverseTime_affine, left_inverseTime, right_inverseTime a d hd.ne']
  exact hf

set_option maxHeartbeats 900000 in
-- The inverse clock change preserves the admissibility and exact objective.
/-- A unit-horizon augmented pair represents an actual physical pair.
The projected duration, trajectory, law, and objective are exact. -/
theorem exists_clockProject (hzero : (q.startTime : ℝ) = 0)
    (hone : (q.endTime : ℝ) = 1) :
    ∃ r : FiniteRelaxedAdmissiblePair N P,
      (r.startTime : ℝ) = (q.path q.startTime).fst.fst ∧
      (r.endTime : ℝ) = (q.path q.endTime).fst.fst ∧ r.objective = q.objective := by
  let a := (q.path q.startTime).fst.fst
  let d := (q.path q.startTime).snd
  let b := a + d
  let θ (s : ℝ) := a + d * s
  let φ (t : ℝ) := (t - a) / d
  let I := Icc (0 : ℝ) 1
  let J := Icc a b
  let x (t : ℝ) := (q.path (φ t)).fst.snd
  let u (t : ℝ) := q.control (φ t)
  let v (t : ℝ) := finiteRelaxedVelocity N P.dynamics (t, x t, u t)
  let c (t : ℝ) := finiteRelaxedRunningCost N P.runningCost (t, x t, u t)
  have hd : 0 < d := (q.state_mem _ (left_mem_Icc.mpr q.time_lt.le)).1
  have hab : a < b := lt_add_of_pos_right _ hd
  have hf (t : ℝ) : θ (φ t) = t := to_inverseTime a d t hd.ne'
  have hg (s : ℝ) : φ (θ s) = s := by
    change (a + d * s - a) / d = s
    rw [add_sub_cancel_left, mul_comm d, mul_div_cancel_right₀ _ hd.ne']
  have hφ (t : ℝ) (ht : t ∈ J) : φ t ∈ I := by
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_one hd).mpr (by linarith [ht.2])⟩
  have hθ (s : ℝ) (hs : s ∈ I) : θ s ∈ J := by
    refine ⟨le_add_of_nonneg_right (mul_nonneg hd.le hs.1), ?_⟩
    dsimp [θ, b]
    linarith only [mul_le_of_le_one_right hd.le hs.2]
  have hdur (s : ℝ) (hs : s ∈ I) : (q.path s).snd = d :=
    q.clockDuration_constant s (by simpa only [hzero, hone] using hs)
  have hclk (s : ℝ) (hs : s ∈ I) : (q.path s).fst.fst = θ s := by
    have hh := q.clockTime_affine s (by simpa only [hzero, hone] using hs)
    simpa only [θ, a, d, hzero, sub_zero] using hh
  have hb : (q.path q.endTime).fst.fst = b := by
    have hh := q.clockTime_affine q.endTime (right_mem_Icc.mpr q.time_lt.le)
    simpa only [b, a, d, hzero, hone, sub_zero, mul_one] using hh
  have h0 : φ a = 0 := left_inverseTime a d
  have h1 : φ b = 1 := right_inverseTime a d hd.ne'
  have hv (s : ℝ) (hs : s ∈ I) : clockStateMap (q.velocity s) = d • v (θ s) := by
    change (bolzaClockCoordinates (q.velocity s)).1.2 = _
    rw [velocity, P.clockAugment_velocity]
    simp only [hdur s hs, hclk s hs, v, u, x, hg]
  have hc (s : ℝ) (hs : s ∈ I) : q.cost s = d * c (θ s) := by
    rw [cost, P.clockAugment_cost]
    simp only [hdur s hs, hclk s hs, c, u, x, hg]
  have hGraphs : ∀ᵐ s ∂volume.restrict I,
       (s, q.path s, q.control s) ∈ finiteRelaxedControlGraph N P.clockAugment.controlGraph := by
    simpa only [I, hzero, hone] using q.graph_mem
  have hV : IntegrableOn v J := by
    have hi : IntegrableOn (fun s ↦ clockStateMap (q.velocity s)) I := by
      apply (clockStateMap (E := E)).integrable_comp
      change IntegrableOn q.velocity (Icc (0 : ℝ) 1)
      rw [← hzero, ← hone]
      exact q.velocity_integrable
    have hν := intervalIntegrable_comp_inverseTime (a := a) hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hi)
    have hv' : IntegrableOn (fun t ↦ clockStateMap (q.velocity (φ t))) J :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1 hν
    have he : (fun t ↦ d⁻¹ • clockStateMap (q.velocity (φ t))) =ᵐ[volume.restrict J] v := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc (a := a) (b := b))] with t ht
      rw [hv _ (hφ t ht), hf, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    exact (Integrable.smul _ hv').congr he
  have hC : IntegrableOn c J := by
    have hi : IntegrableOn q.cost I := by
      change IntegrableOn q.cost (Icc (0 : ℝ) 1)
      rw [← hzero, ← hone]
      exact q.cost_integrable
    have hν := intervalIntegrable_comp_inverseTime (a := a) hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hi)
    have hc' : IntegrableOn (fun t ↦ q.cost (φ t)) J :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1 hν
    have he : (fun t ↦ d⁻¹ * q.cost (φ t)) =ᵐ[volume.restrict J] c := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc (a := a) (b := b))] with t ht
      rw [hc _ (hφ t ht), hf, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    exact (hc'.const_mul _).congr he
  have hterm : (a, (q.path q.startTime).fst.snd, b, (q.path q.endTime).fst.snd) ∈ P.boundary ∧
      a ∈ Icc P.a P.b ∧ b ∈ Icc P.a P.b := by
    have hh := q.boundary_mem
    change ((q.path q.startTime).fst.fst, (q.path q.startTime).fst.snd,
      (q.path q.endTime).fst.fst, (q.path q.endTime).fst.snd) ∈ P.boundary at hh
    have haI : a ∈ Icc P.a P.b := (q.state_mem _ (left_mem_Icc.mpr q.time_lt.le)).2.2
    have hbI : (q.path q.endTime).fst.fst ∈ Icc P.a P.b :=
      (q.state_mem _ (right_mem_Icc.mpr q.time_lt.le)).2.2
    exact ⟨hb ▸ hh, haI, hb ▸ hbI⟩
  have hφc : Continuous φ := (continuous_id.sub continuous_const).div_const _
  let r : FiniteRelaxedAdmissiblePair N P :=
    { startTime := ⟨a, hterm.2.1⟩
      endTime := ⟨b, hterm.2.2⟩
      time_lt := hab
      path := x
      control := u
      measurable_control := q.measurable_control.comp hφc.measurable
      continuous_path := by
        have hq : ContinuousOn q.path I := by
          simpa only [I, hzero, hone] using q.continuous_path
        exact (clockStateMap (E := E)).continuous.comp_continuousOn
          (hq.comp hφc.continuousOn fun t ht ↦ hφ t ht)
      state_mem := by
        intro t ht
        have h := q.state_mem (φ t) (by simpa only [hzero, hone] using hφ t ht)
        have h₁ := h.2.1
        change ((q.path (φ t)).fst.fst, x t) ∈ P.stateDomain at h₁
        rwa [hclk (φ t) (hφ t ht), hf] at h₁
      graph_mem := by
        filter_upwards [ae_comp_inverseTime (a := a) hd hGraphs,
          ae_restrict_mem (measurableSet_Icc (a := a) (b := b))] with t ht hI
        refine ⟨ht.1, ht.2.1, fun i ↦ ?_⟩
        have hh := ht.2.2 i
        change ((q.path (φ t)).fst.fst, x t, (u t).2 i) ∈ P.controlGraph at hh
        rwa [hclk _ (hφ t hI), hf] at hh
      velocity_integrable := hV
      cost_integrable := hC
      integral_law := by
        intro l hl k hk hlk
        have hφlk : φ l ≤ φ k := div_le_div_of_nonneg_right (sub_le_sub_right hlk _) hd.le
        have he := q.clockLinearIntegral (clockStateMap (E := E))
          (by simpa only [hzero, hone] using hφ l hl)
          (by simpa only [hzero, hone] using hφ k hk) hφlk
        change x k - x l = ∫ s in Ioc (φ l) (φ k), clockStateMap (q.velocity s) at he
        rw [he]
        have heq : ∀ s ∈ Ioc (φ l) (φ k), clockStateMap (q.velocity s) = d • v (θ s) :=
          fun s hs ↦ hv s ⟨(hφ l hl).1.trans hs.1.le, hs.2.trans (hφ k hk).2⟩
        rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_smul,
          integral_Ioc_comp_affine hd hφlk]
        change (∫ t in Ioc (θ (φ l)) (θ (φ k)), v t) = _
        rw [hf, hf]
      boundary_mem := by
        change (a, x a, b, x b) ∈ P.boundary
        simpa only [x, h0, h1, hzero, hone] using hterm.1 }
  refine ⟨r, rfl, hb.symm, ?_⟩
  change P.terminalCost (a, x a, b, x b) + (∫ t in J, c t) =
    P.terminalCost (a, (q.path q.startTime).fst.snd, (q.path q.endTime).fst.fst,
      (q.path q.endTime).fst.snd) + ∫ s in Icc (q.startTime : ℝ) q.endTime, q.cost s
  rw [hb]
  congr 1
  · simp only [x, h0, h1, hzero, hone]
  · simp only [J, hzero, hone]
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    have heq : ∀ s ∈ Ioc (0 : ℝ) 1, q.cost s = d * c (θ s) :=
      fun s hs ↦ hc s (Ioc_subset_Icc_self hs)
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    change _ = ∫ s in Ioc (0 : ℝ) 1, d • c (a + d * s)
    rw [integral_smul, integral_Ioc_comp_affine hd zero_le_one]
    simp [b]

/-- Every variable-horizon minimum induces a minimum among actual unit-time
clock trajectories with the same permitted atom count. -/
theorem clockLift_optimal
    (hopt : ∀ r : FiniteRelaxedAdmissiblePair N P, p.objective ≤ r.objective)
    (q : FiniteRelaxedAdmissiblePair N P.clockAugment)
    (ha : q.startTime = p.clockLift.startTime) (hb : q.endTime = p.clockLift.endTime) :
    p.clockLift.objective ≤ q.objective := by
  obtain ⟨r, _, _, hr⟩ := q.exists_clockProject (congrArg Subtype.val ha) (congrArg Subtype.val hb)
  rw [p.clockLift_objective, ← hr]
  exact hopt r

end FiniteRelaxedAdmissiblePair

end OptimalControl

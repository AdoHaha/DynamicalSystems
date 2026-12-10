/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.UnboundedVariableTimePMP
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! A variable-time Bolza optimum with an unbounded actual nominal control. -/

open OptimalControl Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Interval

namespace UnboundedVariableTimeRegression

private abbrev Clock := BolzaClockState ℝ
private abbrev Y := BolzaMayerState Clock
private noncomputable abbrev N := Module.finrank ℝ (Clock × ℝ) + 1
private abbrev Z := (ℝ × ℝ) × (ℝ × ℝ)
private abbrev M := WithLp 2 (ℝ × ℝ)

private noncomputable def fixture : FiniteRelaxedBolzaData ℝ ℝ where
  a := 0
  b := 4
  time_order := by norm_num
  stateDomain := univ
  controlGraph := univ
  dynamics := fun _ ↦ 0
  runningCost := fun z ↦ z.1 - 3
  boundary := {z | z.1 = 1 ∧ z.2.1 = 0}
  terminalCost := fun _ ↦ 0

private def first : Fin N := ⟨0, Nat.succ_pos _⟩
private noncomputable def atom (t : ℝ) : ℝ := |t - 2|⁻¹
private noncomputable def control (t : ℝ) : FiniteRelaxedControl N ℝ :=
  (fun i ↦ if i = first then 1 else 0, fun _ ↦ atom t)

private theorem atom_measurable : Measurable atom :=
  ((continuous_id.sub continuous_const).abs.measurable).inv

private theorem control_sum (t : ℝ) : ∑ i, (control t).1 i = 1 := by
  classical
  rw [Finset.sum_eq_single first]
  · simp [control]
  · intro j _ hj
    simp [control, hj]
  · simp

private theorem control_nonneg (t : ℝ) (i : Fin N) : 0 ≤ (control t).1 i := by
  change 0 ≤ if i = first then (1 : ℝ) else 0
  split <;> norm_num

private theorem cost_eq (t x : ℝ) (u : FiniteRelaxedControl N ℝ) (hu : ∑ i, u.1 i = 1) :
    finiteRelaxedRunningCost N fixture.runningCost (t, x, u) = t - 3 := by
  change (∑ i, u.1 i * (t - 3)) = t - 3
  rw [← Finset.sum_mul, hu, one_mul]

private noncomputable def ref : FiniteRelaxedAdmissiblePair N fixture where
  startTime := ⟨1, by norm_num [fixture]⟩
  endTime := ⟨3, by norm_num [fixture]⟩
  time_lt := by norm_num
  path := fun _ ↦ 0
  control := control
  measurable_control := measurable_const.prodMk
    (Measurable.of_eval fun _ ↦ atom_measurable)
  continuous_path := continuousOn_const
  state_mem := fun _ _ ↦ trivial
  graph_mem := Eventually.of_forall fun t ↦
    ⟨control_nonneg t, control_sum t, fun _ ↦ trivial⟩
  velocity_integrable := by simp [finiteRelaxedVelocity, fixture]
  cost_integrable := by
    simp_rw [cost_eq _ _ _ (control_sum _)]
    exact (continuous_id.sub continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  integral_law := by simp [finiteRelaxedVelocity, fixture]
  boundary_mem := ⟨rfl, rfl⟩

private theorem objective_eq (q : FiniteRelaxedAdmissiblePair N fixture) :
    q.objective = ((q.endTime : ℝ) - 3) ^ 2 / 2 - 2 := by
  have ha : (q.startTime : ℝ) = 1 := q.boundary_mem.1
  have hc : q.cost =ᵐ[volume.restrict (Icc (q.startTime : ℝ) q.endTime)] fun t ↦ t - 3 :=
    q.graph_mem.mono fun t ht ↦ cost_eq t _ _ ht.2.1
  unfold FiniteRelaxedAdmissiblePair.objective
  change 0 + (∫ t in Icc (q.startTime : ℝ) q.endTime, q.cost t) = _
  rw [zero_add, integral_congr_ae hc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le q.time_lt.le, ha]
  have hDeriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s - 3) ^ 2 / 2) (t - 3) t := by
    convert (((hasDerivAt_id t).sub_const (3 : ℝ)).pow 2).div_const 2 using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (1 : ℝ)) (b := (q.endTime : ℝ))
    (f := fun t : ℝ ↦ (t - 3) ^ 2 / 2) (f' := fun t ↦ t - 3)
    (fun t _ ↦ hDeriv t) ((continuous_id.sub continuous_const).intervalIntegrable _ _)
  rw [h]
  norm_num

private theorem optimal (q : FiniteRelaxedAdmissiblePair N fixture) : ref.objective ≤ q.objective := by
  rw [objective_eq, objective_eq]
  change ((3 : ℝ) - 3) ^ 2 / 2 - 2 ≤ _
  nlinarith [sq_nonneg ((q.endTime : ℝ) - 3)]

/-- The selected control is unbounded on the actual physical horizon. -/
theorem reference_unbounded (C : ℝ) :
    ∃ t ∈ Icc (1 : ℝ) 3, C < |(ref.control t).2 first| := by
  let d := |C| + 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : 1 ≤ d := by dsimp [d]; linarith [abs_nonneg C]
  refine ⟨2 + d⁻¹, ⟨by linarith [inv_nonneg.mpr hd.le], ?_⟩, ?_⟩
  · linarith [(inv_le_one₀ hd).mpr hd₁]
  · change C < |(|2 + d⁻¹ - 2|⁻¹)|
    rw [add_sub_cancel_left, abs_of_nonneg (inv_nonneg.mpr hd.le), inv_inv, abs_of_nonneg hd.le]
    dsimp [d]
    linarith [le_abs_self C]

/-- Every normalized clock comparison has cost at least that of the lifted
pointwise-unbounded reference. The normalized endpoints are exact. -/
theorem clockLift_retains_actual_minimum :
    (ref.clockLift.startTime : ℝ) = 0 ∧ (ref.clockLift.endTime : ℝ) = 1 ∧
    ref.clockLift.objective = -2 ∧
    ∀ q : FiniteRelaxedAdmissiblePair N fixture.clockAugment,
      q.startTime = ref.clockLift.startTime → q.endTime = ref.clockLift.endTime →
      ref.clockLift.objective ≤ q.objective := by
  refine ⟨rfl, rfl, ?_, ref.clockLift_optimal optimal⟩
  rw [ref.clockLift_objective, objective_eq]
  change ((3 : ℝ) - 3) ^ 2 / 2 - 2 = -2
  norm_num

#print axioms reference_unbounded
#print axioms clockLift_retains_actual_minimum

private noncomputable def tm : Clock →L[ℝ] ℝ :=
  (fst ℝ ℝ ℝ).comp ((fst ℝ (ℝ × ℝ) ℝ).comp bolzaClockCoordinates.toContinuousLinearMap)

private noncomputable def dur : Clock →L[ℝ] ℝ :=
  (snd ℝ (ℝ × ℝ) ℝ).comp bolzaClockCoordinates.toContinuousLinearMap

private noncomputable def onlyTime : ℝ →L[ℝ] Clock :=
  bolzaClockPhysicalLift.comp (inl ℝ ℝ ℝ)

private noncomputable def liftPair : (Clock × ℝ) ≃L[ℝ] Y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Clock ℝ).symm

private noncomputable def field (z : Clock) : Y :=
  liftPair (onlyTime (dur z), dur z * (tm z - 3))

private noncomputable def D (z : Clock) : Clock →L[ℝ] Y :=
  liftPair.toContinuousLinearMap.comp
    ((onlyTime.comp dur).prod (dur z • tm + (tm z - 3) • dur))

private theorem field_eq (s : ℝ) (z : Clock) (u : ℝ) :
    fixture.clockAugment.bolzaStateField (s, z, u) = field z := by
  change WithLp.toLp 2 (bolzaClockCoordinates.symm
    ((z.snd, z.snd • (0 : ℝ)), 0), z.snd * (z.fst.fst - 3)) = _
  rw [smul_zero]
  rfl

private theorem field_continuous : Continuous field :=
  liftPair.continuous.comp ((onlyTime.continuous.comp dur.continuous).prodMk
    (dur.continuous.mul (tm.continuous.sub continuous_const)))

private theorem D_continuous : Continuous D := by
  let J : ((Clock →L[ℝ] Clock) × (Clock →L[ℝ] ℝ)) ≃L[ℝ] (Clock →L[ℝ] Clock × ℝ) :=
    ContinuousLinearMap.prodL ℝ
  exact (J.continuous.comp
    (continuous_const.prodMk ((dur.continuous.smul continuous_const).add
      ((tm.continuous.sub continuous_const).smul continuous_const)))).const_clm_comp _

private theorem hasFDerivAt_field (z : Clock) : HasFDerivAt field (D z) z :=
  liftPair.toContinuousLinearMap.hasFDerivAt.comp z
    ((onlyTime.comp dur).hasFDerivAt.prodMk
      (dur.hasFDerivAt.mul (tm.hasFDerivAt.sub_const (3 : ℝ))))

private noncomputable def G : Z →L[ℝ] M :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp (fst ℝ _ _)

private theorem G_surjective : Function.Surjective G := by
  intro y
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  exact ⟨(e y, 0), e.symm_apply_apply y⟩

private theorem nominal_clockCoordinates (s : ℝ) :
    bolzaClockCoordinates (ref.clockLift.path s) = ((1 + 2 * s, 0), 2) := by
  rw [ref.clockLift_coordinates]
  norm_num [FiniteRelaxedAdmissiblePair.duration, ref]

private theorem uniform_tube_and_bounds :
    ∃ (R δ C : ℝ), 0 < δ ∧ 0 < C ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.ball (ref.clockLift.path s) δ,
        (s, z) ∈ fixture.clockAugment.stateDomain ∧ z ∈ Metric.ball 0 R) ∧
      (∀ z ∈ Metric.ball (0 : Clock) R, ‖field z‖ ≤ C ∧ ‖D z‖ ≤ C) := by
  let V : Set Clock := {z | 0 < dur z} ∩ tm ⁻¹' Ioo 0 4
  let T := ref.clockLift.path '' Icc (0 : ℝ) 1
  have ht : IsCompact T := isCompact_Icc.image_of_continuousOn ref.clockLift.continuous_path
  obtain ⟨R, hR⟩ := ht.isBounded.subset_ball (0 : Clock)
  have hopen : IsOpen (V ∩ Metric.ball 0 R) :=
    ((isOpen_lt continuous_const dur.continuous).inter
      (isOpen_Ioo.preimage tm.continuous)).inter Metric.isOpen_ball
  have hTV : T ⊆ V ∩ Metric.ball 0 R := by
    rintro z ⟨s, hs, rfl⟩
    refine ⟨?_, hR (mem_image_of_mem _ hs)⟩
    change 0 < (bolzaClockCoordinates (ref.clockLift.path s)).2 ∧
      (bolzaClockCoordinates (ref.clockLift.path s)).1.1 ∈ Ioo (0 : ℝ) 4
    rw [nominal_clockCoordinates]
    exact ⟨by norm_num, by constructor <;> linarith [hs.1, hs.2]⟩
  obtain ⟨δ, hδ, hthick⟩ := ht.exists_cthickening_subset_open hopen hTV
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : Clock) R).exists_bound_of_continuousOn
    (field_continuous.prodMk D_continuous).continuousOn
  refine ⟨R, δ, max 1 C₀, hδ, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · intro s hs z hz
    have hz' := hthick (Metric.closedBall_subset_cthickening
      (mem_image_of_mem ref.clockLift.path hs) δ (Metric.ball_subset_closedBall hz))
    exact ⟨⟨hz'.1.1, trivial, Ioo_subset_Icc_self hz'.1.2⟩, hz'.2⟩
  · intro z hz
    have h := hC₀ z (Metric.ball_subset_closedBall hz)
    change ‖(field z, D z)‖ ≤ C₀ at h
    rw [Prod.norm_def] at h
    exact ⟨(le_max_left _ _).trans (h.trans (le_max_right _ _)),
      (le_max_right _ _).trans (h.trans (le_max_right _ _))⟩

/-- The nonunit variable-time optimum has the full normalized-clock PMP for
a genuinely unbounded nominal law. -/
theorem actual_unbounded_time_optimum_has_PMP :
    let Dnom (s : ℝ) := ∑ i, (ref.clockLift.control s).1 i •
      D (ref.clockLift.path (projIcc 0 1 zero_le_one s))
    let A (s : ℝ) := (WithLp.fstL (p := 2) ℝ Clock ℝ).comp (Dnom s)
    let Lx (s : ℝ) := (WithLp.sndL (p := 2) ℝ Clock ℝ).comp (Dnom s)
    ∃ (c : ℝ) (q : ℝ → Clock →L[ℝ] ℝ),
      c < 0 ∧ q 1 = 0 ∧
      IsFiniteRelaxedBolzaMaximumPrinciple ref.clockLift (fun _ ↦ univ) A Lx 0
        (G.comp bolzaClockEndpoints) c q := by
  intro Dnom A Lx
  obtain ⟨R, δ, C, hδ, hC, hTube, hBound⟩ := uniform_tube_and_bounds
  have hI : IntegrableOn (fun _ : ℝ ↦ C) (Icc 0 1) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hAe : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun _ ↦ C) :=
    Eventually.of_forall fun _ ↦ hC.le
  let S : ℝ × Clock × ℝ → Clock →L[ℝ] Y := fun z ↦ D z.2.1
  have hSmooth : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), ∀ u ∈ (univ : Set ℝ),
      ContinuousOn (fun z ↦ S (s, z, u)) (Metric.ball (0 : Clock) R) ∧
      ∀ z ∈ Metric.ball (0 : Clock) R, HasFDerivAt
        (fun y ↦ fixture.clockAugment.bolzaStateField (s, y, u)) (S (s, z, u)) z :=
    Eventually.of_forall fun s u _ ↦ ⟨D_continuous.continuousOn, fun z _ ↦ by
      simp_rw [field_eq]
      exact hasFDerivAt_field z⟩
  let K : NNReal := ⟨C, hC.le⟩
  have hLip (s : ℝ) (u : ℝ) : LipschitzOnWith K
      (fun z ↦ fixture.clockAugment.bolzaStateField (s, z, u)) (Metric.ball 0 R) := by
    simp_rw [field_eq]
    exact (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z _ ↦ (hasFDerivAt_field z).hasFDerivWithinAt)
      (fun z hz ↦ (hBound z hz).2)
  obtain ⟨c, q, hp, _, hDuration, htan⟩ :=
    exists_unboundedVariableTimePMP_of_bolzaMinimum ref optimal
      (Ω := univ) (fun _ _ _ ↦ Iff.rfl) measurable_const
      (measurable_fst.sub measurable_const) Metric.isOpen_ball Metric.isBounded_ball δ hδ hTube
      S (D_continuous.measurable.comp measurable_snd.fst) hSmooth
      (r := fun n ↦ (n : ℝ)) tendsto_natCast_atTop_atTop
      (fallback := fun _ _ ↦ 0) (fun _ ↦ measurable_const)
      (fun _ ↦ Eventually.of_forall fun _ ↦ ⟨trivial, by simp⟩)
      (fun _ ↦ ⟨fun _ ↦ C, hI, hAe, Eventually.of_forall fun s z hz u _ _ ↦ by
        rw [field_eq]
        exact hBound z hz⟩)
      hI hAe (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs u _
        rw [field_eq]
        exact (hBound _ ((hTube s hs _ (Metric.mem_ball_self hδ)).2)).1)
      (Λ := fun _ ↦ K) hI (Eventually.of_forall fun s i ↦ hLip s _)
      G 0 G G_surjective
      (fun z hz ↦ by
        have h := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.injective hz
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
      contDiffAt_const G.contDiff.contDiffAt (hasFDerivAt_const _ _) G.hasFDerivAt
  have hphys (z : ℝ × ℝ) : q 1 (bolzaClockPhysicalLift z) = 0 := by
    have h := htan (0, z) rfl
    simpa only [map_zero, zero_sub, zero_apply, mul_zero, neg_eq_zero] using h
  have hq : q 1 = 0 := by
    ext z
    let e := bolzaClockCoordinates (E := ℝ)
    have hsplit : z = bolzaClockPhysicalLift (e z).1 + bolzaClockDurationLift (e z).2 := by
      change z = e.symm ((e z).1, 0) + e.symm (0, (e z).2)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact (e.symm_apply_apply z).symm
    have hd (w : ℝ) : q 1 (bolzaClockDurationLift w) = 0 := by
      calc
        q 1 (bolzaClockDurationLift w) = q 1 (bolzaClockDurationLift (w • 1)) := by
          rw [smul_eq_mul, mul_one]
        _ = 0 := by rw [map_smul, map_smul, hDuration, smul_zero]
    rw [hsplit, map_add, hphys, hd]
    simp
  have hp' : IsFiniteRelaxedBolzaMaximumPrinciple ref.clockLift (fun _ ↦ univ) A Lx
      0 (G.comp bolzaClockEndpoints) c q := by simpa only [zero_comp] using hp
  have hc : c ≠ 0 :=
    (hp'.nontrivial 1 (right_mem_Icc.mpr zero_le_one)).resolve_right (by simp [hq])
  exact ⟨c, q, lt_of_le_of_ne hp'.cost_nonpos hc, hq, hp'⟩

#print axioms actual_unbounded_time_optimum_has_PMP
#print axioms exists_unboundedVariableTimePMP_of_bolzaMinimum

end UnboundedVariableTimeRegression

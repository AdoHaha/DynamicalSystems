/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.BookFrozenBolzaPMP
import DynamicalSystems.OptimalControl.ContinuousTime.VariableGraphHamiltonian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Filter MeasureTheory ContinuousLinearMap OptimalControl
open scoped ContDiff NNReal Topology

namespace VariableGraphHamiltonianRegression

private abbrev Y := BolzaMayerState ℝ
private noncomputable abbrev N := Module.finrank ℝ (ℝ × ℝ) + 1
private abbrev Dual := ℝ →L[ℝ] ℝ

private def Ω (t : ℝ) : Set ℝ := Ioi (t - 1)

private noncomputable def penalty (z : ℝ × ℝ) : ℝ := if z.2 = z.1 then 0 else 1

private theorem penalty_measurable : Measurable penalty :=
  measurable_const.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const

private theorem penalty_nonneg (z : ℝ × ℝ) : 0 ≤ penalty z := by
  by_cases h : z.2 = z.1 <;> simp [penalty, h]

private theorem penalty_le_one (z : ℝ × ℝ) : penalty z ≤ 1 := by
  by_cases h : z.2 = z.1 <;> simp [penalty, h]

private noncomputable def φ (x : ℝ) : ℝ := x ^ 2 * (1 + Real.sin x⁻¹)
private noncomputable def φ' (x : ℝ) : ℝ :=
  if x = 0 then 0 else 2 * x * (1 + Real.sin x⁻¹) - Real.cos x⁻¹

private theorem hφnonneg (x : ℝ) : 0 ≤ φ x :=
  mul_nonneg (sq_nonneg _) (by linarith [Real.neg_one_le_sin x⁻¹])

private theorem hφbound (x : ℝ) : φ x ≤ 2 * x ^ 2 := by
  unfold φ
  nlinarith only [mul_le_mul_of_nonneg_left (Real.sin_le_one x⁻¹) (sq_nonneg x)]

private theorem hφzero : φ 0 = 0 := by simp [φ]

private theorem φ_hasDerivAt (x : ℝ) : HasDerivAt φ (φ' x) x := by
  by_cases hx : x = 0
  · subst x
    rw [show φ' 0 = 0 by simp [φ'], hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, hφzero, sub_zero, smul_eq_mul]
    have ht : Tendsto (fun u : ℝ ↦ 2 * ‖u‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      exact (by simpa only [norm_zero, mul_zero] using
        (continuous_norm.continuousAt (x := (0 : ℝ))).tendsto.const_mul 2 :
          Tendsto (fun u : ℝ ↦ 2 * ‖u‖) (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
    apply squeeze_zero_norm' _ ht
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    have hp : 0 ≤ 1 + Real.sin u⁻¹ := by linarith [Real.neg_one_le_sin u⁻¹]
    rw [show u⁻¹ * φ u = u * (1 + Real.sin u⁻¹) by unfold φ; field_simp,
      norm_mul, Real.norm_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.sin_le_one u⁻¹]) (norm_nonneg u)).trans_eq
      (mul_comm _ _)
  · have hs : HasDerivAt (fun y : ℝ ↦ Real.sin y⁻¹) (Real.cos x⁻¹ * (-(x ^ 2)⁻¹)) x :=
      (Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx)
    have h := ((hasDerivAt_id x).pow 2).mul (hs.const_add 1)
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
    have he : x ^ 2 * (Real.cos x⁻¹ * (-(x ^ 2)⁻¹)) = -Real.cos x⁻¹ := by
      field_simp
    change HasDerivAt φ (2 * x * (1 + Real.sin x⁻¹) +
      x ^ 2 * (Real.cos x⁻¹ * (-(x ^ 2)⁻¹))) x at h
    rw [he] at h
    simpa only [φ', ite_eq_right hx, sub_eq_add_neg] using h

private theorem measurable_φ : Measurable φ :=
  (measurable_id.pow_const 2).mul (measurable_const.add (Real.continuous_sin.measurable.comp
    measurable_inv))

private theorem measurable_φ' : Measurable φ' := by
  apply measurable_const.ite (measurableSet_singleton 0)
  exact ((measurable_id.const_mul 2).mul (measurable_const.add
    (Real.continuous_sin.measurable.comp measurable_inv))).sub
    (Real.continuous_cos.measurable.comp measurable_inv)

private theorem φ'_bound {x : ℝ} (hx : |x| ≤ 1) : |φ' x| ≤ 5 := by
  by_cases hz : x = 0
  · simp [φ', hz]
  rw [φ', ite_eq_right hz]
  refine (abs_sub _ _).trans ?_
  have hl : 0 ≤ 1 + Real.sin x⁻¹ := by linarith [Real.neg_one_le_sin x⁻¹]
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hl]
  have hbound : 2 * |x| * (1 + Real.sin x⁻¹) ≤ 4 := calc
    2 * |x| * (1 + Real.sin x⁻¹) ≤ 2 * |x| * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.sin_le_one x⁻¹]) (by positivity)
    _ ≤ 4 := by linarith
  exact (add_le_add hbound (Real.abs_cos_le_one x⁻¹)).trans_eq (by norm_num)

private theorem φ_not_C1 : ¬ ContDiffAt ℝ 1 φ 0 := by
  intro h
  have hD : ContinuousAt (deriv φ) 0 := by
    have he : (fun x : ℝ ↦ fderiv ℝ φ x (1 : ℝ)) = deriv φ :=
      funext fun _ ↦ fderiv_apply_one_eq_deriv
    rw [← he]
    exact (h.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  let u (n : ℕ) := ((n + 1 : ℕ) * (2 * Real.pi))⁻¹
  have hu : Tendsto u atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const
        (by positivity : 0 < 2 * Real.pi)
  have huv (n : ℕ) : deriv φ (u n) = 2 * u n - 1 := by
    rw [(φ_hasDerivAt (u n)).deriv]
    have hpos : 0 < u n := by dsimp [u]; positivity
    have hsin : Real.sin ((n + 1 : ℕ) * (2 * Real.pi)) = 0 := by
      have he : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [he, Real.sin_nat_mul_pi]
    simp only [φ', ite_eq_right hpos.ne', show (u n)⁻¹ = _ from inv_inv _, hsin,
      Real.cos_nat_mul_two_pi, add_zero, mul_one]
  have hlimit₀ : Tendsto (fun n ↦ deriv φ (u n)) atTop (𝓝 0) := by
    have he : deriv φ 0 = 0 := by rw [(φ_hasDerivAt 0).deriv]; simp [φ']
    exact he ▸ hD.tendsto.comp hu
  have hlimit₁ : Tendsto (fun n ↦ deriv φ (u n)) atTop (𝓝 (-1)) := by
    simpa only [← huv, mul_zero, zero_sub] using (hu.const_mul 2).sub_const 1
  have heq := tendsto_nhds_unique hlimit₀ hlimit₁
  norm_num at heq

private noncomputable def problem : FiniteRelaxedBolzaData ℝ ℝ where
  a := 0
  b := 1
  time_order := zero_le_one
  stateDomain := univ
  controlGraph := {z | z.2.2 ∈ Ω z.1}
  dynamics := fun _ ↦ 0
  runningCost := fun z ↦ penalty (z.1, z.2.2) + φ z.2.1
  boundary := {z | z.2.1 = 0}
  terminalCost := fun _ ↦ 0

private def first : Fin N := ⟨0, Nat.succ_pos _⟩

private noncomputable def law (t : ℝ) : FiniteRelaxedControl N ℝ :=
  (fun i ↦ if i = first then 1 else 0, fun _ ↦ t)

private theorem weight_nonneg (t : ℝ) (i : Fin N) : 0 ≤ (law t).1 i := by
  change 0 ≤ if i = first then (1 : ℝ) else 0
  split <;> norm_num

private theorem weight_sum (t : ℝ) : ∑ i, (law t).1 i = 1 := by
  classical
  rw [Finset.sum_eq_single first]
  · simp [law]
  · intro i _ hi
    simp [law, hi]
  · simp

private noncomputable def reference : FiniteRelaxedAdmissiblePair N problem where
  startTime := ⟨0, by simp [problem]⟩
  endTime := ⟨1, by simp [problem]⟩
  time_lt := zero_lt_one
  path := fun _ ↦ 0
  control := law
  measurable_control := measurable_const.prodMk (Measurable.of_eval fun _ ↦ measurable_id)
  continuous_path := continuousOn_const
  state_mem := fun _ _ ↦ mem_univ _
  graph_mem := Eventually.of_forall fun t ↦
    ⟨weight_nonneg t, weight_sum t, fun _ ↦ by change t - 1 < t; linarith⟩
  velocity_integrable := by simp [problem, finiteRelaxedVelocity, IntegrableOn]
  cost_integrable := by simp [problem, finiteRelaxedRunningCost, penalty, law, hφzero, IntegrableOn]
  integral_law := by simp [problem, finiteRelaxedVelocity]
  boundary_mem := rfl

private theorem reference_global_minimum (q : FiniteRelaxedAdmissiblePair N problem) :
    reference.objective ≤ q.objective := by
  have hnonneg : 0 ≤ ∫ t in Icc (q.startTime : ℝ) q.endTime, q.cost t := by
    apply integral_nonneg_of_ae
    filter_upwards [q.graph_mem] with t hw
    change 0 ≤ ∑ i, (q.control t).1 i * (penalty (t, (q.control t).2 i) + φ (q.path t))
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.1 i) (add_nonneg (penalty_nonneg _) (hφnonneg _))
  simpa [FiniteRelaxedAdmissiblePair.objective, FiniteRelaxedAdmissiblePair.cost,
    finiteRelaxedRunningCost, problem, reference, penalty, law, hφzero] using hnonneg

private noncomputable def costInject : ℝ →L[ℝ] Y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp (inr ℝ ℝ ℝ)

private noncomputable def jacobian (z : ℝ × ℝ × ℝ) : ℝ →L[ℝ] Y :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (costInject (φ' z.2.1))

private theorem measurable_jacobian : Measurable jacobian :=
  (smulRightL ℝ ℝ Y (ContinuousLinearMap.id ℝ ℝ)).continuous.measurable.comp
    (costInject.continuous.measurable.comp (measurable_φ'.comp measurable_snd.fst))

private theorem hasFDerivAt_field (t x u : ℝ) :
    HasFDerivAt (fun y ↦ problem.bolzaStateField (t, y, u)) (jacobian (t, x, u)) x := by
  have hd := costInject.hasFDerivAt.comp x ((φ_hasDerivAt x).hasFDerivAt.const_add (penalty (t, u)))
  convert hd using 1
  · funext y
    rfl
  · apply ContinuousLinearMap.ext
    intro v
    change v • costInject (φ' x) = costInject (v • φ' x)
    exact (costInject.map_smul v (φ' x)).symm

private theorem norm_jacobian_le (t x u : ℝ) (hx : |x| ≤ 1) : ‖jacobian (t, x, u)‖ ≤ 5 := by
  rw [jacobian, norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul]
  change ‖WithLp.toLp 2 ((0 : ℝ), φ' x)‖ ≤ 5
  rw [WithLp.norm_toLp_snd, Real.norm_eq_abs]
  exact φ'_bound hx

private theorem field_bound (t x u : ℝ) (hx : |x| ≤ 1) :
    ‖problem.bolzaStateField (t, x, u)‖ ≤ 5 := by
  change ‖WithLp.toLp 2 ((0 : ℝ), penalty (t, u) + φ x)‖ ≤ 5
  rw [WithLp.norm_toLp_snd, Real.norm_of_nonneg (add_nonneg (penalty_nonneg _) (hφnonneg _))]
  have hx₂ : x ^ 2 ≤ 1 := by
    have h := abs_le.mp hx
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith [h.2]) (show 0 ≤ 1+x by linarith [h.1])]
  nlinarith only [penalty_le_one (t, u), hφbound x, hx₂]

private theorem nominal_field_bound (t u : ℝ) :
    ‖problem.bolzaStateField (t, reference.path t, u)‖ ≤ 1 := by
  change ‖WithLp.toLp 2 ((0 : ℝ), penalty (t, u) + φ 0)‖ ≤ 1
  rw [hφzero, add_zero, WithLp.norm_toLp_snd, Real.norm_of_nonneg (penalty_nonneg _)]
  exact penalty_le_one _

/-- The nominal relaxed running cost fails spatial C¹ at the reference state. -/
theorem nominalRunningCost_not_C1 (t : ℝ) :
    ¬ ContDiffAt ℝ 1
      (fun x ↦ finiteRelaxedRunningCost N problem.runningCost (t, x, reference.control t))
      (reference.path t) := by
  have he (x : ℝ) : finiteRelaxedRunningCost N problem.runningCost (t, x, reference.control t) = φ x := by
    change ∑ i : Fin N, (law t).1 i * (penalty (t, t) + φ x) = φ x
    rw [← Finset.sum_mul, weight_sum, one_mul]
    simp [penalty]
  rw [funext he]
  exact φ_not_C1

set_option maxHeartbeats 800000 in
-- Instantiate the cutoff theorem and then localize its physical integrated inequality.
/-- The actual finite-relaxed minimum has a normal pointwise PMP on the
moving, unbounded, nonclosed fibers `u > t - 1`. Its running cost is the
measurable penalty which vanishes at `u = t` and is one elsewhere, plus an
oscillating state cost whose derivative is discontinuous at the nominal state. -/
theorem movingNonclosedMinimum_has_pointwisePMP :
    ∃ (c : ℝ) (costate : ℝ → Dual), c < 0 ∧ costate 1 = 0 ∧
      IsFiniteRelaxedBolzaMaximumPrinciple reference Ω (fun _ ↦ 0) (fun _ ↦ 0)
        0 (fst ℝ ℝ ℝ) c costate ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ∀ i, 0 < (reference.control t).1 i → ∀ u ∈ Ω t,
          problem.maxHamiltonian c (costate t) t (reference.path t) u ≤
            problem.maxHamiltonian c (costate t) t (reference.path t) ((reference.control t).2 i) := by
  have hgraph : ∀ t x u, (t, x, u) ∈ problem.controlGraph ↔ u ∈ Ω t := fun _ _ _ ↦ Iff.rfl
  have hf : Measurable problem.dynamics := measurable_const
  have hc : Measurable problem.runningCost :=
    (penalty_measurable.comp (measurable_fst.prodMk measurable_snd.snd)).add
      (measurable_φ.comp measurable_snd.fst)
  let r (n : ℕ) := (n : ℝ) + 1
  let K := Metric.ball (0 : ℝ) 1
  have hM : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hM5 : IntegrableOn (fun _ : ℝ ↦ (5 : ℝ)) (Icc 0 1) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have habs {x : ℝ} (hx : x ∈ K) : |x| ≤ 1 := by
    have hd := Metric.mem_ball.mp hx
    rw [dist_zero_right, Real.norm_eq_abs] at hd
    exact hd.le
  have hBound : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ∀ u ∈ Ω t, ‖problem.bolzaStateField (t, reference.path t, u)‖ ≤ 1 :=
    Eventually.of_forall fun t u _ ↦ nominal_field_bound t u
  obtain ⟨q, _, _, _, _, hPMP⟩ :=
    exists_integratedBolzaPMP_of_bolzaMinimum_localAtomicBounds_nominal reference
      hgraph (fun z _ _ ↦ reference_global_minimum z)
      (K := K) Metric.isOpen_ball Metric.isBounded_ball 1 zero_lt_one
      (fun _ _ _ hx ↦ ⟨mem_univ _, hx⟩) hf hc
      jacobian measurable_jacobian
      (Eventually.of_forall fun t u _ x _ ↦ hasFDerivAt_field t x u)
      (r := r) (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      (fallback := fun _ _ ↦ 1) (fun _ ↦ measurable_const)
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        refine ⟨?_, ?_⟩
        · change t - 1 < 1
          have htime : t ≤ 1 := ht.2
          linarith
        · simp [r])
      (fun _ ↦ ⟨fun _ ↦ 5, hM5, Eventually.of_forall fun _ ↦ by norm_num,
        Eventually.of_forall fun t x hx u _ _ ↦
          ⟨field_bound t x u (habs hx), norm_jacobian_le t x u (habs hx)⟩⟩)
      hM (Eventually.of_forall fun _ ↦ zero_le_one) hBound
      (Λ := fun _ ↦ 5) hM5
      (Eventually.of_forall fun t i ↦ by
        apply (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
          (fun x _ ↦ (hasFDerivAt_field t x ((reference.control t).2 i)).hasFDerivWithinAt)
        intro x hx
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact norm_jacobian_le t x _ (habs hx))
      (fun z ↦ z.1) 0 (fst ℝ ℝ ℝ) (fun _ _ h ↦ h)
      (fun y ↦ ⟨(y, 0), rfl⟩) ⟨1, zero_lt_one, continuous_fst.continuousOn⟩
      (hasFDerivAt_const _ _) hasFDerivAt_fst
  let p (t : ℝ) := q (projIcc _ _ reference.time_lt.le t)
  let c := -(p reference.startTime).snd
  let costate (t : ℝ) := bolzaMaximizingStateCovector (p t)
  have hsum (t : ℝ) :
      ∑ i : Fin N, (reference.control t).1 i •
        jacobian (t, reference.path
          (projIcc (reference.startTime : ℝ) reference.endTime reference.time_lt.le t),
          (reference.control t).2 i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply ContinuousLinearMap.ext
    intro x
    change (reference.control t).1 i • (jacobian (t, 0, (reference.control t).2 i) x) = 0
    simp [jacobian, φ']
  have hPMP' : IsFiniteRelaxedBolzaMaximumPrinciple reference Ω (fun _ ↦ 0) (fun _ ↦ 0)
      0 (fst ℝ ℝ ℝ) c costate := by
    simpa only [hsum, ContinuousLinearMap.comp_zero, c, costate, p] using hPMP
  have hterminal : costate 1 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have he := hPMP'.transversality ((0 : ℝ), v) rfl
    change costate 0 0 - costate 1 v = -c * (0 : ℝ →L[ℝ] ℝ) v at he
    have he' : -(costate 1 v) = 0 := by
      simpa only [map_zero, zero_sub, zero_apply, mul_zero] using he
    exact neg_eq_zero.mp he'
  have hcnz : c ≠ 0 := (hPMP'.nontrivial 1 (right_mem_Icc.mpr zero_le_one)).resolve_right
    (not_not_intro hterminal)
  have hΩ : AnalyticSet {x : ℝ × ℝ | x.2 ∈ Ω x.1} :=
    (isOpen_lt (continuous_fst.sub continuous_const) continuous_snd).measurableSet.analyticSet
  exact ⟨c, costate, lt_of_le_of_ne hPMP'.cost_nonpos hcnz, hterminal, hPMP',
    hPMP'.ae_atoms_maximize_of_stateField_bound hΩ 0 hgraph hf hc hM hBound⟩

#print axioms nominalRunningCost_not_C1
#print axioms movingNonclosedMinimum_has_pointwisePMP
#print axioms OptimalControl.exists_integratedBolzaPMP_of_bolzaMinimum_localAtomicBounds_nominal
#print axioms OptimalControl.ae_maximizing_atoms_of_integrated_graph
#print axioms DynamicalSystems.MeasurableLift.exists_measurable_selection_analyticGraph

end VariableGraphHamiltonianRegression

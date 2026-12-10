/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CesariVariableTimePMP
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! An actual moving-horizon Cesari minimum at an interior terminal time
with a normal physical-time Pontryagin multiplier. -/

open Set Filter MeasureTheory OptimalControl ContinuousLinearMap
open DynamicalSystems.ClassicalEquiAC DynamicalSystems.MeasurableLift
open scoped ContDiff Interval Topology

namespace DynamicalSystemsTest.CesariVariableTimePMP

private abbrev U := Icc (0 : ℝ) 0
private abbrev StateTime := ℝ × ℝ
private abbrev Endpoints := StateTime × StateTime
private noncomputable abbrev N := Module.finrank ℝ (ℝ × ℝ) + 1

local instance : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
local instance : Nonempty U := ⟨⟨0, le_rfl, le_rfl⟩⟩

private def fixture : FiniteRelaxedBolzaData ℝ U where
  a := -1
  b := 3
  time_order := by norm_num
  stateDomain := univ
  controlGraph := univ
  dynamics := fun _ ↦ 0
  runningCost := fun z ↦ z.1 - 1
  boundary := {z | (z.1, z.2.1) = (0, 0) ∧ z.2.2.1 ∈ Icc (1 / 2) 2}
  terminalCost := fun _ ↦ 0

private noncomputable def controls : FiniteRelaxedControl N U :=
  (fun _ ↦ 1 / 3, fun _ ↦ ⟨0, le_rfl, le_rfl⟩)

private noncomputable def competitor (d : ℝ) (hd : d ∈ Icc (1 / 2 : ℝ) 2) :
    FiniteRelaxedAdmissiblePair N fixture where
  startTime := ⟨0, by norm_num [fixture]⟩
  endTime := ⟨d, le_trans (by norm_num [fixture]) hd.1,
    le_trans hd.2 (by norm_num [fixture])⟩
  time_lt := lt_of_lt_of_le (by norm_num) hd.1
  path := fun _ ↦ 0
  control := fun _ ↦ controls
  measurable_control := measurable_const
  continuous_path := continuousOn_const
  state_mem := fun _ _ ↦ mem_univ _
  graph_mem := Eventually.of_forall fun _ ↦ by
    norm_num [finiteRelaxedControlGraph, fixture, controls, N, Module.finrank_prod]
  velocity_integrable := by simp [finiteRelaxedVelocity, fixture]
  cost_integrable :=
    (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
      (continuous_id.sub continuous_const)).continuousOn.integrableOn_Icc
  integral_law := by simp [finiteRelaxedVelocity, fixture]
  boundary_mem := ⟨rfl, hd⟩

private theorem start_eq_zero (q : FiniteRelaxedAdmissiblePair N fixture) :
    (q.startTime : ℝ) = 0 := congrArg Prod.fst q.boundary_mem.1

private theorem objective_formula (q : FiniteRelaxedAdmissiblePair N fixture) :
    q.objective = ((q.endTime : ℝ) - 1) ^ 2 / 2 - 1 / 2 := by
  have hcost : q.cost =ᵐ[volume.restrict (Icc (q.startTime : ℝ) q.endTime)] fun t ↦ t - 1 := by
    filter_upwards [q.graph_mem] with t ht
    have hsum : ∑ i, (q.control t).1 i = 1 := ht.2.1
    change (∑ i, (q.control t).1 i * (t - 1)) = t - 1
    rw [← Finset.sum_mul, hsum, one_mul]
  have hnonneg : 0 ≤ (q.endTime : ℝ) := start_eq_zero q ▸ q.time_lt.le
  change 0 + (∫ t in Icc (q.startTime : ℝ) q.endTime, q.cost t) = _
  rw [zero_add, integral_congr_ae hcost, start_eq_zero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hnonneg,
    intervalIntegral.integral_sub (f := fun t : ℝ ↦ t) (g := fun _ ↦ 1)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const]
  ring

private noncomputable def times (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

private theorem time_mem (n : ℕ) : times n ∈ Icc (1 / 2 : ℝ) 2 := by
  have h₀ : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h₁ : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  exact ⟨by dsimp [times]; linarith, by dsimp [times]; linarith⟩

private noncomputable def source (n : ℕ) := competitor (times n) (time_mem n)

private theorem source_minimizing : IsRelaxedMinimizingSequence N fixture source := by
  intro q ε hε
  have ht : Tendsto times atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
    simpa [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Continuous (fun t : ℝ ↦ (t - 1) ^ 2 / 2 - 1 / 2) := by fun_prop
  have hlim : Tendsto (fun n ↦ (source n).objective) atTop (𝓝 (-1 / 2)) := by
    simp only [objective_formula]
    convert (hc.continuousAt (x := 1)).tendsto.comp ht using 1
    · rfl
    · norm_num
  have hq : (-1 / 2 : ℝ) ≤ q.objective := by
    rw [objective_formula]
    linarith [sq_nonneg ((q.endTime : ℝ) - 1)]
  exact (hlim.eventually_lt_const (show (-1 / 2 : ℝ) < q.objective + ε by linarith)).mono
    fun _ h ↦ h.le

private theorem end_eq_one_of_optimal (q : FiniteRelaxedAdmissiblePair N fixture)
    (hmin : ∀ w : FiniteRelaxedAdmissiblePair N fixture, q.objective ≤ w.objective) :
    (q.endTime : ℝ) = 1 := by
  have h := hmin (competitor 1 (by norm_num))
  rw [objective_formula, objective_formula] at h
  change ((q.endTime : ℝ) - 1) ^ 2 / 2 - 1 / 2 ≤ (1 - 1) ^ 2 / 2 - 1 / 2 at h
  nlinarith

private def rangeSet : Set StateTime := Icc 0 2 ×ˢ {0}
private def timeWindow : Set (ℝ × ℝ) := Ioo (-1 / 4) (1 / 4) ×ˢ Ioo (1 / 2) 2
private noncomputable def endpoint : Endpoints →L[ℝ] WithLp 2 StateTime :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
    (fst ℝ StateTime StateTime)

private theorem endpoint_eq_zero (e : Endpoints) : endpoint e = 0 ↔ e.1 = 0 := by
  let eLp := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  change eLp e.1 = 0 ↔ e.1 = 0
  rw [← eLp.map_zero, eLp.injective.eq_iff]

private noncomputable def runningD (_ : StateTime) (_ : U) : StateTime →L[ℝ] ℝ := fst ℝ ℝ ℝ

private theorem has_cesari (z : StateTime) :
    HasWeakCesariProperty (fun t x ↦ convexHull ℝ
      (constrainedVelocityCostSet fixture.controlGraph fixture.dynamics fixture.runningCost t x))
      z.1 z.2 := by
  let S : Set StateTime := {0} ×ˢ Ici (z.1 - 1)
  have hs : IsClosed S := isClosed_singleton.prod isClosed_Ici
  have hc : Convex ℝ S := (convex_singleton 0).prod (convex_Ici _)
  have he (x : ℝ) :
      constrainedVelocityCostSet fixture.controlGraph fixture.dynamics fixture.runningCost z.1 x =
        S := by
    ext p
    simp [constrainedVelocityCostSet, fixture, S, eq_comm]
  simpa only [HasWeakCesariProperty, cesariCore, cesariHull, cesariTube, he, hc.convexHull_eq] using
    (hasWeakCesariProperty_const_of_isClosed_of_convex S hs hc z.1 z.2)

private theorem normal_cost (q : FiniteRelaxedAdmissiblePair N fixture)
    (c : ℝ) (p : ℝ → ℝ →L[ℝ] ℝ)
    (hp : IsVariableTimeFiniteRelaxedPMP (M := WithLp 2 StateTime) fixture q
      (fun _ _ ↦ 0) runningD endpoint 0 c p) :
    0 < c := by
  have hend (v : ℝ) : p q.endTime v = 0 := by
    have h := hp.transversality ((0, 0), (0, v)) (endpoint_eq_zero _ |>.mpr rfl)
    simpa using h
  refine lt_of_le_of_ne hp.cost_nonneg (Ne.symm ?_)
  intro hc
  apply hp.nontrivial
  refine ⟨hc, fun t ht ↦ ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  let g (s : ℝ) := p s v
  have hAC : AbsolutelyContinuousOnInterval g t q.endTime := by
    refine (ev.lipschitzWith.comp_absolutelyContinuousOnInterval hp.adjoint_ac).mono ?_
    rw [uIcc_of_le ht.2, uIcc_of_le q.time_lt.le]
    exact Icc_subset_Icc_left ht.1
  have hzero : (∫ s in t..(q.endTime : ℝ), deriv g s) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hp.adjoint_equation] with s hs hsI
    rw [uIoc_of_le ht.2] at hsI
    have hds : HasDerivAt p 0 s := by
      simpa [hc, controlHamiltonianStateDerivative] using
        hs ⟨ht.1.trans hsI.1.le, hsI.2⟩
    change deriv (ev ∘ p) s = 0
    simpa only [ev.map_zero] using (ev.hasFDerivAt.comp_hasDerivAt s hds).deriv
  rw [hAC.integral_deriv_eq_sub] at hzero
  change p q.endTime v - p t v = 0 at hzero
  simpa [hend] using hzero

/-- The moving minimizing sequence yields a finite-atomic minimum with
strictly interior final time and a normal physical-time Pontryagin
multiplier through the Cesari-to-necessity theorem. -/
theorem exists_interior_minimizer_normalPMP :
    ∃ (q : FiniteRelaxedAdmissiblePair N fixture) (c : ℝ) (p : ℝ → ℝ →L[ℝ] ℝ),
      (q.endTime : ℝ) = 1 ∧ (q.endTime : ℝ) ∈ Ioo (1 / 2) 2 ∧ q.objective = -1 / 2 ∧
      (∀ w : FiniteRelaxedAdmissiblePair N fixture, q.objective ≤ w.objective) ∧
      0 < c ∧ IsVariableTimeFiniteRelaxedPMP (M := WithLp 2 StateTime) fixture q
        (fun _ _ ↦ 0) runningD endpoint 0 c p := by
  have hB : IsClosed fixture.boundary :=
    (isClosed_eq (continuous_fst.prodMk continuous_snd.fst) continuous_const).inter
      (isClosed_Icc.preimage continuous_snd.snd.fst)
  have hBtime (z) (hz : z ∈ fixture.boundary) : z.1 < z.2.2.1 := by
    rw [show z.1 = 0 from congrArg Prod.fst hz.1]
    exact lt_of_lt_of_le (by norm_num) hz.2.1
  have hR : IsCompact rangeSet := isCompact_Icc.prod isCompact_singleton
  have hsource (n : ℕ) (t : ℝ)
      (ht : t ∈ Icc ((source n).startTime : ℝ) ((source n).endTime : ℝ)) :
      (t, (source n).path t) ∈ rangeSet :=
    ⟨⟨ht.1, ht.2.trans (time_mem n).2⟩, rfl⟩
  have hAC : EquiAbsolutelyContinuousOn (fun n ↦ (source n).path)
      (fun n ↦ ((source n).startTime : ℝ)) (fun n ↦ ((source n).endTime : ℝ)) := by
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro n κ _ s t _ _ _
    simpa [source, competitor] using hε
  have hW : IsOpen timeWindow := isOpen_Ioo.prod isOpen_Ioo
  have hWtime : timeWindow ⊆ Icc fixture.a fixture.b ×ˢ Icc fixture.a fixture.b := by
    rintro ⟨a, b⟩ h
    change (-1 / 4 < a ∧ a < 1 / 4) ∧ (1 / 2 < b ∧ b < 2) at h
    rcases h with ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [fixture] <;> linarith
  have hchart (e : Endpoints) (he : (e.1.1, e.2.1) ∈ timeWindow) :
      ((e.1.1, e.1.2, e.2.1, e.2.2) ∈ fixture.boundary ↔ endpoint e = 0) := by
    rw [endpoint_eq_zero]
    change e.1 = (0, 0) ∧ e.2.1 ∈ Icc (1 / 2 : ℝ) 2 ↔ e.1 = 0
    exact ⟨And.left, fun h ↦ ⟨h, Ioo_subset_Icc_self he.2⟩⟩
  have hreg : Function.Surjective endpoint := by
    intro y
    let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
    exact ⟨(eLp y, 0), eLp.symm_apply_apply y⟩
  have hb (z : FiniteRelaxedAdmissiblePair N fixture)
      (hz : ∀ w : FiniteRelaxedAdmissiblePair N fixture, z.objective ≤ w.objective) :
      ((z.startTime : ℝ), (z.endTime : ℝ)) ∈ timeWindow := by
    rw [start_eq_zero, end_eq_one_of_optimal z hz]
    norm_num [timeWindow]
  obtain ⟨q, _, hopt, c, p, hp⟩ :=
    exists_relaxedMinimizer_variableTimePMP_of_weakCesariProperty
      (M := WithLp 2 StateTime) fixture rfl rfl
      continuous_const (continuous_fst.sub continuous_const) (fun t ↦ t - 1)
      ((continuous_id.sub continuous_const).continuousOn.integrableOn_Icc) (fun _ ↦ le_rfl)
      hB hBtime continuous_const.continuousOn.lowerSemicontinuousOn
      source source_minimizing rangeSet hR hsource hAC (fun z _ ↦ has_cesari z)
      (fun _ _ ↦ 0) runningD continuous_const continuous_const
      (fun z _ ↦ hasFDerivAt_const (c := (0 : ℝ)) z)
      (fun z _ ↦ (fst ℝ ℝ ℝ).hasFDerivAt.sub_const (1 : ℝ)) timeWindow hW hWtime
      endpoint 0 hchart (fun _ ↦ 0) (fun _ ↦ endpoint)
      (fun z _ hz ↦ ⟨hb z hz, hreg, contDiffAt_const, endpoint.contDiff.contDiffAt,
        hasFDerivAt_const _ _, endpoint.hasFDerivAt⟩)
  have ht := end_eq_one_of_optimal q hopt
  exact ⟨q, c, p, ht, by rw [ht]; norm_num, by rw [objective_formula, ht]; norm_num,
    hopt, normal_cost q c p hp, hp⟩

end DynamicalSystemsTest.CesariVariableTimePMP

#print axioms OptimalControl.RelaxedControl.exists_finiteAtoms_average
#print axioms OptimalControl.exists_finiteRelaxedAdmissiblePair_of_variableTimeRelaxedAdmissible
#print axioms OptimalControl.exists_relaxedMinimizer_variableTimePMP_of_weakCesariProperty
#print axioms DynamicalSystemsTest.CesariVariableTimePMP.exists_interior_minimizer_normalPMP

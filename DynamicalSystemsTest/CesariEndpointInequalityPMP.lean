/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CesariEndpointInequalityPMP

/-! A Cesari minimizing sequence reaches two independent active endpoint bounds. -/

open Set Filter MeasureTheory OptimalControl ContinuousLinearMap
open DynamicalSystems.ClassicalEquiAC DynamicalSystems.MeasurableLift
open scoped ContDiff Interval Topology

namespace DynamicalSystemsTest.CesariEndpointInequalityPMP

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
  runningCost := fun _ ↦ 0
  boundary := {z | z.1 ∈ Icc (-1 / 4) 0 ∧ z.2.1 = 0 ∧ z.2.2.1 ∈ Icc (1 / 2) 1}
  terminalCost := fun z ↦ -z.1 - z.2.2.1

private noncomputable def controls : FiniteRelaxedControl N U :=
  (fun _ ↦ 1 / 3, fun _ ↦ ⟨0, le_rfl, le_rfl⟩)

private noncomputable def competitor (d : ℝ) (hd : d ∈ Icc (1 / 2 : ℝ) 1) :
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
  cost_integrable := by simp [finiteRelaxedRunningCost, fixture]
  integral_law := by simp [finiteRelaxedVelocity, fixture]
  boundary_mem := ⟨by norm_num, rfl, hd⟩

private theorem objective_formula (q : FiniteRelaxedAdmissiblePair N fixture) :
    q.objective = -(q.startTime : ℝ) - (q.endTime : ℝ) := by
  simp [FiniteRelaxedAdmissiblePair.objective, FiniteRelaxedAdmissiblePair.cost,
    FiniteRelaxedAdmissiblePair.endpointData, finiteRelaxedRunningCost, fixture]

private noncomputable def times (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private theorem time_mem (n : ℕ) : times n ∈ Icc (1 / 2 : ℝ) 1 := by
  have h₀ : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
  have h₁ : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨by dsimp [times]; linarith, by dsimp [times]; linarith⟩

private noncomputable def source (n : ℕ) := competitor (times n) (time_mem n)

private theorem source_minimizing : IsRelaxedMinimizingSequence N fixture source := by
  intro q ε hε
  have hrecip : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  have ht : Tendsto times atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hrecip
  have hlim : Tendsto (fun n ↦ (source n).objective) atTop (𝓝 (-1)) := by
    simp only [objective_formula]
    change Tendsto (fun n ↦ -(0 : ℝ) - times n) atTop (𝓝 (-1))
    simp only [neg_zero, zero_sub]
    exact ht.neg
  have hq : (-1 : ℝ) ≤ q.objective := by
    rw [objective_formula]
    have ha := q.boundary_mem.1.2
    have hb := q.boundary_mem.2.2.2
    linarith
  exact (hlim.eventually_lt_const (show (-1 : ℝ) < q.objective + ε by linarith)).mono
    fun _ h ↦ h.le

private theorem times_of_optimal (q : FiniteRelaxedAdmissiblePair N fixture)
    (hmin : ∀ w : FiniteRelaxedAdmissiblePair N fixture, q.objective ≤ w.objective) :
    (q.startTime : ℝ) = 0 ∧ (q.endTime : ℝ) = 1 := by
  have h := hmin (competitor 1 (by norm_num))
  simp only [objective_formula] at h
  change -(q.startTime : ℝ) - (q.endTime : ℝ) ≤ -(0 : ℝ) - 1 at h
  have ha := q.boundary_mem.1.2
  have hb := q.boundary_mem.2.2.2
  constructor <;> linarith

private def rangeSet : Set StateTime := Icc 0 1 ×ˢ {0}
private def timeWindow : Set (ℝ × ℝ) := Ioo (-1 / 4) (1 / 4) ×ˢ Ioo (1 / 2) 2
private def endpoint : Endpoints →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (fst ℝ _ _)
private def startD : Endpoints →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (fst ℝ _ _)
private def endD : Endpoints →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ _ _)
private def terminalD : Endpoints →L[ℝ] ℝ := -startD - endD
private noncomputable def boundsD : Endpoints →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![startD, endD]
private noncomputable def bounds (z : Endpoints) : Fin 2 → ℝ := boundsD z - ![0, 1]

private theorem has_cesari (z : StateTime) :
    HasWeakCesariProperty (fun t x ↦ convexHull ℝ
      (constrainedVelocityCostSet fixture.controlGraph fixture.dynamics fixture.runningCost t x))
      z.1 z.2 := by
  let S : Set StateTime := {0} ×ˢ Ici 0
  have hs : IsClosed S := isClosed_singleton.prod isClosed_Ici
  have hc : Convex ℝ S := (convex_singleton 0).prod (convex_Ici _)
  have he (t x : ℝ) :
      constrainedVelocityCostSet fixture.controlGraph fixture.dynamics fixture.runningCost t x =
        S := by
    ext p
    simp [constrainedVelocityCostSet, fixture, S, eq_comm]
  simpa only [he, hc.convexHull_eq] using
    (hasWeakCesariProperty_const_of_isClosed_of_convex S hs hc z.1 z.2)

private theorem normal_active_multipliers {a b : ℝ} (hab : a ≤ b) {X : ℝ → ℝ}
    {ν : ℝ → Measure U} {c : ℝ} {β : Fin 2 → ℝ} {p : ℝ → ℝ →L[ℝ] ℝ}
    {B : Fin 2 → ℝ}
    (hp : IsEndpointInequalityPMP a b B X ν (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) endpoint terminalD boundsD c β p) :
    0 < c ∧ β 0 = c ∧ β 1 = c ∧ ∀ t ∈ Icc a b, p t = 0 := by
  have hm (t : ℝ) :
      sInf (range (controlHamiltonian c (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        ((t, X t), p t) (U := U))) = 0 := by
    change sInf (range (fun _ : U ↦ c * 0 - p t 0)) = 0
    rw [mul_zero, map_zero, sub_zero, range_const, csInf_singleton]
  have hβ₀ : β 0 = c := by
    have h := hp.transversality ((1, 0), (0, 0)) (by rfl)
    simpa [hm, terminalD, boundsD, startD, endD, Fin.sum_univ_two] using h.symm
  have hβ₁ : β 1 = c := by
    have h := hp.transversality ((0, 0), (1, 0)) (by rfl)
    simpa [hm, terminalD, boundsD, startD, endD, Fin.sum_univ_two] using h.symm
  have hend (v : ℝ) : p b v = 0 := by
    have h := hp.transversality ((0, 0), (0, v)) (by rfl)
    simpa [hm, terminalD, boundsD, startD, endD, Fin.sum_univ_two] using h
  have hp0 (t : ℝ) (ht : t ∈ Icc a b) : p t = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    let g (s : ℝ) := p s v
    have hAC : AbsolutelyContinuousOnInterval g t b := by
      refine (ev.lipschitzWith.comp_absolutelyContinuousOnInterval hp.adjoint_ac).mono ?_
      rw [uIcc_of_le ht.2, uIcc_of_le hab]
      exact Icc_subset_Icc_left ht.1
    have hzero : (∫ s in t..b, deriv g s) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hp.adjoint_equation] with s hs hsI
      rw [uIoc_of_le ht.2] at hsI
      have hds : HasDerivAt p 0 s := by
        simpa [controlHamiltonianStateDerivative] using hs ⟨ht.1.trans hsI.1.le, hsI.2⟩
      change deriv (ev ∘ p) s = 0
      simpa only [ev.map_zero] using (ev.hasFDerivAt.comp_hasDerivAt s hds).deriv
    rw [hAC.integral_deriv_eq_sub] at hzero
    change p b v - p t v = 0 at hzero
    simpa [hend] using hzero
  refine ⟨lt_of_le_of_ne hp.cost_nonneg (Ne.symm ?_), hβ₀, hβ₁, hp0⟩
  intro hc
  apply hp.nontrivial
  refine ⟨hc, ?_, hp0⟩
  ext i
  fin_cases i
  · exact hβ₀.trans hc
  · exact hβ₁.trans hc

/-- The same Cesari minimizer activates both endpoint bounds. Their multipliers
are equal to the strictly positive cost multiplier. -/
theorem exists_active_endpointInequality_minimizer_normalPMP :
    ∃ (q : FiniteRelaxedAdmissiblePair N fixture) (c : ℝ) (β : Fin 2 → ℝ)
      (p : ℝ → ℝ →L[ℝ] ℝ),
      (q.startTime : ℝ) = 0 ∧ (q.endTime : ℝ) = 1 ∧ q.objective = -1 ∧
      (∀ w : FiniteRelaxedAdmissiblePair N fixture, q.objective ≤ w.objective) ∧
      0 < c ∧ β 0 = c ∧ β 1 = c ∧ (∀ t ∈ Icc (q.startTime : ℝ) q.endTime, p t = 0) ∧
      IsEndpointInequalityPMP q.startTime q.endTime
        (bounds ((q.startTime, q.path q.startTime), (q.endTime, q.path q.endTime))) q.path
        (fun t ↦ q.occupation.kernel (projIcc 0 q.duration q.duration_pos.le (t - q.startTime)))
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        endpoint terminalD boundsD c β p := by
  have hB : IsClosed fixture.boundary := (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_eq continuous_snd.fst continuous_const).inter
      (isClosed_Icc.preimage continuous_snd.snd.fst))
  have hBtime (z) (hz : z ∈ fixture.boundary) : z.1 < z.2.2.1 :=
    hz.1.2.trans_lt (lt_of_lt_of_le (by norm_num) hz.2.2.1)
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
  have hWtime (z : ℝ × ℝ) (hz : z ∈ timeWindow) :
      z ∈ Icc fixture.a fixture.b ×ˢ Icc fixture.a fixture.b := by
    rcases z with ⟨a, b⟩
    change (-1 / 4 < a ∧ a < 1 / 4) ∧ (1 / 2 < b ∧ b < 2) at hz
    rcases hz with ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [fixture] <;> linarith
  have hchart (e : Endpoints) (he : (e.1.1, e.2.1) ∈ timeWindow) :
      ((e.1.1, e.1.2, e.2.1, e.2.2) ∈ fixture.boundary ↔
        endpoint e = 0 ∧ ∀ i, bounds e i ≤ 0) := by
    constructor
    · intro h
      refine ⟨h.2.1, ?_⟩
      intro i
      fin_cases i
      · simpa [bounds, boundsD, startD] using h.1.2
      · simpa [bounds, boundsD, endD, sub_nonpos] using h.2.2.2
    · intro h
      exact ⟨⟨he.1.1.le, by simpa [bounds, boundsD, startD] using h.2 0⟩, h.1,
        ⟨he.2.1.le, by simpa [bounds, boundsD, endD, sub_nonpos] using h.2 1⟩⟩
  have hreg : Function.Surjective endpoint := by
    intro y
    exact ⟨((0, y), (0, 0)), rfl⟩
  have hb (z : FiniteRelaxedAdmissiblePair N fixture)
      (hz : ∀ w : FiniteRelaxedAdmissiblePair N fixture, z.objective ≤ w.objective) :
      ((z.startTime : ℝ), (z.endTime : ℝ)) ∈ timeWindow := by
    obtain ⟨ha, he⟩ := times_of_optimal z hz
    rw [ha, he]
    norm_num [timeWindow]
  have hterminalContinuous : Continuous fixture.terminalCost :=
    continuous_fst.neg.sub continuous_snd.snd.fst
  obtain ⟨q, _, hopt, c, β, p, hp⟩ :=
    exists_relaxedMinimizer_endpointInequalityPMP_of_weakCesariProperty fixture rfl rfl
      continuous_const continuous_const
      (fun _ ↦ 0) integrableOn_zero (fun _ ↦ le_rfl)
      hB hBtime hterminalContinuous.continuousOn.lowerSemicontinuousOn
      source source_minimizing rangeSet hR hsource hAC (fun z _ ↦ has_cesari z)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) continuous_const continuous_const
      (fun z _ ↦ hasFDerivAt_const (c := (0 : ℝ)) z)
      (fun z _ ↦ hasFDerivAt_const (c := (0 : ℝ)) z)
      timeWindow hW endpoint 0 bounds (fun z hz _ ↦ hWtime (z.1.1, z.2.1) hz)
      hchart (fun _ ↦ terminalD) (fun _ ↦ endpoint) (fun _ ↦ boundsD)
      (fun z _ hz ↦ ⟨hb z hz, hreg, terminalD.contDiff.contDiffAt, endpoint.contDiff.contDiffAt,
        (boundsD.contDiff.sub contDiff_const).contDiffAt,
        terminalD.hasFDerivAt, endpoint.hasFDerivAt, boundsD.hasFDerivAt.sub_const _⟩)
  obtain ⟨ha, he⟩ := times_of_optimal q hopt
  obtain ⟨hcost, hβ₀, hβ₁, hp0⟩ := normal_active_multipliers q.time_lt.le hp
  exact ⟨q, c, β, p, ha, he, by simp only [objective_formula, ha, he, neg_zero, zero_sub],
    hopt, hcost, hβ₀, hβ₁, hp0, hp⟩

#print axioms exists_active_endpointInequality_minimizer_normalPMP

end DynamicalSystemsTest.CesariEndpointInequalityPMP

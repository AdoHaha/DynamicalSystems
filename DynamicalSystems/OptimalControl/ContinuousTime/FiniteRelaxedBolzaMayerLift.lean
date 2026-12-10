/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedSupportReduction
public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Order.ProjIcc

/-!
# Mayer lift of fixed-horizon finite relaxed Bolza competitors

The last coordinate accumulates the running cost. Its initial value may vary,
since the objective includes the difference of the two cost coordinates.
This preserves the full set of signed initial variations needed by the
free-initial Mayer theorem.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Interval
open DynamicalSystems

namespace OptimalControl

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace U]

/-- Adjoin a running-cost coordinate in the real Hilbert product norm. -/
abbrev BolzaMayerState (E : Type*) := WithLp 2 (E × ℝ)

namespace FiniteRelaxedBolzaData

/-- An atom's lifted vector field on the physical state and accumulated cost. -/
noncomputable def mayerField (P : FiniteRelaxedBolzaData E U)
    (t : ℝ) (z : BolzaMayerState E) (u : U) : BolzaMayerState E :=
  WithLp.toLp 2 (P.dynamics (t, z.fst, u), P.runningCost (t, z.fst, u))

/-- The averaged lifted vector field for a finite relaxed law. -/
noncomputable def mayerVelocity (P : FiniteRelaxedBolzaData E U) {N : ℕ}
    (t : ℝ) (z : BolzaMayerState E) (u : FiniteRelaxedControl N U) : BolzaMayerState E :=
  ∑ i, u.1 i • P.mayerField t z (u.2 i)

/-- The Mayer objective differs from the original terminal cost by the
accumulated running cost over the interval. -/
noncomputable def mayerObjective (P : FiniteRelaxedBolzaData E U) (a b : ℝ)
    (z : BolzaMayerState E × BolzaMayerState E) : ℝ :=
  P.terminalCost (a, z.1.fst, b, z.2.fst) + (z.2.snd - z.1.snd)

omit [CompleteSpace E] [MeasurableSpace U] in
@[simp] theorem mayerVelocity_fst (P : FiniteRelaxedBolzaData E U) {N : ℕ}
    (t : ℝ) (z : BolzaMayerState E) (u : FiniteRelaxedControl N U) :
    (P.mayerVelocity t z u).fst = finiteRelaxedVelocity N P.dynamics (t, z.fst, u) := by
  change WithLp.fstL (p := 2) ℝ _ _ (∑ i, u.1 i • P.mayerField t z (u.2 i)) = _
  simp [mayerField, finiteRelaxedVelocity]

omit [CompleteSpace E] [MeasurableSpace U] in
@[simp] theorem mayerVelocity_snd (P : FiniteRelaxedBolzaData E U) {N : ℕ}
    (t : ℝ) (z : BolzaMayerState E) (u : FiniteRelaxedControl N U) :
    (P.mayerVelocity t z u).snd = finiteRelaxedRunningCost N P.runningCost (t, z.fst, u) := by
  change WithLp.sndL (p := 2) ℝ _ _ (∑ i, u.1 i • P.mayerField t z (u.2 i)) = _
  simp [mayerField, finiteRelaxedRunningCost, smul_eq_mul]

/-- An actual lifted integral solution projects to a finite relaxed Bolza
competitor and its endpoint objective equals the original Bolza objective. -/
theorem exists_competitor_of_mayerSolution
    (P : FiniteRelaxedBolzaData E U) {N : ℕ} (a b : Icc P.a P.b) (hab : (a : ℝ) < b)
    {z : ℝ → BolzaMayerState E} (hz : ContinuousOn z (Icc (a : ℝ) b))
    {u : ℝ → FiniteRelaxedControl N U} (hu : Measurable u)
    (hstate : ∀ t ∈ Icc (a : ℝ) b, (t, (z t).fst) ∈ P.stateDomain)
    (hgraph : ∀ᵐ t ∂volume.restrict (Icc (a : ℝ) b),
      (t, (z t).fst, u t) ∈ finiteRelaxedControlGraph N P.controlGraph)
    (hend : ((a : ℝ), (z a).fst, (b : ℝ), (z b).fst) ∈ P.boundary)
    (hint : IntervalIntegrable (fun t ↦ P.mayerVelocity t (z t) (u t)) volume a b)
    (hsol : IsCaratheodorySolutionOn z (fun t x ↦ P.mayerVelocity t x (u t)) a (z a)
      (Icc (a : ℝ) b)) :
    ∃ q : FiniteRelaxedAdmissiblePair N P, q.startTime = a ∧ q.endTime = b ∧
      q.path = (fun t ↦ (z t).fst) ∧ q.control = u ∧
      q.objective = P.mayerObjective a b (z a, z b) := by
  let fst := WithLp.fstL (p := 2) ℝ E ℝ
  let snd := WithLp.sndL (p := 2) ℝ E ℝ
  have hint' := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1 hint
  have hvel : IntegrableOn (fun t ↦ finiteRelaxedVelocity N P.dynamics (t, (z t).fst, u t))
      (Icc (a : ℝ) b) := by
    simpa only [IntegrableOn, fst, WithLp.fstL_apply, mayerVelocity_fst] using
      fst.integrable_comp hint'
  have hcost : IntegrableOn (fun t ↦ finiteRelaxedRunningCost N P.runningCost (t, (z t).fst, u t))
      (Icc (a : ℝ) b) := by
    simpa only [IntegrableOn, snd, WithLp.sndL_apply, mayerVelocity_snd] using
      snd.integrable_comp hint'
  let q : FiniteRelaxedAdmissiblePair N P := {
    startTime := a
    endTime := b
    time_lt := hab
    path := fun t ↦ (z t).fst
    control := u
    measurable_control := hu
    continuous_path := fst.continuous.comp_continuousOn hz
    state_mem := hstate
    graph_mem := hgraph
    velocity_integrable := hvel
    cost_integrable := hcost
    integral_law := by
      intro s hs t ht hst
      have hbase := hsol.change_basePoint (left_mem_Icc.mpr hab.le) hs
        (fun s hs t ht ↦ hint.subinterval (uIcc_of_le hab.le ▸ hs) (uIcc_of_le hab.le ▸ ht)) t ht
      have heq := congrArg fst hbase
      rw [map_add, ← fst.intervalIntegral_comp_comm
        (hint.subinterval (uIcc_of_le hab.le ▸ hs) (uIcc_of_le hab.le ▸ ht))] at heq
      simp only [fst, WithLp.fstL_apply, mayerVelocity_fst] at heq
      rw [heq, add_sub_cancel_left, intervalIntegral.integral_of_le hst]
    boundary_mem := hend }
  refine ⟨q, rfl, rfl, rfl, rfl, ?_⟩
  have heq := congrArg snd (hsol b (right_mem_Icc.mpr hab.le))
  rw [map_add, ← snd.intervalIntegral_comp_comm hint] at heq
  simp only [snd, WithLp.sndL_apply, mayerVelocity_snd] at heq
  change P.terminalCost (a, (z a).fst, b, (z b).fst) +
      (∫ t in Icc (a : ℝ) b, finiteRelaxedRunningCost N P.runningCost (t, (z t).fst, u t)) =
    P.terminalCost (a, (z a).fst, b, (z b).fst) + ((z b).snd - (z a).snd)
  have hset :
      (∫ t in (a : ℝ)..(b : ℝ), finiteRelaxedRunningCost N P.runningCost (t, (z t).fst, u t)) =
      ∫ t in Icc (a : ℝ) b, finiteRelaxedRunningCost N P.runningCost (t, (z t).fst, u t) := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
  linarith


end FiniteRelaxedBolzaData

namespace FiniteRelaxedAdmissiblePair

variable {N : ℕ} {P : FiniteRelaxedBolzaData E U}

/-- The actual accumulated-cost lift of the given integral solution. -/
noncomputable def mayerReference (q : FiniteRelaxedAdmissiblePair N P) :
    C(Icc (q.startTime : ℝ) q.endTime, BolzaMayerState E) := by
  let c (t : ℝ) := ∫ s in (q.startTime : ℝ)..t, q.cost s
  have hc : ContinuousOn c (Icc (q.startTime : ℝ) q.endTime) := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le q.time_lt.le).2 q.cost_integrable
    simpa only [c, cost, uIcc_of_le q.time_lt.le] using
      (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  exact ⟨fun t ↦ WithLp.toLp 2 (q.path t, c t),
    (WithLp.homeomorphProd 2 E ℝ).symm.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.1 q.continuous_path).prodMk
        (continuousOn_iff_continuous_domRestrict.1 hc))⟩

omit [CompleteSpace E] in
@[simp] theorem mayerReference_fst (q : FiniteRelaxedAdmissiblePair N P)
    (t : Icc (q.startTime : ℝ) q.endTime) : (q.mayerReference t).fst = q.path t := rfl

omit [CompleteSpace E] in
@[simp] theorem mayerReference_snd (q : FiniteRelaxedAdmissiblePair N P)
    (t : Icc (q.startTime : ℝ) q.endTime) :
    (q.mayerReference t).snd = ∫ s in (q.startTime : ℝ)..(t : ℝ), q.cost s := rfl

/-- The lifted reference is an actual interval solution. -/
theorem mayerReference_solution (q : FiniteRelaxedAdmissiblePair N P) :
    let a : ℝ := q.startTime
    let b : ℝ := q.endTime
    let z := fun t ↦ q.mayerReference (projIcc a b q.time_lt.le t)
    IntervalIntegrable (fun t ↦ P.mayerVelocity t (z t) (q.control t)) volume a b ∧
    IsCaratheodorySolutionOn z (fun t x ↦ P.mayerVelocity t x (q.control t)) a (z a) (Icc a b) := by
  intro a b z
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  have hi : IntervalIntegrable (fun t ↦ P.mayerVelocity t (z t) (q.control t)) volume a b := by
    have h := (q.velocity_integrable.prodMk q.cost_integrable)
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le q.time_lt.le).2
    refine (e.symm.toContinuousLinearMap.integrable_comp h).congr ?_
    apply (ae_restrict_iff' measurableSet_Icc).2
    apply Eventually.of_forall
    intro t ht
    apply e.injective
    change (q.velocity t, q.cost t) = e (P.mayerVelocity t (z t) (q.control t))
    apply Prod.ext
    · change q.velocity t = (P.mayerVelocity t (z t) (q.control t)).fst
      simp [z, a, b, projIcc_of_mem q.time_lt.le ht, velocity]
    · change q.cost t = (P.mayerVelocity t (z t) (q.control t)).snd
      simp [z, a, b, projIcc_of_mem q.time_lt.le ht, cost]
  refine ⟨hi, fun t ht ↦ ?_⟩
  apply e.injective
  change e (z t) = e (z a + ∫ s in a..t, P.mayerVelocity s (z s) (q.control s))
  have hit := hi.subinterval left_mem_uIcc (uIcc_of_le q.time_lt.le ▸ ht)
  let eL := e.toContinuousLinearMap
  change eL (z t) = eL (z a + ∫ s in a..t, P.mayerVelocity s (z s) (q.control s))
  rw [map_add, ← eL.intervalIntegral_comp_comm hit]
  have hfield : (∫ s in a..t, e (P.mayerVelocity s (z s) (q.control s))) =
      ∫ s in a..t, (q.velocity s, q.cost s) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le ht.1]
    apply Eventually.of_forall
    intro s hs
    have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hproj := projIcc_of_mem (show a ≤ b from q.time_lt.le) hs'
    apply Prod.ext
    · change (P.mayerVelocity s (z s) (q.control s)).fst = q.velocity s
      simp [z, hproj, velocity]
    · change (P.mayerVelocity s (z s) (q.control s)).snd = q.cost s
      simp [z, hproj, cost]
  change e (z t) = e (z a) + ∫ s in a..t, e (P.mayerVelocity s (z s) (q.control s))
  rw [hfield]
  have htproj := projIcc_of_mem (show a ≤ b from q.time_lt.le) ht
  have haproj := projIcc_of_mem (show a ≤ b from q.time_lt.le) (left_mem_Icc.mpr q.time_lt.le)
  apply Prod.ext
  · have hf := (ContinuousLinearMap.fst ℝ E ℝ).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le q.time_lt.le).2
        (q.velocity_integrable.prodMk q.cost_integrable)
        |>.subinterval left_mem_uIcc (uIcc_of_le q.time_lt.le ▸ ht))
    change (∫ s in a..t, q.velocity s) = (∫ s in a..t, (q.velocity s, q.cost s)).1 at hf
    have h := q.integral_law a (left_mem_Icc.mpr q.time_lt.le) t ht ht.1
    rw [← intervalIntegral.integral_of_le ht.1] at h
    change (z t).fst = (z a).fst + (∫ s in a..t, (q.velocity s, q.cost s)).1
    rw [← hf]
    simpa [z, htproj, haproj, velocity] using eq_add_of_sub_eq' h
  · have hf := (ContinuousLinearMap.snd ℝ E ℝ).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le q.time_lt.le).2
        (q.velocity_integrable.prodMk q.cost_integrable)
        |>.subinterval left_mem_uIcc (uIcc_of_le q.time_lt.le ▸ ht))
    change (∫ s in a..t, q.cost s) = (∫ s in a..t, (q.velocity s, q.cost s)).2 at hf
    simp [e, z, htproj, ← hf, a]

omit [CompleteSpace E] in
/-- The reference's lifted endpoint objective recovers its actual Bolza cost. -/
theorem mayerReference_objective (q : FiniteRelaxedAdmissiblePair N P) :
    P.mayerObjective q.startTime q.endTime
      (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
        q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩) = q.objective := by
  simp [FiniteRelaxedBolzaData.mayerObjective, objective, endpointData,
    intervalIntegral.integral_of_le q.time_lt.le, integral_Icc_eq_integral_Ioc]

end FiniteRelaxedAdmissiblePair


section Mixtures

variable {N : ℕ} {J : Type*} [Fintype J]

/-- Concatenate finite relaxed laws with new constant mixture weights. The
index equivalence lets the existing support-reduction theorem act on the
concatenated list. -/
noncomputable def concatRelaxedControls (w : J → ℝ)
    (u : J → ℝ → FiniteRelaxedControl N U) :
    ℝ → FiniteRelaxedControl (Fintype.card (J × Fin N)) U := fun t ↦
  let e := (Fintype.equivFin (J × Fin N)).symm
  (fun i ↦ w (e i).1 * (u (e i).1 t).1 (e i).2,
    fun i ↦ (u (e i).1 t).2 (e i).2)

theorem measurable_concatRelaxedControls (w : J → ℝ)
    {u : J → ℝ → FiniteRelaxedControl N U} (hu : ∀ j, Measurable (u j)) :
    Measurable (concatRelaxedControls w u) := by
  let e := (Fintype.equivFin (J × Fin N)).symm
  refine (Measurable.of_eval fun i ↦ ?_).prodMk (Measurable.of_eval fun i ↦ ?_)
  · exact measurable_const.mul ((measurable_pi_apply (e i).2).comp (hu (e i).1).fst)
  · exact (measurable_pi_apply (e i).2).comp (hu (e i).1).snd

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace U] in
theorem concatRelaxedControls_graph
    {t : ℝ} {x : E} {C : Set (ℝ × E × U)} {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hwsum : ∑ j, w j = 1)
    {u : J → ℝ → FiniteRelaxedControl N U}
    (hu : ∀ j, (t, x, u j t) ∈ finiteRelaxedControlGraph N C) :
    (t, x, concatRelaxedControls w u t) ∈
      finiteRelaxedControlGraph (Fintype.card (J × Fin N)) C := by
  let e := (Fintype.equivFin (J × Fin N)).symm
  refine ⟨fun i ↦ mul_nonneg (hw _) ((hu (e i).1).1 _), ?_, fun i ↦ (hu (e i).1).2.2 _⟩
  change ∑ i, w (e i).1 * (u (e i).1 t).1 (e i).2 = 1
  rw [e.sum_comp (fun j : J × Fin N ↦ w j.1 * (u j.1 t).1 j.2), Fintype.sum_prod_type]
  simpa only [← Finset.mul_sum, fun j ↦ (hu j).2.1, mul_one] using hwsum

omit [CompleteSpace E] [MeasurableSpace U] in
theorem FiniteRelaxedBolzaData.mayerVelocity_concatRelaxedControls
    (P : FiniteRelaxedBolzaData E U) (t : ℝ) (z : BolzaMayerState E)
    (w : J → ℝ) (u : J → ℝ → FiniteRelaxedControl N U) :
    P.mayerVelocity t z (concatRelaxedControls w u t) =
      ∑ j, w j • P.mayerVelocity t z (u j t) := by
  let e := (Fintype.equivFin (J × Fin N)).symm
  change ∑ i, (w (e i).1 * (u (e i).1 t).1 (e i).2) •
    P.mayerField t z ((u (e i).1 t).2 (e i).2) = _
  rw [e.sum_comp (fun j : J × Fin N ↦
    (w j.1 * (u j.1 t).1 j.2) • P.mayerField t z ((u j.1 t).2 j.2)), Fintype.sum_prod_type]
  simp only [mayerVelocity, Finset.smul_sum, mul_smul]

end Mixtures


section FixedHorizon

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fixed-horizon Bolza optimality at the Carathéodory support size supplies
the endpoint cost comparison for every admissible lifted integral solution,
including a finite positive simplex expansion of the control law. -/
theorem FiniteRelaxedAdmissiblePair.mayerObjective_le_of_optimal_support_bound
    {P : FiniteRelaxedBolzaData E U}
    (ref : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P,
      q.startTime = ref.startTime → q.endTime = ref.endTime → ref.objective ≤ q.objective)
    (hf : Measurable P.dynamics) (hc : Measurable P.runningCost)
    {N : ℕ} (hN : 0 < N) {z : ℝ → BolzaMayerState E} (hz : Continuous z)
    {u : ℝ → FiniteRelaxedControl N U} (hu : Measurable u)
    (hstate : ∀ t ∈ Icc (ref.startTime : ℝ) ref.endTime, (t, (z t).fst) ∈ P.stateDomain)
    (hgraph : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      (t, (z t).fst, u t) ∈ finiteRelaxedControlGraph N P.controlGraph)
    (hend : ((ref.startTime : ℝ), (z ref.startTime).fst,
      (ref.endTime : ℝ), (z ref.endTime).fst) ∈ P.boundary)
    (hint : IntervalIntegrable (fun t ↦ P.mayerVelocity t (z t) (u t))
      volume ref.startTime ref.endTime)
    (hsol : IsCaratheodorySolutionOn z (fun t x ↦ P.mayerVelocity t x (u t)) ref.startTime
      (z ref.startTime) (Icc (ref.startTime : ℝ) ref.endTime)) :
    ref.objective ≤ P.mayerObjective ref.startTime ref.endTime
      (z ref.startTime, z ref.endTime) := by
  obtain ⟨q, hstart, hend', hpath, hcontrol, hcost⟩ :=
    P.exists_competitor_of_mayerSolution ref.startTime ref.endTime ref.time_lt
      hz.continuousOn hu hstate hgraph hend hint hsol
  have hm (i : Fin N) : Measurable (fun t ↦ (t, q.path t, (q.control t).2 i)) := by
    rw [hpath, hcontrol]
    exact measurable_id.prodMk
      (((WithLp.fstL (p := 2) ℝ E ℝ).continuous.comp hz).measurable.prodMk
        ((measurable_pi_apply i).comp hu.snd))
  rw [← hcost]
  exact ref.objective_le_of_optimal_support_bound hopt q hN hstart hend'
    (Measurable.of_eval fun i ↦ (hf.comp (hm i)).prodMk
      (hc.comp (hm i))).aemeasurable

end FixedHorizon

end OptimalControl

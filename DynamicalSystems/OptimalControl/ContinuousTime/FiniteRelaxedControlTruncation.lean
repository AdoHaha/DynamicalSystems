/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedAdmissible
public import DynamicalSystems.OptimalControl.ContinuousTime.MeasurableHamiltonian
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.ProjIcc

/-!
# Bounded-atom truncations of finite relaxed control problems

On the times where every reference atom is bounded, competitors may choose
any admissible atoms within the cutoff. Off these times, the augmented field
is frozen to the actual reference mixture. This preserves reference optimality:
any truncated competitor gives an original competitor with the same path and
Bolza objective. The truncations below use the original admissible graph. The Hamiltonian
limit is derived under an integrable bound on the reference path. On a
fixed control set, the integrated inequality then localizes to each
positive-weight atom.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace OptimalControl

variable {N : ℕ} {T E U : Type*}

section BoundedAtoms

variable [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]

/-- Times at which all atoms lie within the given radius. -/
def finiteRelaxedBoundedTimes (u : T → FiniteRelaxedControl N U) (r : ℝ) : Set T :=
  {t | ∀ i, ‖(u t).2 i‖ ≤ r}

theorem measurableSet_finiteRelaxedBoundedTimes [MeasurableSpace T]
    {u : T → FiniteRelaxedControl N U} (hu : Measurable u) (r : ℝ) :
    MeasurableSet (finiteRelaxedBoundedTimes u r) := by
  simp only [finiteRelaxedBoundedTimes, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le ((measurable_pi_apply i).comp hu.snd).norm measurable_const

/-- Truncate the atoms separately, preserving each weight and replacing each
out-of-radius atom by the prescribed fallback. -/
noncomputable def truncateFiniteRelaxedControl (u : T → FiniteRelaxedControl N U) (fallback : T → U)
    (r : ℝ) (t : T) : FiniteRelaxedControl N U :=
  ((u t).1, fun i ↦ if ‖(u t).2 i‖ ≤ r then (u t).2 i else fallback t)

theorem measurable_truncateFiniteRelaxedControl [MeasurableSpace T]
    {u : T → FiniteRelaxedControl N U} (hu : Measurable u)
    {fallback : T → U} (hf : Measurable fallback) (r : ℝ) :
    Measurable (truncateFiniteRelaxedControl u fallback r) := by
  refine hu.fst.prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
  exact ((measurable_pi_apply i).comp hu.snd).piecewise
    (measurableSet_le ((measurable_pi_apply i).comp hu.snd).norm measurable_const) hf

omit [MeasurableSpace U] [BorelSpace U] in
theorem truncateFiniteRelaxedControl_eq_of_mem
    {u : T → FiniteRelaxedControl N U} {fallback : T → U} {r : ℝ} {t : T}
    (ht : t ∈ finiteRelaxedBoundedTimes u r) :
    truncateFiniteRelaxedControl u fallback r t = u t := by
  change ((u t).1, fun i ↦ if ‖(u t).2 i‖ ≤ r then (u t).2 i else fallback t) = u t
  exact Prod.ext rfl (funext fun i ↦ ite_eq_left (ht i))

omit [MeasurableSpace U] [BorelSpace U] in
theorem eventually_mem_finiteRelaxedBoundedTimes
    (u : T → FiniteRelaxedControl N U) (t : T) :
    ∀ᶠ n : ℕ in atTop, t ∈ finiteRelaxedBoundedTimes u n := by
  change ∀ᶠ n : ℕ in atTop, ∀ i, ‖(u t).2 i‖ ≤ (n : ℝ)
  rw [Filter.eventually_all]
  intro i
  obtain ⟨k, hk⟩ := exists_nat_ge ‖(u t).2 i‖
  exact (eventually_ge_atTop k).mono fun n hn ↦ hk.trans (Nat.cast_le.mpr hn)

end BoundedAtoms

/-- A nonempty closed truncated time-control graph in a compact ball has a
measurable fallback, extended to all times by clamping to the horizon. -/
theorem exists_measurable_boundedFallback
    [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U] [ProperSpace U]
    {a b : ℝ} (hab : a ≤ b) (Ω : Icc a b → Set U) (r : ℝ)
    (hclosed : IsClosed {z : Icc a b × U | z.2 ∈ Ω z.1 ∧ ‖z.2‖ ≤ r})
    (hnonempty : ∀ t, ∃ u ∈ Ω t, ‖u‖ ≤ r) :
    ∃ fallback : ℝ → U, Measurable fallback ∧
      ∀ t : Icc a b, fallback t ∈ Ω t ∧ ‖fallback t‖ ≤ r := by
  let S := {z : Icc a b × U | z.2 ∈ Ω z.1 ∧ ‖z.2‖ ≤ r}
  have hS : IsCompact S := (isCompact_univ.prod (isCompact_closedBall (0 : U) r))
    |>.of_isClosed_subset hclosed fun z hz ↦
      ⟨mem_univ _, by simpa [Metric.mem_closedBall] using hz.2⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have : Nonempty S := by
    obtain ⟨u, hmem, hnorm⟩ := hnonempty ⟨a, left_mem_Icc.mpr hab⟩
    exact ⟨⟨(⟨a, left_mem_Icc.mpr hab⟩, u), hmem, hnorm⟩⟩
  let Φ : S → Icc a b := fun z ↦ z.1.1
  have hΦ : Continuous Φ := continuous_fst.comp continuous_subtype_val
  obtain ⟨select, hselect, htime⟩ :=
    DynamicalSystems.MeasurableLift.exists_measurable_lift_of_continuous_sigmaCompact
      Φ id hΦ measurable_id (fun t ↦ by
        obtain ⟨u, hu, hbnd⟩ := hnonempty t
        exact ⟨⟨(t, u), hu, hbnd⟩, rfl⟩)
  let fallback : ℝ → U := fun t ↦ (select (projIcc a b hab t)).1.2
  have hval : Measurable (fun z : S ↦ z.1.2) := measurable_snd.comp measurable_subtype_coe
  refine ⟨fallback, hval.comp (hselect.comp continuous_projIcc.measurable), ?_⟩
  intro t
  change (select (projIcc a b hab t)).1.2 ∈ Ω t ∧ ‖(select (projIcc a b hab t)).1.2‖ ≤ r
  rw [projIcc_of_mem hab t.property]
  have h := (select t).property
  have hfst : (select t).1.1 = t := htime t
  change (select t).1.2 ∈ Ω (select t).1.1 ∧ ‖(select t).1.2‖ ≤ r at h
  rwa [hfst] at h

namespace FiniteRelaxedBolzaData

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]

open Classical in
/-- Restrict every atom to the radius cutoff and freeze the dynamics and
running cost outside the good times. The frozen terms are independent of
the dummy truncated atoms on those times. -/
noncomputable def freezeOutside (P : FiniteRelaxedBolzaData E U)
    (s : Set ℝ) (ref : ℝ → FiniteRelaxedControl N U) (r : ℝ) :
    FiniteRelaxedBolzaData E U where
  a := P.a
  b := P.b
  time_order := P.time_order
  stateDomain := P.stateDomain
  controlGraph := {p | p ∈ P.controlGraph ∧ ‖p.2.2‖ ≤ r}
  dynamics := fun p ↦ if p.1 ∈ s then P.dynamics p
    else finiteRelaxedVelocity N P.dynamics (p.1, p.2.1, ref p.1)
  runningCost := fun p ↦ if p.1 ∈ s then P.runningCost p
    else finiteRelaxedRunningCost N P.runningCost (p.1, p.2.1, ref p.1)
  boundary := P.boundary
  terminalCost := P.terminalCost

open Classical in
omit [MeasurableSpace U] [BorelSpace U] in
theorem finiteRelaxedVelocity_freezeOutside (P : FiniteRelaxedBolzaData E U)
    (s : Set ℝ) (ref : ℝ → FiniteRelaxedControl N U) (r t : ℝ) (x : E)
    (u : FiniteRelaxedControl N U) (hu : ∑ i, u.1 i = 1) :
    finiteRelaxedVelocity N (P.freezeOutside s ref r).dynamics (t, x, u) =
      finiteRelaxedVelocity N P.dynamics (t, x, s.piecewise (fun _ ↦ u) ref t) := by
  classical
  by_cases ht : t ∈ s
  · simp [finiteRelaxedVelocity, freezeOutside, ht]
  · simp only [finiteRelaxedVelocity, freezeOutside, ht, ite_false, piecewise_eq_of_notMem s _ _ ht]
    rw [← Finset.sum_smul, hu, one_smul]

open Classical in
omit [MeasurableSpace U] [BorelSpace U] in
theorem finiteRelaxedRunningCost_freezeOutside (P : FiniteRelaxedBolzaData E U)
    (s : Set ℝ) (ref : ℝ → FiniteRelaxedControl N U) (r t : ℝ) (x : E)
    (u : FiniteRelaxedControl N U) (hu : ∑ i, u.1 i = 1) :
    finiteRelaxedRunningCost N (P.freezeOutside s ref r).runningCost (t, x, u) =
      finiteRelaxedRunningCost N P.runningCost (t, x, s.piecewise (fun _ ↦ u) ref t) := by
  classical
  by_cases ht : t ∈ s
  · simp [finiteRelaxedRunningCost, freezeOutside, ht]
  · simp only [finiteRelaxedRunningCost, freezeOutside, ht, ite_false,
      piecewise_eq_of_notMem s _ _ ht]
    rw [← Finset.sum_mul, hu, one_mul]

omit [MeasurableSpace U] [BorelSpace U] in
/-- Clipping the reference preserves its two averaged fields as functions of
the state, including outside the good times. Thus the original and truncated
reference fields have the same spatial derivatives wherever they exist. -/
theorem freezeOutside_truncatedReference_fields (P : FiniteRelaxedBolzaData E U)
    (ref : ℝ → FiniteRelaxedControl N U) (fallback : ℝ → U) (r t : ℝ)
    (hsum : ∑ i, (ref t).1 i = 1) :
    let s := finiteRelaxedBoundedTimes ref r
    let P' := P.freezeOutside s ref r
    let u := truncateFiniteRelaxedControl ref fallback r t
    (fun x ↦ finiteRelaxedVelocity N P'.dynamics (t, x, u)) =
        (fun x ↦ finiteRelaxedVelocity N P.dynamics (t, x, ref t)) ∧
      (fun x ↦ finiteRelaxedRunningCost N P'.runningCost (t, x, u)) =
        (fun x ↦ finiteRelaxedRunningCost N P.runningCost (t, x, ref t)) := by
  classical
  dsimp only
  let s := finiteRelaxedBoundedTimes ref r
  let u := truncateFiniteRelaxedControl ref fallback r t
  have hp : s.piecewise (fun _ ↦ u) ref t = ref t := by
    by_cases ht : t ∈ s
    · rw [piecewise_eq_of_mem s _ _ ht]
      exact truncateFiniteRelaxedControl_eq_of_mem ht
    · exact piecewise_eq_of_notMem s _ _ ht
  constructor <;> funext x
  · rw [P.finiteRelaxedVelocity_freezeOutside s ref r t x u hsum, hp]
  · rw [P.finiteRelaxedRunningCost_freezeOutside s ref r t x u hsum, hp]

end FiniteRelaxedBolzaData


namespace FiniteRelaxedAdmissiblePair

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]
  {P : FiniteRelaxedBolzaData E U} (ref : FiniteRelaxedAdmissiblePair N P)

omit [BorelSpace U] in
/-- Every feasible truncated competitor with the same time interval gives
a feasible original competitor with the same path and objective. This uses
the original reference atoms outside the good times. -/
theorem exists_original_of_frozen (s : Set ℝ) (hs : MeasurableSet s) (r : ℝ)
    (hstate : ∀ t x y u, (t, x, u) ∈ P.controlGraph → (t, y, u) ∈ P.controlGraph)
    (q : FiniteRelaxedAdmissiblePair N (P.freezeOutside s ref.control r))
    (hstart : q.startTime = ref.startTime) (hend : q.endTime = ref.endTime) :
    ∃ q' : FiniteRelaxedAdmissiblePair N P,
      q'.startTime = ref.startTime ∧ q'.endTime = ref.endTime ∧
        q'.path = q.path ∧ q'.objective = q.objective := by
  classical
  let control := s.piecewise q.control ref.control
  let I := Icc (q.startTime : ℝ) (q.endTime : ℝ)
  let μ := volume.restrict I
  have href : ∀ᵐ t ∂μ, (t, ref.path t, ref.control t) ∈
      finiteRelaxedControlGraph N P.controlGraph := by
    simpa [μ, I, hstart, hend] using ref.graph_mem
  have hgraph : ∀ᵐ t ∂μ, (t, q.path t, control t) ∈
      finiteRelaxedControlGraph N P.controlGraph := by
    filter_upwards [q.graph_mem, href] with t hq hr
    by_cases ht : t ∈ s
    · rw [show control t = q.control t from piecewise_eq_of_mem s _ _ ht]
      exact ⟨hq.1, hq.2.1, fun i ↦ (hq.2.2 i).1⟩
    · rw [show control t = ref.control t from piecewise_eq_of_notMem s _ _ ht]
      exact ⟨hr.1, hr.2.1, fun i ↦ hstate t _ _ _ (hr.2.2 i)⟩
  have hvelocity : q.velocity =ᵐ[μ]
      (fun t ↦ finiteRelaxedVelocity N P.dynamics (t, q.path t, control t)) := by
    filter_upwards [q.graph_mem] with t ht
    exact P.finiteRelaxedVelocity_freezeOutside s ref.control r t (q.path t)
      (q.control t) ht.2.1
  have hcost : q.cost =ᵐ[μ]
      (fun t ↦ finiteRelaxedRunningCost N P.runningCost (t, q.path t, control t)) := by
    filter_upwards [q.graph_mem] with t ht
    exact P.finiteRelaxedRunningCost_freezeOutside s ref.control r t (q.path t)
      (q.control t) ht.2.1
  refine ⟨{
    startTime := q.startTime
    endTime := q.endTime
    time_lt := q.time_lt
    path := q.path
    control := control
    measurable_control := q.measurable_control.piecewise hs ref.measurable_control
    continuous_path := q.continuous_path
    state_mem := q.state_mem
    graph_mem := hgraph
    velocity_integrable := q.velocity_integrable.congr_fun_ae hvelocity
    cost_integrable := q.cost_integrable.congr_fun_ae hcost
    integral_law := ?_
    boundary_mem := q.boundary_mem
  }, hstart, hend, rfl, ?_⟩
  · intro a ha b hb hab
    rw [q.integral_law a ha b hb hab]
    have hsub : Ioc a b ⊆ Icc (q.startTime : ℝ) q.endTime :=
      fun _ ht ↦ ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩
    exact integral_congr_ae (ae_mono (Measure.restrict_mono_set volume hsub) hvelocity)
  · change P.terminalCost q.endpointData + _ = P.terminalCost q.endpointData + _
    congr 1
    exact (integral_congr_ae hcost).symm

/-- Clipping the reference atoms gives a feasible truncated reference with
unchanged path and objective. A measurable fallback supplies each replacement
atom outside the radius. -/
theorem exists_frozen_reference (r : ℝ) {fallback : ℝ → U}
    (hf : Measurable fallback)
    (hfgraph : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      (t, ref.path t, fallback t) ∈ P.controlGraph ∧ ‖fallback t‖ ≤ r) :
    ∃ q : FiniteRelaxedAdmissiblePair N
      (P.freezeOutside (finiteRelaxedBoundedTimes ref.control r) ref.control r),
      q.startTime = ref.startTime ∧ q.endTime = ref.endTime ∧ q.path = ref.path ∧
        q.control = truncateFiniteRelaxedControl ref.control fallback r ∧
        q.objective = ref.objective := by
  let s := finiteRelaxedBoundedTimes ref.control r
  let P' := P.freezeOutside s ref.control r
  let control := truncateFiniteRelaxedControl ref.control fallback r
  have hgraph : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      (t, ref.path t, control t) ∈ finiteRelaxedControlGraph N P'.controlGraph := by
    filter_upwards [ref.graph_mem, hfgraph] with t ht hft
    refine ⟨ht.1, ht.2.1, fun i ↦ ?_⟩
    change (t, ref.path t, (control t).2 i) ∈ P.controlGraph ∧ ‖(control t).2 i‖ ≤ r
    by_cases hi : ‖(ref.control t).2 i‖ ≤ r
    · simpa [control, truncateFiniteRelaxedControl, hi] using
        (show (t, ref.path t, (ref.control t).2 i) ∈ P.controlGraph ∧ _ from ⟨ht.2.2 i, hi⟩)
    · simpa [control, truncateFiniteRelaxedControl, hi] using hft
  have hvelocity : (fun t ↦ finiteRelaxedVelocity N P'.dynamics (t, ref.path t, control t))
      =ᵐ[volume.restrict (Icc (ref.startTime : ℝ) ref.endTime)] ref.velocity := by
    filter_upwards [ref.graph_mem] with t ht
    exact congrFun (P.freezeOutside_truncatedReference_fields
      ref.control fallback r t ht.2.1).1 (ref.path t)
  have hcost : (fun t ↦ finiteRelaxedRunningCost N P'.runningCost (t, ref.path t, control t))
      =ᵐ[volume.restrict (Icc (ref.startTime : ℝ) ref.endTime)] ref.cost := by
    filter_upwards [ref.graph_mem] with t ht
    exact congrFun (P.freezeOutside_truncatedReference_fields
      ref.control fallback r t ht.2.1).2 (ref.path t)
  refine ⟨{
    startTime := ref.startTime
    endTime := ref.endTime
    time_lt := ref.time_lt
    path := ref.path
    control := control
    measurable_control := measurable_truncateFiniteRelaxedControl ref.measurable_control hf r
    continuous_path := ref.continuous_path
    state_mem := ref.state_mem
    graph_mem := hgraph
    velocity_integrable := ref.velocity_integrable.congr_fun_ae hvelocity.symm
    cost_integrable := ref.cost_integrable.congr_fun_ae hcost.symm
    integral_law := ?_
    boundary_mem := ref.boundary_mem
  }, rfl, rfl, rfl, rfl, ?_⟩
  · intro a ha b hb hab
    rw [ref.integral_law a ha b hb hab]
    have hsub : Ioc a b ⊆ Icc (ref.startTime : ℝ) ref.endTime :=
      fun _ ht ↦ ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩
    exact integral_congr_ae (ae_mono (Measure.restrict_mono_set volume hsub) hvelocity.symm)
  · change P.terminalCost ref.endpointData + _ = P.terminalCost ref.endpointData + _
    congr 1
    exact integral_congr_ae hcost

/-- Actual optimality for the original fixed-time problem transfers to the
bounded-atom frozen problem. Both comparisons range over actual admissible
pairs, and the reference path and Bolza objective are preserved. -/
theorem exists_frozen_reference_minimizer (r : ℝ) {fallback : ℝ → U}
    (hf : Measurable fallback)
    (hfgraph : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      (t, ref.path t, fallback t) ∈ P.controlGraph ∧ ‖fallback t‖ ≤ r)
    (hstate : ∀ t x y u, (t, x, u) ∈ P.controlGraph → (t, y, u) ∈ P.controlGraph)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair N P,
      q.startTime = ref.startTime → q.endTime = ref.endTime → ref.objective ≤ q.objective) :
    ∃ q : FiniteRelaxedAdmissiblePair N
      (P.freezeOutside (finiteRelaxedBoundedTimes ref.control r) ref.control r),
      q.startTime = ref.startTime ∧ q.endTime = ref.endTime ∧ q.path = ref.path ∧
        q.control = truncateFiniteRelaxedControl ref.control fallback r ∧
        q.objective = ref.objective ∧
        ∀ w : FiniteRelaxedAdmissiblePair N
          (P.freezeOutside (finiteRelaxedBoundedTimes ref.control r) ref.control r),
          w.startTime = ref.startTime → w.endTime = ref.endTime → q.objective ≤ w.objective := by
  obtain ⟨q, hstart, hend, hpath, hcontrol, hcost⟩ := ref.exists_frozen_reference r hf hfgraph
  refine ⟨q, hstart, hend, hpath, hcontrol, hcost, fun w hwstart hwend ↦ ?_⟩
  obtain ⟨w', hw'start, hw'end, _, hw'cost⟩ :=
    ref.exists_original_of_frozen _ (measurableSet_finiteRelaxedBoundedTimes
      ref.measurable_control r) r hstate w hwstart hwend
  rw [hcost, ← hw'cost]
  exact hopt w' hw'start hw'end

end FiniteRelaxedAdmissiblePair




section HamiltonianLimit

variable [MeasurableSpace T]
  [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]

/-- Mask by the bounded reference times and truncate every comparison atom
using an admissible fallback. A uniform integrable Hamiltonian bound on the
original control graph yields convergence of these integrated comparisons. -/
theorem tendsto_integral_truncated_finiteRelaxedHamiltonian
    {μ : Measure T} (Ω : T → Set U)
    (ref u : T → FiniteRelaxedControl N U) (href : Measurable ref) (hu : Measurable u)
    (fallback : ℕ → T → U) (hfb : ∀ n, Measurable (fallback n))
    (hfbmem : ∀ n, ∀ᵐ t ∂μ, fallback n t ∈ Ω t)
    (H : ℕ → T × U → ℝ) (Hlim : T × U → ℝ) (hH : ∀ n, Measurable (H n))
    {M : T → ℝ} (hM : Integrable M μ) (hM0 : ∀ᵐ t ∂μ, 0 ≤ M t)
    (hbound : ∀ n, ∀ᵐ t ∂μ, ∀ w ∈ Ω t, ‖H n (t, w)‖ ≤ M t)
    (hsimplex : ∀ᵐ t ∂μ, (∀ i, 0 ≤ (u t).1 i) ∧ (∑ i, (u t).1 i) = 1)
    (hmem : ∀ᵐ t ∂μ, ∀ i, (u t).2 i ∈ Ω t)
    (hlim : ∀ᵐ t ∂μ, ∀ w ∈ Ω t, Tendsto (fun n ↦ H n (t, w)) atTop (𝓝 (Hlim (t, w)))) :
    Tendsto (fun n : ℕ ↦ ∫ t, (finiteRelaxedBoundedTimes ref n).indicator
      (fun t ↦ ∑ i, (u t).1 i * H n (t, (truncateFiniteRelaxedControl u (fallback n) n t).2 i)) t
      ∂μ) atTop (𝓝 (∫ t, ∑ i, (u t).1 i * Hlim (t, (u t).2 i) ∂μ)) := by
  let trunc (n : ℕ) := truncateFiniteRelaxedControl u (fallback n) n
  let F (n : ℕ) (t : T) := ∑ i, (u t).1 i * H n (t, (trunc n t).2 i)
  have hF (n : ℕ) : Measurable (F n) := by
    have htrunc := measurable_truncateFiniteRelaxedControl hu (hfb n) n
    exact Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hu.fst).mul
      ((hH n).comp (measurable_id.prodMk ((measurable_pi_apply i).comp htrunc.snd)))
  refine tendsto_integral_of_dominated_convergence M (fun n ↦
    ((hF n).indicator (measurableSet_finiteRelaxedBoundedTimes href n)).aestronglyMeasurable)
    hM ?_ ?_
  · intro n
    filter_upwards [hfbmem n, hM0, hbound n, hsimplex, hmem] with t hf hM0t hbt hs ht
    by_cases hgood : t ∈ finiteRelaxedBoundedTimes ref n
    · rw [indicator_of_mem hgood]
      have htrunc (i : Fin N) : (trunc n t).2 i ∈ Ω t := by
        by_cases hi : ‖(u t).2 i‖ ≤ (n : ℝ)
        · simpa [trunc, truncateFiniteRelaxedControl, hi] using ht i
        · simpa [trunc, truncateFiniteRelaxedControl, hi] using hf
      change ‖F n t‖ ≤ M t
      calc
        ‖F n t‖ ≤ ∑ i, ‖(u t).1 i * H n (t, (trunc n t).2 i)‖ := norm_sum_le _ _
        _ ≤ ∑ i, (u t).1 i * M t := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, Real.norm_of_nonneg (hs.1 i)]
          exact mul_le_mul_of_nonneg_left (hbt _ (htrunc i)) (hs.1 i)
        _ = M t := by rw [← Finset.sum_mul, hs.2, one_mul]
    · rwa [indicator_of_notMem hgood, norm_zero]
  · filter_upwards [hmem, hlim] with t ht hlt
    have heq : (fun n : ℕ ↦ (finiteRelaxedBoundedTimes ref n).indicator (F n) t) =ᶠ[atTop]
        (fun n ↦ ∑ i, (u t).1 i * H n (t, (u t).2 i)) := by
      filter_upwards [eventually_mem_finiteRelaxedBoundedTimes ref t,
        eventually_mem_finiteRelaxedBoundedTimes u t] with n hrefn hun
      rw [indicator_of_mem hrefn]
      simp only [F, trunc, truncateFiniteRelaxedControl_eq_of_mem hun]
    apply (tendsto_congr' heq).2
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul (hlt _ (ht i))

end HamiltonianLimit

section AtomLocalization

open TopologicalSpace

/-- An integrated Hamiltonian minimum over finite atomic replacements gives a common
almost-everywhere minimum for every positive-weight atom. -/
theorem ae_minimizing_atoms_of_integral_minimizing
    {Ω U I : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [TopologicalSpace U]
    [SeparableSpace U] [Fintype I] {μ : Measure Ω}
    (H : Ω → U → ℝ) (p : I → Ω → ℝ) (u : I → Ω → U)
    (hu : ∀ i, Measurable (u i))
    (hi : ∀ i v, Measurable v → Integrable (fun t ↦ p i t * H t (v t)) μ)
    (hcont : ∀ᵐ t ∂μ, Continuous (H t))
    (hmin : ∀ v : I → Ω → U, (∀ i, Measurable (v i)) →
      (∫ t, ∑ i, p i t * H t (u i t) ∂μ) ≤ ∫ t, ∑ i, p i t * H t (v i t) ∂μ) :
    ∀ᵐ t ∂μ, ∀ i, 0 < p i t → ∀ w, H t (u i t) ≤ H t w := by
  classical
  have key (i : I) : ∀ᵐ t ∂μ, ∀ w, p i t * H t (u i t) ≤ p i t * H t w := by
    refine ae_hamiltonian_minimizing_of_integral_minimizing
      (fun t w ↦ p i t * H t w) (u i) (hu i) (hi i _ (hu i))
      (fun w ↦ hi i _ measurable_const) ?_ ?_
    · filter_upwards [hcont] with t ht
      exact continuous_const.mul ht
    · intro v hv
      let z := Function.update u i v
      have hz (j : I) : Measurable (z j) := by
        by_cases h : j = i
        · subst j
          simpa [z] using hv
        · simpa [z, Function.update_of_ne h] using hu j
      have h := hmin z hz
      rw [integral_finsetSum _ (fun j _ ↦ hi j _ (hu j)),
          integral_finsetSum _ (fun j _ ↦ hi j _ (hz j))] at h
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h
      have hsame :
          ∑ j ∈ Finset.univ.erase i, ∫ t, p j t * H t (u j t) ∂μ =
          ∑ j ∈ Finset.univ.erase i, ∫ t, p j t * H t (z j t) ∂μ := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [z, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hsame, add_le_add_iff_left] at h
      simpa [z] using h
  filter_upwards [ae_all_iff.2 key] with t ht
  intro i hp w
  exact le_of_mul_le_mul_left (ht i w) hp

end AtomLocalization

end OptimalControl

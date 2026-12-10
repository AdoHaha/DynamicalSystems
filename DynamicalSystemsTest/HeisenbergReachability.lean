/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Control.Geometric.ChowBoundedReachability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# An exact endpoint map for the Heisenberg control fields

The two vector fields are (1, 0, 0) and (0, 1, x) in coordinates (x, y, z).
Their individual flows give a five-segment endpoint map with full range.
The segments use the signed-time reachability relation of the geometric library.
The bracket, rank condition and derivative of the endpoint map are computed
explicitly, so the example also verifies the inputs to the Chow interior theorem.
-/

@[expose] public section

namespace DynamicalSystems.Geometric.Heisenberg

/-- Coordinates on the real Heisenberg control space. -/
abbrev State := ℝ × ℝ × ℝ

/-- The two horizontal control directions in triangular coordinates. -/
def fields : Fin 2 → State → State :=
  ![fun _ ↦ (1, 0, 0), fun p ↦ (0, 1, p.1)]

/-- The state-dependent part of the second horizontal field. -/
private def verticalFromFirst : State →L[ℝ] State :=
  (0 : State →L[ℝ] ℝ).prod
    ((0 : State →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))

/-- The bracket of the two horizontal fields is the vertical coordinate vector. -/
theorem lieBracket_fields (p : State) : lieBracket (fields 0) (fields 1) p = (0, 0, 1) := by
  have h : HasFDerivAt (fields 1) verticalFromFirst p := by
    convert (verticalFromFirst.hasFDerivAt (x := p)).const_add ((0, 1, 0) : State) using 1
    funext x
    simp [fields, verticalFromFirst]
  rw [lieBracket_apply, h.fderiv]
  change verticalFromFirst (1, 0, 0) -
    fderiv ℝ (fun _ : State ↦ ((1, 0, 0) : State)) p (fields 1 p) = (0, 0, 1)
  simp [verticalFromFirst]

/-- At the origin, the two fields and their bracket span the state space. -/
theorem lieAlgebraRankCondition_origin : lieAlgebraRankCondition (Set.range fields) 0 := by
  let D := accessibilityDistribution (Set.range fields) (0 : State)
  change D = ⊤
  rw [eq_top_iff]
  intro p _
  have hx : ((1, 0, 0) : State) ∈ D :=
    mem_accessibilityDistribution_of_mem (Set.mem_range_self (0 : Fin 2)) 0
  have hy : ((0, 1, 0) : State) ∈ D :=
    mem_accessibilityDistribution_of_mem (Set.mem_range_self (1 : Fin 2)) 0
  have hz : ((0, 0, 1) : State) ∈ D := by
    rw [← lieBracket_fields (0 : State)]
    exact mem_accessibilityDistribution_of_mem_lieAlgebra
      (lieAlgebraOf_bracket (mem_lieAlgebraOf (Set.mem_range_self (0 : Fin 2)))
        (mem_lieAlgebraOf (Set.mem_range_self (1 : Fin 2)))) 0
  have hm := D.add_mem (D.add_mem (D.smul_mem p.1 hx) (D.smul_mem p.2.1 hy))
    (D.smul_mem p.2.2 hz)
  simpa [Prod.smul_mk, smul_eq_mul] using hm

/-- Explicit flows along the two individual control directions. -/
def flow : Fin 2 → ℝ → State → State :=
  ![fun t p ↦ (p.1 + t, p.2), fun t p ↦ (p.1, p.2.1 + t, p.2.2 + t * p.1)]

@[simp]
theorem flow_zero (i : Fin 2) (p : State) : flow i 0 p = p := by
  fin_cases i <;> simp [flow]

/-- Every explicit flow segment solves its own control vector field at every time. -/
theorem flow_hasDerivAt (i : Fin 2) (p : State) (t : ℝ) :
    HasDerivAt (fun s ↦ flow i s p) (fields i (flow i t p)) t := by
  fin_cases i
  · change HasDerivAt (fun s : ℝ ↦ (p.1 + s, p.2)) (1, 0, 0) t
    exact ((hasDerivAt_id t).const_add p.1).prodMk (hasDerivAt_const t p.2)
  · change HasDerivAt (fun s : ℝ ↦ (p.1, p.2.1 + s, p.2.2 + s * p.1)) (0, 1, p.1) t
    exact (hasDerivAt_const t p.1).prodMk
      (((hasDerivAt_id t).const_add p.2.1).prodMk
        ((hasDerivAt_mul_const (x := t) p.1).const_add p.2.2))

/-- The first coordinate is raised to one for the vertical displacement,
then returned to zero while the remaining second-coordinate displacement is
applied. The last segment sets the first coordinate. -/
def endpoint (p : State) : State :=
  flow 0 p.1 (flow 1 (p.2.1 - p.2.2) (flow 0 (-1) (flow 1 p.2.2 (flow 0 1 0))))

@[simp]
theorem endpoint_eq (p : State) : endpoint p = p := by
  rcases p with ⟨x, y, z⟩
  simp [endpoint, flow]

/-- The endpoint derivative realizes every coordinate direction, including the bracket. -/
theorem endpoint_hasStrictFDerivAt (p : State) :
    HasStrictFDerivAt endpoint (ContinuousLinearMap.id ℝ State) p := by
  rw [show endpoint = id from funext endpoint_eq]
  exact (ContinuousLinearMap.id ℝ State).hasStrictFDerivAt

/-- The exact endpoint map has full range. -/
theorem range_endpoint : Set.range endpoint = Set.univ := by
  ext p
  simp

/-- The endpoint map is realized by five segments in the library's reachability relation. -/
theorem endpoint_mem_reachable (p : State) :
    endpoint p ∈ reachableByPiecewiseConstant fields 0 := by
  let p₁ := flow 0 1 0
  let p₂ := flow 1 p.2.2 p₁
  let p₃ := flow 0 (-1) p₂
  let p₄ := flow 1 (p.2.1 - p.2.2) p₃
  let pts : Fin 6 → State := ![0, p₁, p₂, p₃, p₄, endpoint p]
  let idx : Fin 5 → Fin 2 := ![0, 1, 0, 1, 0]
  let duration : Fin 5 → ℝ := ![1, p.2.2, -1, p.2.1 - p.2.2, p.1]
  refine ⟨5, pts, idx, rfl, rfl, fun k ↦ ?_⟩
  refine ⟨duration k, fun t ↦ flow (idx k) t (pts k.castSucc),
    flow_zero _ _, ?_, fun t _ ↦ flow_hasDerivAt _ _ _⟩
  fin_cases k <;> rfl

/-- The signed-time orbit of the two individual Heisenberg flows fills the state space. -/
theorem reachable_eq_univ : reachableByPiecewiseConstant fields 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  simpa only [endpoint_eq] using endpoint_mem_reachable p

/-- The concrete flows and bracket computation supply every input to the
library's endpoint-map interior theorem. -/
theorem reachable_interior_nonempty :
    (interior (reachableByPiecewiseConstant fields 0)).Nonempty := by
  let e : (Fin (Module.finrank ℝ State) → ℝ) ≃L[ℝ] State :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have he : endpoint ∘ e = e := funext fun p ↦ endpoint_eq (e p)
  refine chowInterior fields 0 lieAlgebraRankCondition_origin (endpoint ∘ e)
    e.toContinuousLinearMap ?_ ?_ ?_
  · rw [he]
    exact e.toContinuousLinearMap.hasStrictFDerivAt
  · intro p _
    obtain ⟨q, hq⟩ := e.surjective p
    exact ⟨q, hq⟩
  · exact Filter.Eventually.of_forall fun t ↦ endpoint_mem_reachable (e t)

end DynamicalSystems.Geometric.Heisenberg

#print axioms DynamicalSystems.Geometric.Heisenberg.lieBracket_fields
#print axioms DynamicalSystems.Geometric.Heisenberg.lieAlgebraRankCondition_origin
#print axioms DynamicalSystems.Geometric.Heisenberg.reachable_eq_univ
#print axioms DynamicalSystems.Geometric.Heisenberg.reachable_interior_nonempty

open scoped Topology ContDiff BigOperators

namespace DynamicalSystems.Geometric.Heisenberg

private theorem smooth_fields (i : Fin 2) : ContDiff ℝ ∞ (fields i) := by
  fin_cases i
  · exact contDiff_const
  · change ContDiff ℝ ∞ (fun p : State ↦ ((0, 1, p.1) : State))
    exact contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst)

theorem origin_has_reachable_neighborhood_by_rank :
    reachableByPiecewiseConstant fields (0 : State) ∈ 𝓝 0 :=
  ChowOrbit.reachable_nhds_of_larc fields 0 smooth_fields lieAlgebraRankCondition_origin

/-- The noncommuting horizontal fields join nearby states within a half unit of
physical time with ℓ¹ control bound one third. This exercises the time-budget
construction and the rescaling of its measurable control. -/
theorem heisenberg_locally_controllable_with_small_time_and_control_bound :
    ∃ s ∈ 𝓝 (0 : State), ∀ p ∈ s, ∀ q ∈ s,
      ∃ (u : ℝ → Fin 2 → ℝ) (γ : ℝ → State) (joins : Finset ℝ),
        Measurable u ∧ (∀ t, ∑ i, |u t i| ≤ 1 / 3) ∧
          ContinuousOn γ (Set.Icc 0 (1 / 2)) ∧ γ 0 = p ∧ γ (1 / 2) = q ∧
          ∀ t ∈ Set.Ioo 0 (1 / 2), t ∉ joins →
            (∀ᶠ s in 𝓝 t, u s = u t) ∧
              HasDerivAt γ (ChowOrbit.controlledField fields (u t) (γ t)) t := by
  obtain ⟨s, hs, hp⟩ := ChowOrbit.locally_controllable_in_time_with_control_bound fields 0
    smooth_fields lieAlgebraRankCondition_origin (T := 1 / 2) (r := 1 / 3)
    (by norm_num) (by norm_num)
  exact ⟨s, hs, fun p hp' q hq ↦ (hp p hp' q hq).exists_trajectory ⟨0, by simp⟩⟩

#print axioms heisenberg_locally_controllable_with_small_time_and_control_bound

end DynamicalSystems.Geometric.Heisenberg

#print axioms ChowOrbit.reachable_nhds_of_larc
#print axioms ChowOrbit.reachable_eq_univ_of_everywhere_larc
#print axioms DynamicalSystems.Geometric.Heisenberg.origin_has_reachable_neighborhood_by_rank

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedBolzaMayerLift
public import DynamicalSystems.OptimalControl.ContinuousTime.SignedMixtureMayerComparison
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Finite relaxed Bolza comparison simplexes

A signed affine field is a genuine admissible finite relaxed control on the
positive simplex. Concatenation and measurable support reduction allow a
reference optimal at the Carathéodory support size to compare with all such
mixture solutions.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology Interval RealInnerProductSpace ContDiff
open DynamicalSystems

namespace OptimalControl

variable {E M U K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U] [DecidableEq K]

namespace FiniteRelaxedBolzaData

/-- The state-and-running-cost field induced by a complete finite relaxed law. -/
noncomputable def mayerLawField {N : ℕ} (P : FiniteRelaxedBolzaData E U)
    (u : ℝ → FiniteRelaxedControl N U) (t : ℝ) (z : BolzaMayerState E) : BolzaMayerState E :=
  P.mayerVelocity t z (u t)

/-- Vary the law by replacing a portion of the reference with another law. -/
noncomputable def mayerLawDifference {N : ℕ} (P : FiniteRelaxedBolzaData E U)
    (v u : ℝ → FiniteRelaxedControl N U) (t : ℝ) (z : BolzaMayerState E) : BolzaMayerState E :=
  P.mayerLawField u t z - P.mayerLawField v t z

end FiniteRelaxedBolzaData

namespace FiniteRelaxedAdmissiblePair

variable {P : FiniteRelaxedBolzaData E U}
  (ref : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P)

set_option maxHeartbeats 800000 in
-- Elaborating the concatenated support index and lifted trajectory requires extra reductions.
/-- Positive simplex solutions satisfy the true Bolza cost comparison.
Their larger finite controls are admissible and reduce back to the original
support size with the same path and objective. -/
theorem signedMixtureMayer_comparison (I : Finset K)
    (u : I → ℝ → FiniteRelaxedControl (Module.finrank ℝ (E × ℝ) + 1) U)
    (hu : ∀ i, Measurable (u i))
    (hgraphs : ∀ i, ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      (t, ref.path t, u i t) ∈ finiteRelaxedControlGraph _ P.controlGraph)
    (hstateGraph : ∀ t x y v, (t, x, v) ∈ P.controlGraph → (t, y, v) ∈ P.controlGraph)
    (hf : Measurable P.dynamics) (hc : Measurable P.runningCost)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P,
      q.startTime = ref.startTime → q.endTime = ref.endTime → ref.objective ≤ q.objective)
    (r : ℝ) (hr : 0 < r)
    (htube : ∀ t ∈ Icc (ref.startTime : ℝ) ref.endTime, ∀ x ∈ Metric.ball (ref.path t) r,
      (t, x) ∈ P.stateDomain)
    (G : BolzaMayerState E × BolzaMayerState E → M)
    (hlevel : ∀ z₀ z₁, G (z₀, z₁) =
      G (ref.mayerReference ⟨ref.startTime, left_mem_Icc.mpr ref.time_lt.le⟩,
        ref.mayerReference ⟨ref.endTime, right_mem_Icc.mpr ref.time_lt.le⟩) →
      ((ref.startTime : ℝ), z₀.fst, (ref.endTime : ℝ), z₁.fst) ∈ P.boundary)
    (η : K → BolzaMayerState E)
    (hint : ∀ (i : Option I) (z : ℝ → BolzaMayerState E), Continuous z →
      IntervalIntegrable (fun t ↦ P.mayerVelocity t (z t)
        (i.elim ref.control u t)) volume ref.startTime ref.endTime) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let hab := ref.time_lt.le
    let γ := ref.mayerReference
    let q := (γ ⟨a, left_mem_Icc.mpr hab⟩, γ ⟨b, right_mem_Icc.mpr hab⟩)
    let initial := signedMixtureInitial I q.1 η
    let F := P.mayerLawField ref.control
    let V := fun i : I ↦ P.mayerLawDifference ref.control (u i)
    let Φ := P.mayerObjective a b
    ∀ᶠ p : EuclideanSpace ℝ I × C(Icc a b, BolzaMayerState E) in 𝓝 (0, γ),
      p.1 ∈ EndpointFamily.comparisonSimplex I →
      IsCaratheodorySolutionOn (fun s ↦ p.2 (projIcc a b hab s))
        (fun s x ↦ F s x + ∑ i : I, EuclideanSpace.proj i p.1 • V i s x)
        a (initial p.1) (Icc a b) →
      G (initial p.1, p.2 ⟨b, right_mem_Icc.mpr hab⟩) = G q →
      Φ q ≤ Φ (initial p.1, p.2 ⟨b, right_mem_Icc.mpr hab⟩) := by
  classical
  intro a b hab γ q initial F V Φ
  have hnear : ∀ᶠ p : EuclideanSpace ℝ I × C(Icc a b, BolzaMayerState E) in 𝓝 (0, γ),
      p.2 ∈ Metric.ball γ r :=
    continuous_snd.continuousAt (Metric.ball_mem_nhds γ hr)
  filter_upwards [hnear] with p hp hθ hsol hG
  let z (t : ℝ) := p.2 (projIcc a b hab t)
  let w (i : Option I) := i.elim (1 - ∑ j : I, EuclideanSpace.proj j p.1)
    (fun j ↦ EuclideanSpace.proj j p.1)
  let v (i : Option I) := i.elim ref.control u
  let control := concatRelaxedControls w v
  obtain ⟨hw, hsum⟩ := EndpointFamily.comparisonSimplex_coordinates I hθ
  have hw₀ (i : Option I) : 0 ≤ w i := by
    cases i with
    | none => exact sub_nonneg.mpr hsum
    | some i => exact hw i
  have hwsum : ∑ i, w i = 1 := by
    simp [Fintype.sum_option, w]
  have hfield (t : ℝ) (x : BolzaMayerState E) :
      P.mayerVelocity t x (control t) = F t x + ∑ i : I, EuclideanSpace.proj i p.1 • V i t x := by
    rw [P.mayerVelocity_concatRelaxedControls]
    simp only [Fintype.sum_option, w, v, Option.elim, F, V,
      FiniteRelaxedBolzaData.mayerLawDifference, FiniteRelaxedBolzaData.mayerLawField,
      sub_smul, smul_sub, Finset.sum_sub_distrib,
      Finset.sum_smul, one_smul]
    abel
  have hc' : Measurable control := measurable_concatRelaxedControls w fun i ↦
    i.rec ref.measurable_control hu
  have hgraph : ∀ᵐ t ∂volume.restrict (Icc a b),
      (t, (z t).fst, control t) ∈ finiteRelaxedControlGraph _ P.controlGraph := by
    filter_upwards [ref.graph_mem, ae_all_iff.2 hgraphs] with t href hi
    refine concatRelaxedControls_graph hw₀ hwsum ?_
    have hgraph (i : Option I) :
        (t, ref.path t, v i t) ∈ finiteRelaxedControlGraph _ P.controlGraph :=
      i.rec href hi
    exact fun i ↦ ⟨(hgraph i).1, (hgraph i).2.1, fun k ↦ hstateGraph _ _ _ _ ((hgraph i).2.2 k)⟩
  have hstate (t : ℝ) (ht : t ∈ Icc a b) : (t, (z t).fst) ∈ P.stateDomain := by
    apply htube t ht
    have hdist : dist (p.2 ⟨t, ht⟩) (γ ⟨t, ht⟩) < r :=
      (ContinuousMap.dist_apply_le_dist (x := ⟨t, ht⟩)).trans_lt hp
    have hs := (WithLp.dist_fst_le (p.2 ⟨t, ht⟩) (γ ⟨t, ht⟩)).trans_lt hdist
    change dist (z t).fst (ref.path t) < r
    have heq : z t = p.2 ⟨t, ht⟩ := congrArg p.2 (projIcc_of_mem hab ht)
    rw [heq]
    exact hs
  have hz : Continuous z := p.2.continuous.comp continuous_projIcc
  have hI : IntervalIntegrable (fun t ↦ P.mayerVelocity t (z t) (control t)) volume a b := by
    simp only [control, P.mayerVelocity_concatRelaxedControls]
    have hi (i : Option I) :
        IntervalIntegrable (fun t ↦ w i • P.mayerVelocity t (z t) (v i t)) volume a b :=
      (hint i z hz).continuousOn_smul continuousOn_const
    have heq : (fun t ↦ ∑ j : Option I, w j • P.mayerVelocity t (z t) (v j t)) =
        ∑ j : Option I, fun t ↦ w j • P.mayerVelocity t (z t) (v j t) := by
      funext t
      exact (Finset.sum_apply t Finset.univ
        (fun j : Option I ↦ fun s : ℝ ↦ w j • P.mayerVelocity s (z s) (v j s))).symm
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ (fun i _ ↦ hi i)
  have hz₀ : z a = initial p.1 := hsol.initial (left_mem_Icc.mpr hab)
  have hz₁ : z b = p.2 ⟨b, right_mem_Icc.mpr hab⟩ := by
    rw [show z b = p.2 (projIcc a b hab b) by rfl, projIcc_of_mem hab (right_mem_Icc.mpr hab)]
  have hs : IsCaratheodorySolutionOn z (fun t x ↦ P.mayerVelocity t x (control t))
      a (z a) (Icc a b) := by
    simpa only [hfield, hz₀] using hsol
  have hend : (a, (z a).fst, b, (z b).fst) ∈ P.boundary :=
    hlevel _ _ (by simpa only [hz₀, hz₁] using hG)
  have hN : 0 < Fintype.card (Option I × Fin (Module.finrank ℝ (E × ℝ) + 1)) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    positivity
  have h := ref.mayerObjective_le_of_optimal_support_bound hopt hf hc hN hz hc'
    hstate hgraph hend hI hs
  change ref.objective ≤ Φ (z a, z b) at h
  rw [hz₀, hz₁] at h
  have hbase : Φ q = ref.objective := ref.mayerReference_objective
  rwa [hbase]


section BoundedPMP

variable [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]

/-- A measurable finite relaxed law that satisfies the control graph along
the reference. State-independent control graphs keep these laws admissible
when the trajectory is varied. -/
structure MayerComparisonLaw where
  control : ℝ → FiniteRelaxedControl (Module.finrank ℝ (E × ℝ) + 1) U
  measurable_control : Measurable control
  graph_mem : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
    (t, ref.path t, control t) ∈ finiteRelaxedControlGraph _ P.controlGraph

/-- The nominal control is one of the comparison laws. -/
def mayerComparisonReference : ref.MayerComparisonLaw :=
  ⟨ref.control, ref.measurable_control, ref.graph_mem⟩

set_option maxHeartbeats 1000000 in
-- The signed-family construction elaborates operators on the Hilbert product and path space.
set_option maxSynthPendingDepth 20 in
/-- The fixed-horizon relaxed Bolza minimum gives the Mayer adjoint and
Hamiltonian inequalities. The local derivative envelope is imposed only
on the fields of the measurable admissible laws. The simplex trajectories
which enter the multiplier proof are built from the true Bolza problem. -/
theorem exists_mayerPMP_of_bolzaMinimum
    (hstateGraph : ∀ t x y v, (t, x, v) ∈ P.controlGraph → (t, y, v) ∈ P.controlGraph)
    (hf : Measurable P.dynamics) (hc : Measurable P.runningCost)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P,
      q.startTime = ref.startTime → q.endTime = ref.endTime → ref.objective ≤ q.objective)
    (r : ℝ) (hr : 0 < r)
    (htube : ∀ t ∈ Icc (ref.startTime : ℝ) ref.endTime, ∀ x ∈ Metric.ball (ref.path t) r,
      (t, x) ∈ P.stateDomain)
    (D : ref.MayerComparisonLaw → ℝ → BolzaMayerState E →
      BolzaMayerState E →L[ℝ] BolzaMayerState E)
    (hint : ∀ l : ref.MayerComparisonLaw, ∀ z : ℝ → BolzaMayerState E, Continuous z →
      IntervalIntegrable (fun t ↦ P.mayerLawField l.control t (z t)) volume
        ref.startTime ref.endTime)
    (hDint : ∀ l : ref.MayerComparisonLaw, ∀ z : ℝ → BolzaMayerState E, Continuous z →
      IntervalIntegrable (fun t ↦ D l t (z t)) volume ref.startTime ref.endTime)
    (B : ℝ → ℝ) (hB : IntervalIntegrable B volume ref.startTime ref.endTime)
    (hB₀ : 0 ≤ᵐ[volume.restrict (Ioc (ref.startTime : ℝ) (ref.endTime : ℝ))] B)
    (hC : ∀ l : ref.MayerComparisonLaw,
      ∀ᵐ t ∂volume.restrict (Ioc (ref.startTime : ℝ) (ref.endTime : ℝ)),
      let z := ref.mayerReference (projIcc (ref.startTime : ℝ) (ref.endTime : ℝ) ref.time_lt.le t)
      let W := Metric.ball z r
      ContinuousOn (D l t) W ∧ ∀ x ∈ W,
        HasFDerivAt (P.mayerLawField l.control t) (D l t x) x ∧
        ‖D l t x‖ ≤ B t ∧ ‖P.mayerLawField l.control t x‖ ≤ B t)
    (G : BolzaMayerState E × BolzaMayerState E → M)
    (DΦ : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] ℝ)
    (DG : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] M)
    (hlevel : ∀ z₀ z₁, G (z₀, z₁) =
      G (ref.mayerReference ⟨ref.startTime, left_mem_Icc.mpr ref.time_lt.le⟩,
        ref.mayerReference ⟨ref.endTime, right_mem_Icc.mpr ref.time_lt.le⟩) →
      ((ref.startTime : ℝ), z₀.fst, (ref.endTime : ℝ), z₁.fst) ∈ P.boundary)
    (hregular : Function.Surjective DG) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let hab := ref.time_lt.le
    let γ := ref.mayerReference
    let x := fun t ↦ γ (projIcc a b hab t)
    let q := (γ ⟨a, left_mem_Icc.mpr hab⟩, γ ⟨b, right_mem_Icc.mpr hab⟩)
    let Φ := P.mayerObjective a b
    let A := fun t ↦ D ref.mayerComparisonReference t (x t)
    ContDiffAt ℝ 1 Φ q → ContDiffAt ℝ 1 G q →
    HasFDerivAt Φ DΦ q → HasFDerivAt G DG q →
    ∃ (c : ℝ) (p : ℝ → BolzaMayerState E), 0 ≤ c ∧ Continuous p ∧
      (c ≠ 0 ∨ p a ≠ 0 ∨ p b ≠ 0) ∧
      IntervalIntegrable (fun t ↦ (A t).adjoint (p t)) volume a b ∧
      (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s)) ∧
      (∀ z, DG z = 0 → ⟪p a, z.1⟫ - ⟪p b, z.2⟫ = c * DΦ z) ∧
      ∀ l : ref.MayerComparisonLaw,
        (∫ t in a..b, ⟪p t, P.mayerLawDifference ref.control l.control t (x t)⟫) ≤ 0 := by
  classical
  intro a b hab γ x q Φ A hΦ hG hΦ' hG'
  let Y := BolzaMayerState E
  let L := ref.MayerComparisonLaw
  let l₀ := ref.mayerComparisonReference
  let law : Y ⊕ L → L := Sum.elim (fun _ ↦ l₀) id
  let F := P.mayerLawField ref.control
  let V (i : Y ⊕ L) := P.mayerLawDifference ref.control (law i).control
  let DV (i : Y ⊕ L) t z := D (law i) t z - D l₀ t z
  let d (i : Y ⊕ L) t := V i t (x t)
  have hx : Continuous x := γ.continuous.comp continuous_projIcc
  have hD₀ : IntervalIntegrable A volume a b := hDint l₀ x hx
  have hF (w : C(Icc a b, Y)) :
      IntervalIntegrable (fun s ↦ F s (w (projIcc a b hab s))) volume a b :=
    hint l₀ _ (w.continuous.comp continuous_projIcc)
  have hV (i : Y ⊕ L) (w : C(Icc a b, Y)) :
      IntervalIntegrable (fun s ↦ V i s (w (projIcc a b hab s))) volume a b :=
    (hint (law i) _ (w.continuous.comp continuous_projIcc)).sub (hF w)
  have hDV (i : Y ⊕ L) (w : C(Icc a b, Y)) :
      IntervalIntegrable (fun s ↦ DV i s (w (projIcc a b hab s))) volume a b :=
    (hDint (law i) _ (w.continuous.comp continuous_projIcc)).sub
      (hDint l₀ _ (w.continuous.comp continuous_projIcc))
  have hd₀ (y : Y) (t : ℝ) : d (Sum.inl y) t = 0 := by
    change F t (x t) - F t (x t) = 0
    exact sub_self _
  apply exists_freeInitialMayerPMP_of_caratheodoryData hab hD₀ q Φ G DΦ DG
    hΦ hG hΦ' hG' hregular d (fun i ↦ hV i γ) (fun y ↦ funext (hd₀ y))
  intro η _ I
  refine signedMixtureMayerComparison hab I γ F V (D l₀) DV Φ G η ?_
    hF (fun i ↦ hV i) (fun w ↦ hDint l₀ _ (w.continuous.comp continuous_projIcc))
    (fun i ↦ hDV i) r hr (fun t ↦ B t + B t) (hB.add hB)
    (hB₀.mono fun _ ht ↦ add_nonneg ht ht) ?_ ?_
  · have hleft : x a = γ ⟨a, left_mem_Icc.mpr hab⟩ :=
      congrArg γ (projIcc_of_mem hab (left_mem_Icc.mpr hab))
    rw [← hleft]
    exact ref.mayerReference_solution.2
  · have hCi := ae_all_iff.2 (fun i : I ↦ hC (law i))
    filter_upwards [hC l₀, hCi, hB₀] with t h₀ hi hb
    refine ⟨h₀.1, fun z hz ↦ ⟨(h₀.2 z hz).1, (h₀.2 z hz).2.1.trans (le_add_of_nonneg_right hb)⟩,
      fun i ↦ ⟨(hi i).1.sub h₀.1, fun z hz ↦ ?_⟩⟩
    exact ⟨((hi i).2 z hz).1.sub (h₀.2 z hz).1,
      (norm_sub_le _ _).trans (add_le_add ((hi i).2 z hz).2.1 (h₀.2 z hz).2.1),
      (norm_sub_le _ _).trans (add_le_add ((hi i).2 z hz).2.2 (h₀.2 z hz).2.2)⟩
  · exact ref.signedMixtureMayer_comparison I (fun i ↦ (law i).control)
      (fun i ↦ (law i).measurable_control) (fun i ↦ (law i).graph_mem)
      hstateGraph hf hc hopt r hr htube G hlevel (fun i ↦ η i a)
      (fun i ↦ i.rec (hint l₀) (fun j ↦ hint (law j)))

end BoundedPMP

end FiniteRelaxedAdmissiblePair

end OptimalControl

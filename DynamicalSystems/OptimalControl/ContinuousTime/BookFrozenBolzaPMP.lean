/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FrozenLocalBolzaAnalytic
public import DynamicalSystems.OptimalControl.ContinuousTime.FrozenBolzaPhysicalPMP
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Unbounded relaxed Bolza necessity from local atomic estimates

The spatial localization and the integrable cutoff bounds implement the
truncation proof of Berkovitz and Medhin, §7.8. Smoothness is explicit on a
common full-measure set of times for the admissible controls. The control
graph may be unbounded.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff NNReal RealInnerProductSpace
open DynamicalSystems

namespace OptimalControl

variable {E M U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]

local notation "Y" => BolzaMayerState E
local notation "N" => (Module.finrank ℝ (E × ℝ) + 1)

set_option maxSynthPendingDepth 20 in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ M] [NormedAddCommGroup U] [BorelSpace U] in
/-- The physical endpoint chart is unchanged by the free accumulated-cost
coordinate. The derivative of the added terminal cost is its signed
increment, independently of the starting value of that coordinate. -/
theorem frozenBolzaEndpointData_of_physical
    {P : FiniteRelaxedBolzaData E U} (q : FiniteRelaxedAdmissiblePair N P)
    (H : E × E → M) (g' : (E × E) →L[ℝ] ℝ) (H' : (E × E) →L[ℝ] M)
    (hlevel : ∀ x₀ x₁, H (x₀, x₁) = H (q.path q.startTime, q.path q.endTime) →
      ((q.startTime : ℝ), x₀, (q.endTime : ℝ), x₁) ∈ P.boundary) :
    let g (v : E × E) := P.terminalCost (q.startTime, v.1, q.endTime, v.2)
    let e := (q.path q.startTime, q.path q.endTime)
    ContDiffAt ℝ 1 g e → ContDiffAt ℝ 1 H e →
    HasFDerivAt g g' e → HasFDerivAt H H' e →
    FrozenBolzaEndpointData q (H ∘ bolzaPhysicalEndpoints)
      (g'.comp bolzaPhysicalEndpoints + bolzaCostIncrement) (H'.comp bolzaPhysicalEndpoints) := by
  intro g e hg hH hg' hH'
  let Q : Y × Y :=
    (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
      q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩)
  have he : bolzaPhysicalEndpoints Q = e := by
    change ((Q.1).fst, (Q.2).fst) = e
    simp only [Q, e, q.mayerReference_fst]
  have hgQ : ContDiffAt ℝ 1 g (bolzaPhysicalEndpoints Q) := he ▸ hg
  have hHQ : ContDiffAt ℝ 1 H (bolzaPhysicalEndpoints Q) := he ▸ hH
  have hgQ' : HasFDerivAt g g' (bolzaPhysicalEndpoints Q) := he ▸ hg'
  have hHQ' : HasFDerivAt H H' (bolzaPhysicalEndpoints Q) := he ▸ hH'
  have hL : HasFDerivAt (fun z : Y × Y ↦ bolzaPhysicalEndpoints z)
      bolzaPhysicalEndpoints Q := (bolzaPhysicalEndpoints (E := E)).hasFDerivAt
  have hLsm : ContDiffAt ℝ 1 (fun z : Y × Y ↦ bolzaPhysicalEndpoints z) Q :=
    (bolzaPhysicalEndpoints (E := E)).contDiff.contDiffAt
  refine ⟨?_, ?_, hHQ.comp Q hLsm, ?_,
    hHQ'.comp Q hL⟩
  · intro z₀ z₁ hz
    change H (z₀.fst, z₁.fst) = H (bolzaPhysicalEndpoints Q) at hz
    rw [he] at hz
    exact hlevel _ _ hz
  · change ContDiffAt ℝ 1 (fun z : Y × Y ↦ g (bolzaPhysicalEndpoints z) + bolzaCostIncrement z) Q
    exact (hgQ.comp Q hLsm).add (bolzaCostIncrement (E := E)).contDiff.contDiffAt
  · change HasFDerivAt (fun z : Y × Y ↦ g (bolzaPhysicalEndpoints z) + bolzaCostIncrement z)
      (g'.comp bolzaPhysicalEndpoints + bolzaCostIncrement) Q
    exact (hgQ'.comp Q hL).add (bolzaCostIncrement (E := E)).hasFDerivAt


set_option maxSynthPendingDepth 20 in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ M] [NormedAddCommGroup U] [BorelSpace U] in
/-- Lift the physical endpoint derivatives and nearby continuity of the
boundary chart to the Mayer formulation with an accumulated-cost coordinate. -/
theorem frozenBolzaNominalEndpointData_of_physical
    {P : FiniteRelaxedBolzaData E U} (q : FiniteRelaxedAdmissiblePair N P)
    (H : E × E → M) (g' : (E × E) →L[ℝ] ℝ) (H' : (E × E) →L[ℝ] M)
    (hlevel : ∀ x₀ x₁, H (x₀, x₁) = H (q.path q.startTime, q.path q.endTime) →
      ((q.startTime : ℝ), x₀, (q.endTime : ℝ), x₁) ∈ P.boundary) :
    let g (v : E × E) := P.terminalCost (q.startTime, v.1, q.endTime, v.2)
    let e := (q.path q.startTime, q.path q.endTime)
    (∃ ρ > 0, ContinuousOn H (Metric.ball e ρ)) →
    HasFDerivAt g g' e → HasFDerivAt H H' e →
    FrozenBolzaNominalEndpointData q (H ∘ bolzaPhysicalEndpoints)
      (g'.comp bolzaPhysicalEndpoints + bolzaCostIncrement) (H'.comp bolzaPhysicalEndpoints) := by
  intro g e hH hg' hH'
  let Q : Y × Y :=
    (q.mayerReference ⟨q.startTime, left_mem_Icc.mpr q.time_lt.le⟩,
      q.mayerReference ⟨q.endTime, right_mem_Icc.mpr q.time_lt.le⟩)
  have he : bolzaPhysicalEndpoints Q = e := by
    change ((Q.1).fst, (Q.2).fst) = e
    simp only [Q, e, q.mayerReference_fst]
  have hgQ' : HasFDerivAt g g' (bolzaPhysicalEndpoints Q) := he ▸ hg'
  have hHQ' : HasFDerivAt H H' (bolzaPhysicalEndpoints Q) := he ▸ hH'
  have hL : HasFDerivAt (fun z : Y × Y ↦ bolzaPhysicalEndpoints z)
      bolzaPhysicalEndpoints Q := (bolzaPhysicalEndpoints (E := E)).hasFDerivAt
  refine ⟨?_, ?_, ?_, hHQ'.comp Q hL⟩
  · intro z₀ z₁ hz
    change H (z₀.fst, z₁.fst) = H (bolzaPhysicalEndpoints Q) at hz
    rw [he] at hz
    exact hlevel _ _ hz
  · obtain ⟨ρ, hρ, hcont⟩ := hH
    have hnear : ∀ᶠ z in 𝓝 Q, bolzaPhysicalEndpoints z ∈ Metric.ball e ρ := by
      have hb : Metric.ball e ρ ∈ 𝓝 (bolzaPhysicalEndpoints Q) :=
        he ▸ Metric.ball_mem_nhds e hρ
      exact (bolzaPhysicalEndpoints (E := E)).continuous.continuousAt.eventually hb
    obtain ⟨r, hr, hmaps⟩ := Metric.eventually_nhds_iff_ball.mp hnear
    exact ⟨r, hr, hcont.comp (bolzaPhysicalEndpoints (E := E)).continuous.continuousOn hmaps⟩
  · change HasFDerivAt (fun z : Y × Y ↦ g (bolzaPhysicalEndpoints z) + bolzaCostIncrement z)
      (g'.comp bolzaPhysicalEndpoints + bolzaCostIncrement) Q
    exact (hgQ'.comp Q hL).add (bolzaCostIncrement (E := E)).hasFDerivAt

set_option maxHeartbeats 1300000 in
-- The proof assembles localized state, cutoff, endpoint, and projection data.
set_option maxSynthPendingDepth 20 in
/-- Fixed-horizon relaxed optimality yields a nonzero lifted adjoint and
the Hamiltonian comparison on the original unbounded control graph.
The estimates are on atomic fields on one bounded open neighborhood of
the reference. The nominal estimate is obtained from the spatial
Lipschitz bound and the bound along the reference, so only the cutoff
atomic fields need a supplied local derivative envelope. The first
spatial derivatives can be discontinuous. The terminal objective and
constraint chart are differentiated at the nominal endpoints alone. -/
theorem exists_integratedBolzaPMP_of_bolzaMinimum_localAtomicBounds_nominal
    {P : FiniteRelaxedBolzaData E U} (ref : FiniteRelaxedAdmissiblePair N P)
    {Ω : ℝ → Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair N P, q.startTime = ref.startTime →
      q.endTime = ref.endTime → ref.objective ≤ q.objective)
    {K : Set E} (hK : IsOpen K) (hKbounded : Bornology.IsBounded K) (ρ : ℝ) (hρ : 0 < ρ)
    (htube : ∀ t ∈ Icc (ref.startTime : ℝ) ref.endTime, ∀ x ∈ Metric.ball (ref.path t) ρ,
      (t, x) ∈ P.stateDomain ∧ x ∈ K)
    (hf : Measurable P.dynamics) (hc : Measurable P.runningCost)
    (D : ℝ × E × U → E →L[ℝ] Y) (hD : Measurable D)
    (hDeriv : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      ∀ u ∈ Ω t, ∀ x ∈ K, HasFDerivAt (fun y ↦ P.bolzaStateField (t, y, u)) (D (t, x, u)) x)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {fallback : ℕ → ℝ → U} (hfb : ∀ n, Measurable (fallback n))
    (hfbmem : ∀ n, ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      fallback n t ∈ Ω t ∧ ‖fallback n t‖ ≤ r n)
    (hCutBounds : ∀ n, ∃ B : ℝ → ℝ, IntegrableOn B (Icc (ref.startTime : ℝ) ref.endTime) ∧
      0 ≤ᵐ[volume.restrict (Icc (ref.startTime : ℝ) ref.endTime)] B ∧
      ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
        ∀ x ∈ K, ∀ u ∈ Ω t, ‖u‖ ≤ r n →
          ‖P.bolzaStateField (t, x, u)‖ ≤ B t ∧ ‖D (t, x, u)‖ ≤ B t)
    {Mref : ℝ → ℝ} (hMref : IntegrableOn Mref (Icc (ref.startTime : ℝ) ref.endTime))
    (hM0 : 0 ≤ᵐ[volume.restrict (Icc (ref.startTime : ℝ) ref.endTime)] Mref)
    (hM : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      ∀ u ∈ Ω t, ‖P.bolzaStateField (t, ref.path t, u)‖ ≤ Mref t)
    {Λ : ℝ → ℝ≥0}
    (hΛ : IntegrableOn (fun t ↦ (Λ t : ℝ)) (Icc (ref.startTime : ℝ) ref.endTime))
    (hLip : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      ∀ i, LipschitzOnWith (Λ t) (fun x ↦ P.bolzaStateField (t, x, (ref.control t).2 i)) K)
    (H : E × E → M) (g' : (E × E) →L[ℝ] ℝ) (H' : (E × E) →L[ℝ] M)
    (hlevel : ∀ x₀ x₁, H (x₀, x₁) = H (ref.path ref.startTime, ref.path ref.endTime) →
      ((ref.startTime : ℝ), x₀, (ref.endTime : ℝ), x₁) ∈ P.boundary)
    (hregular : Function.Surjective H') :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let hab := ref.time_lt.le
    let g (v : E × E) := P.terminalCost (a, v.1, b, v.2)
    let e := (ref.path a, ref.path b)
    let ξ := fun t ↦ ref.path (projIcc a b hab t)
    let A := bolzaNominalDerivative D ξ ref.control
    let Dnom (t : ℝ) := ∑ i, (ref.control t).1 i • D (t, ξ t, (ref.control t).2 i)
    let Aphys (t : ℝ) := (WithLp.fstL (p := 2) ℝ E ℝ).comp (Dnom t)
    let Lx (t : ℝ) := (WithLp.sndL (p := 2) ℝ E ℝ).comp (Dnom t)
    let f := fun z : ℝ × U ↦ P.bolzaStateField (z.1, ξ z.1, z.2)
    (∃ σ > 0, ContinuousOn H (Metric.ball e σ)) →
    HasFDerivAt g g' e → HasFDerivAt H H' e →
    ∃ p : C(Icc a b, Y),
      (p ⟨a, left_mem_Icc.mpr hab⟩, p ⟨b, right_mem_Icc.mpr hab⟩) ∈
        bolzaMayerMultiplierEndpoints (g'.comp bolzaPhysicalEndpoints + bolzaCostIncrement)
          (H'.comp bolzaPhysicalEndpoints) ∧
      (∀ t, p t ≠ 0) ∧
      (∀ t : Icc a b, p t = p ⟨a, left_mem_Icc.mpr hab⟩ +
        ∫ s in a..(t : ℝ), (-(A s).adjoint) (p (projIcc a b hab s))) ∧
      (∀ (v : ℝ → FiniteRelaxedControl N U), Measurable v →
        (∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1) →
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t) →
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f ref.control t⟫) ≤
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f v t⟫)) ∧
      IsFiniteRelaxedBolzaMaximumPrinciple ref Ω Aphys Lx g' H' (-(p (projIcc a b hab a)).snd)
        (fun t ↦ bolzaMaximizingStateCovector (p (projIcc a b hab t))) := by
  classical
  intro a b hab g e ξ A Dnom Aphys Lx f hH hg' hH'
  let x₀ := ref.path a
  have hrefK (t : ℝ) (ht : t ∈ Icc a b) : ref.path t ∈ K :=
    (htube t ht _ (Metric.mem_ball_self hρ)).2
  have hx₀ : x₀ ∈ K := hrefK a (left_mem_Icc.mpr hab)
  let P' := P.localizeState K x₀
  let q : FiniteRelaxedAdmissiblePair N P' := ref.localizeState (x₀ := x₀) hrefK
  let G := H ∘ (bolzaPhysicalEndpoints (E := E))
  let DΦ := g'.comp (bolzaPhysicalEndpoints (E := E)) + bolzaCostIncrement
  let DG := H'.comp (bolzaPhysicalEndpoints (E := E))
  have hξeq (t : ℝ) (ht : t ∈ Icc a b) : ξ t = ref.path t :=
    congrArg (fun w : Icc a b ↦ ref.path w) (projIcc_of_mem hab ht)
  have hξK (t : ℝ) : ξ t ∈ K := hrefK _ (projIcc a b hab t).property
  have hξc : Continuous ξ :=
    (continuousOn_iff_continuous_domRestrict.1 ref.continuous_path).comp continuous_projIcc
  have hRef : ∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (ref.control t).1 i) ∧
      (∑ i, (ref.control t).1 i) = 1 ∧ ∀ i, (ref.control t).2 i ∈ Ω t :=
    ref.graph_mem.mono fun t ht ↦ ⟨ht.1, ht.2.1, fun i ↦ (hΩ _ _ _).1 (ht.2.2 i)⟩
  have hMξ : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ u ∈ Ω t, ‖P.bolzaStateField (t, ξ t, u)‖ ≤ Mref t := by
    filter_upwards [hM, ae_restrict_mem measurableSet_Icc] with t ht htI
    rw [hξeq t htI]
    exact ht
  obtain ⟨BN, hBN, hBN₀, hBNatom⟩ := exists_nominalBolzaAtomicBound_of_lipschitz hK
    hKbounded (fun t _ ↦ hξK t) hMref hM0
    (by filter_upwards [hMξ, hRef] with t ht hr i; exact ht _ (hr.2.2 i))
    hΛ hLip (by
      filter_upwards [hDeriv, hRef] with t ht hr i x hx
      exact ht _ (hr.2.2 i) x hx)
  have hAint : IntervalIntegrable A volume a b :=
    intervalIntegrable_bolzaNominalDerivative hab hξc.measurable ref.measurable_control
      (hRef.mono fun _ ht ↦ ⟨ht.1, ht.2.1⟩) hD hBN (by
        filter_upwards [hBNatom] with t ht i
        exact (ht _ (hξK t) i).2)
  have hDG : Function.Surjective DG := by
    intro w
    obtain ⟨z, hz⟩ := hregular w
    refine ⟨(WithLp.toLp 2 (z.1, 0), WithLp.toLp 2 (z.2, 0)), ?_⟩
    exact hz
  have hEndQ : FrozenBolzaNominalEndpointData q G DΦ DG :=
    frozenBolzaNominalEndpointData_of_physical q H g' H' hlevel hH hg' hH'
  obtain ⟨hΦe, hGe⟩ := mayerEndpoint_costDirection P' H
    hEndQ.objective_derivative hEndQ.endpoint_derivative
  have hdata (n : ℕ) :
      let Pk := P'.freezeOutside (finiteRelaxedBoundedTimes q.control (r n)) q.control (r n)
      ∀ qk : FiniteRelaxedAdmissiblePair N Pk, qk.startTime = q.startTime →
        qk.endTime = q.endTime → qk.path = q.path →
        qk.control = truncateFiniteRelaxedControl q.control (fallback n) (r n) →
        FrozenBolzaNominalData qk A G DΦ DG := by
    intro Pk qk ha hb hp hcontrol
    have ha' : qk.startTime = ref.startTime := ha.trans rfl
    have hb' : qk.endTime = ref.endTime := hb.trans rfl
    have hp' : qk.path = ref.path := hp.trans rfl
    have hTer : Pk.terminalCost = P.terminalCost := rfl
    have hBoundary : Pk.boundary = P.boundary := rfl
    let B := (hCutBounds n).choose
    obtain ⟨hB, hB₀, hBcut⟩ := (hCutBounds n).choose_spec
    have hEnd : FrozenBolzaNominalEndpointData qk G DΦ DG := by
      apply frozenBolzaNominalEndpointData_of_physical qk H g' H'
      · intro x y heq
        have h := hlevel x y (by simpa only [ha', hb', hp'] using heq)
        simpa only [ha', hb', hBoundary] using h
      · simpa only [ha', hb', hp', e, a, b] using hH
      · simpa only [ha', hb', hp', hTer, g, e, a, b] using hg'
      · simpa only [ha', hb', hp', e, a, b] using hH'
    let hBound := B + BN
    have hiBound : IntegrableOn hBound (Icc (qk.startTime : ℝ) qk.endTime) := by
      rw [ha, hb]
      exact hB.add hBN
    have hqξ (t : ℝ) (ht : t ∈ Icc (qk.startTime : ℝ) qk.endTime) : qk.path t = ξ t := by
      rw [ha, hb] at ht
      rw [hp]
      exact (hξeq t ht).symm
    have hqTube (t : ℝ) (ht : t ∈ Icc (qk.startTime : ℝ) qk.endTime) :
        ∀ x ∈ Metric.ball (qk.path t) ρ, (t, x) ∈ P.stateDomain ∧ x ∈ K := by
      rw [ha, hb] at ht
      simpa only [hp'] using htube t ht
    have hKRef : ∀ᵐ t ∂volume.restrict (Icc (qk.startTime : ℝ) qk.endTime),
        (∀ i, 0 ≤ (ref.control t).1 i) ∧ (∑ i, (ref.control t).1 i) = 1 ∧
          ∀ i, (ref.control t).2 i ∈ Ω t := by
      rw [ha, hb]
      exact hRef
    have hKDeriv : ∀ᵐ t ∂volume.restrict (Icc (qk.startTime : ℝ) qk.endTime),
        ∀ u ∈ Ω t, ∀ x ∈ K, HasFDerivAt (fun y ↦ P.bolzaStateField (t, y, u)) (D (t, x, u)) x := by
      rw [ha, hb]
      exact hDeriv
    have hBound₀ : 0 ≤ᵐ[volume.restrict (Icc (qk.startTime : ℝ) qk.endTime)] hBound := by
      rw [ha, hb]
      filter_upwards [hB₀, hBN₀] with t ht hnt
      exact add_nonneg ht hnt
    have hBcut' : ∀ᵐ t ∂volume.restrict (Icc (qk.startTime : ℝ) qk.endTime),
        ∀ x ∈ K, ∀ u ∈ Ω t, ‖u‖ ≤ r n →
          ‖P.bolzaStateField (t, x, u)‖ ≤ hBound t ∧ ‖D (t, x, u)‖ ≤ hBound t := by
      rw [ha, hb]
      filter_upwards [hBcut, hBN₀] with t ht hb x hx u hu hnorm
      have hle : B t ≤ hBound t := le_add_of_nonneg_right hb
      exact (ht x hx u hu hnorm).imp (·.trans hle) (·.trans hle)
    have hBN' : ∀ᵐ t ∂volume.restrict (Icc (qk.startTime : ℝ) qk.endTime),
        ∀ x ∈ K, ∀ i, ‖P.bolzaStateField (t, x, (ref.control t).2 i)‖ ≤ hBound t ∧
          ‖D (t, x, (ref.control t).2 i)‖ ≤ hBound t := by
      rw [ha, hb]
      filter_upwards [hBNatom, hB₀] with t ht hb x hx i
      have hle : BN t ≤ hBound t := le_add_of_nonneg_left hb
      exact (ht x hx i).imp (·.trans hle) (·.trans hle)
    exact Classical.choice (exists_frozenBolzaNominalData_of_atomicBounds P hK hx₀
      hΩ ref.measurable_control (r n) (fallback n) qk hcontrol hqξ hKRef ρ hρ hqTube
      hf hc D hD hKDeriv hBound hiBound hBound₀ hBcut' hBN' hEnd)
  let xq (t : ℝ) := q.mayerReference (projIcc a b hab t)
  let fq (z : ℝ × U) := P'.mayerField z.1 (xq z.1) z.2
  have hfq : fq = f := by
    funext z
    have hqfst : (xq z.1).fst = ξ z.1 := by
      rfl
    simp only [fq, f, FiniteRelaxedBolzaData.mayerField, FiniteRelaxedBolzaData.bolzaStateField,
      hqfst, P', FiniteRelaxedBolzaData.localizeState,
      FiniteRelaxedBolzaData.localizedState_eq_of_mem K x₀ (hξK z.1)]
  have hf' : Measurable fq := hfq ▸ (P.measurable_bolzaStateField hf hc).comp
    (measurable_fst.prodMk ((hξc.measurable.comp measurable_fst).prodMk measurable_snd))
  have hb' : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u ∈ Ω t, ‖fq (t, u)‖ ≤ Mref t :=
    hfq ▸ hMξ
  have h := exists_integratedBolzaPMP_of_bolzaMinimum_cutoffNominalData q hΩ
    (ref.localizeState_optimal hrefK hopt) hr hfb hfbmem hAint hDG hΦe hGe hdata
    Mref hMref hM0 hf' hb'
  have hfq' : (fun z : ℝ × U ↦ P'.mayerField z.1
      (q.mayerReference (projIcc (q.startTime : ℝ) q.endTime q.time_lt.le z.1)) z.2) = f := hfq
  rw [hfq'] at h
  obtain ⟨p, hpends, hnz, hsol, hmin⟩ := h
  have hsplit : ∀ᵐ t ∂volume.restrict (Icc a b), A t = bolzaMayerJacobian (Aphys t) (Lx t) :=
    Eventually.of_forall fun t ↦ (bolzaMayerJacobian_split (Dnom t)).symm
  exact ⟨p, hpends, hnz, hsol, hmin,
    ref.physicalPMP_of_liftedPMP Ω Aphys Lx A hAint hsplit g' H' p hnz hpends hsol hmin⟩

set_option maxHeartbeats 1300000 in
-- The proof assembles localized state, cutoff, endpoint, and projection data.
set_option maxSynthPendingDepth 20 in
/-- Fixed-horizon relaxed optimality yields a nonzero lifted adjoint and
the Hamiltonian comparison on the original unbounded control graph.
The estimates are on atomic fields on one bounded open neighborhood of
the reference. The nominal estimate is obtained from the spatial
Lipschitz bound and the bound along the reference, so only the cutoff
atomic fields need a supplied local derivative envelope. -/
theorem exists_integratedBolzaPMP_of_bolzaMinimum_localAtomicBounds
    {P : FiniteRelaxedBolzaData E U} (ref : FiniteRelaxedAdmissiblePair N P)
    {Ω : ℝ → Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair N P, q.startTime = ref.startTime →
      q.endTime = ref.endTime → ref.objective ≤ q.objective)
    {K : Set E} (hK : IsOpen K) (hKbounded : Bornology.IsBounded K) (ρ : ℝ) (hρ : 0 < ρ)
    (htube : ∀ t ∈ Icc (ref.startTime : ℝ) ref.endTime, ∀ x ∈ Metric.ball (ref.path t) ρ,
      (t, x) ∈ P.stateDomain ∧ x ∈ K)
    (hf : Measurable P.dynamics) (hc : Measurable P.runningCost)
    (D : ℝ × E × U → E →L[ℝ] Y) (hD : Measurable D)
    (hSmooth : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      ∀ u ∈ Ω t, ContinuousOn (fun x ↦ D (t, x, u)) K ∧
        ∀ x ∈ K, HasFDerivAt (fun y ↦ P.bolzaStateField (t, y, u)) (D (t, x, u)) x)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {fallback : ℕ → ℝ → U} (hfb : ∀ n, Measurable (fallback n))
    (hfbmem : ∀ n, ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      fallback n t ∈ Ω t ∧ ‖fallback n t‖ ≤ r n)
    (hCutBounds : ∀ n, ∃ B : ℝ → ℝ, IntegrableOn B (Icc (ref.startTime : ℝ) ref.endTime) ∧
      0 ≤ᵐ[volume.restrict (Icc (ref.startTime : ℝ) ref.endTime)] B ∧
      ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
        ∀ x ∈ K, ∀ u ∈ Ω t, ‖u‖ ≤ r n →
          ‖P.bolzaStateField (t, x, u)‖ ≤ B t ∧ ‖D (t, x, u)‖ ≤ B t)
    {Mref : ℝ → ℝ} (hMref : IntegrableOn Mref (Icc (ref.startTime : ℝ) ref.endTime))
    (hM0 : 0 ≤ᵐ[volume.restrict (Icc (ref.startTime : ℝ) ref.endTime)] Mref)
    (hM : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      ∀ u ∈ Ω t, ‖P.bolzaStateField (t, ref.path t, u)‖ ≤ Mref t)
    {Λ : ℝ → ℝ≥0}
    (hΛ : IntegrableOn (fun t ↦ (Λ t : ℝ)) (Icc (ref.startTime : ℝ) ref.endTime))
    (hLip : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      ∀ i, LipschitzOnWith (Λ t) (fun x ↦ P.bolzaStateField (t, x, (ref.control t).2 i)) K)
    (H : E × E → M) (g' : (E × E) →L[ℝ] ℝ) (H' : (E × E) →L[ℝ] M)
    (hlevel : ∀ x₀ x₁, H (x₀, x₁) = H (ref.path ref.startTime, ref.path ref.endTime) →
      ((ref.startTime : ℝ), x₀, (ref.endTime : ℝ), x₁) ∈ P.boundary)
    (hregular : Function.Surjective H') :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let hab := ref.time_lt.le
    let g (v : E × E) := P.terminalCost (a, v.1, b, v.2)
    let e := (ref.path a, ref.path b)
    let ξ := fun t ↦ ref.path (projIcc a b hab t)
    let A := bolzaNominalDerivative D ξ ref.control
    let Dnom (t : ℝ) := ∑ i, (ref.control t).1 i • D (t, ξ t, (ref.control t).2 i)
    let Aphys (t : ℝ) := (WithLp.fstL (p := 2) ℝ E ℝ).comp (Dnom t)
    let Lx (t : ℝ) := (WithLp.sndL (p := 2) ℝ E ℝ).comp (Dnom t)
    let f := fun z : ℝ × U ↦ P.bolzaStateField (z.1, ξ z.1, z.2)
    ContDiffAt ℝ 1 g e → ContDiffAt ℝ 1 H e →
    HasFDerivAt g g' e → HasFDerivAt H H' e →
    ∃ p : C(Icc a b, Y),
      (p ⟨a, left_mem_Icc.mpr hab⟩, p ⟨b, right_mem_Icc.mpr hab⟩) ∈
        bolzaMayerMultiplierEndpoints (g'.comp bolzaPhysicalEndpoints + bolzaCostIncrement)
          (H'.comp bolzaPhysicalEndpoints) ∧
      (∀ t, p t ≠ 0) ∧
      (∀ t : Icc a b, p t = p ⟨a, left_mem_Icc.mpr hab⟩ +
        ∫ s in a..(t : ℝ), (-(A s).adjoint) (p (projIcc a b hab s))) ∧
      (∀ (v : ℝ → FiniteRelaxedControl N U), Measurable v →
        (∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1) →
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t) →
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f ref.control t⟫) ≤
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f v t⟫)) ∧
      IsFiniteRelaxedBolzaMaximumPrinciple ref Ω Aphys Lx g' H' (-(p (projIcc a b hab a)).snd)
        (fun t ↦ bolzaMaximizingStateCovector (p (projIcc a b hab t))) := by
  intro a b hab g e ξ A Dnom Aphys Lx f _ hH hg' hH'
  have hHc : ∃ σ > 0, ContinuousOn H (Metric.ball e σ) := by
    obtain ⟨σ, hσ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hH.eventually (by norm_num))
    exact ⟨σ, hσ, fun z hz ↦ (hball z hz).continuousAt.continuousWithinAt⟩
  exact exists_integratedBolzaPMP_of_bolzaMinimum_localAtomicBounds_nominal ref hΩ hopt
    hK hKbounded ρ hρ htube hf hc D hD (hSmooth.mono fun _ h u hu ↦ (h u hu).2)
    hr hfb hfbmem hCutBounds hMref hM0 hM hΛ hLip H g' H' hlevel hregular hHc hg' hH'

end OptimalControl

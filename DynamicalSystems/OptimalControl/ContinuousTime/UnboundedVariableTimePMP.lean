/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedClock
import DynamicalSystems.OptimalControl.ContinuousTime.BookFrozenBolzaPMP
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Variable-time relaxed Bolza necessity with unbounded controls, via frozen
cutoffs on the normalized clock trajectory. -/

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace OptimalControl

variable {E M U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]

local notation "Clock" => BolzaClockState E
local notation "Y" => BolzaMayerState Clock
local notation "N" => (Module.finrank ℝ (Clock × ℝ) + 1)
local notation "Z" => ((ℝ × E) × (ℝ × E))

private def physicalInput (z : ℝ × Clock × U) : ℝ × E × U :=
  (z.2.1.fst.fst, z.2.1.fst.snd, z.2.2)

omit [CompleteSpace E] [NormedAddCommGroup U] [BorelSpace U] in
private theorem measurable_physicalInput : Measurable (physicalInput (E := E) (U := U)) := by
  have hz : Measurable (fun z : ℝ × Clock × U ↦ bolzaClockCoordinates z.2.1) :=
    (bolzaClockCoordinates (E := E)).continuous.measurable.comp measurable_snd.fst
  exact hz.fst.fst.prodMk (hz.fst.snd.prodMk measurable_snd.snd)

omit [CompleteSpace E] [NormedAddCommGroup U] [BorelSpace U] in
private theorem measurable_clockAugment_dynamics {P : FiniteRelaxedBolzaData E U}
    (hF : Measurable P.dynamics) : Measurable P.clockAugment.dynamics := by
  have hd : Measurable (fun z : ℝ × Clock × U ↦ z.2.1.snd) :=
    (measurable_snd.comp (WithLp.measurable_ofLp 2 (WithLp 2 (ℝ × E) × ℝ))).comp
      measurable_snd.fst
  exact (bolzaClockCoordinates (E := E)).symm.continuous.measurable.comp
    ((hd.prodMk (hd.smul (hF.comp measurable_physicalInput))).prodMk measurable_const)

omit [CompleteSpace E] [NormedAddCommGroup U] [BorelSpace U] in
private theorem measurable_clockAugment_cost {P : FiniteRelaxedBolzaData E U}
    (hL : Measurable P.runningCost) : Measurable P.clockAugment.runningCost := by
  have hd : Measurable (fun z : ℝ × Clock × U ↦ z.2.1.snd) :=
    (measurable_snd.comp (WithLp.measurable_ofLp 2 (WithLp 2 (ℝ × E) × ℝ))).comp
      measurable_snd.fst
  exact hd.mul (hL.comp measurable_physicalInput)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
private theorem bolzaClockEndpoints_physicalLift (z : Z) :
    bolzaClockEndpoints (bolzaClockPhysicalLift z.1, bolzaClockPhysicalLift z.2) = z := by
  let e := bolzaClockCoordinates (E := E)
  change ((e (e.symm (z.1, 0))).1, (e (e.symm (z.2, 0))).1) = z
  rw [e.apply_symm_apply, e.apply_symm_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
private theorem bolzaClockEndpoints_durationLeft :
    bolzaClockEndpoints ((bolzaClockDurationLift (E := E)) 1, 0) = 0 := by
  let e := bolzaClockCoordinates (E := E)
  change ((e (e.symm (0, 1))).1, (e 0).1) = 0
  rw [e.apply_symm_apply, map_zero]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
private theorem bolzaClockEndpoints_durationRight :
    bolzaClockEndpoints (0, (bolzaClockDurationLift (E := E)) 1) = 0 := by
  let e := bolzaClockCoordinates (E := E)
  change ((e 0).1, (e (e.symm (0, 1))).1) = 0
  rw [e.apply_symm_apply, map_zero]
  rfl

set_option maxHeartbeats 850000 in
-- Compose the finite-atomic clock equivalence with the frozen cutoff theorem.
/-- An actual variable-horizon finite relaxed Bolza optimum admits a normalized
clock adjoint, even when the fixed set of available control values is unbounded.
The assumptions are local atomic bounds on the clock field and its derivative.
The physical endpoint formula includes the clock covector, and the duration
covector vanishes at both endpoints. -/
theorem exists_unboundedVariableTimePMP_of_bolzaMinimum
    {P : FiniteRelaxedBolzaData E U} (p : FiniteRelaxedAdmissiblePair N P)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair N P, p.objective ≤ q.objective)
    {Ω : Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω)
    (hF : Measurable P.dynamics) (hL : Measurable P.runningCost)
    {K : Set Clock} (hK : IsOpen K) (hKbounded : Bornology.IsBounded K) (δ : ℝ) (hδ : 0 < δ)
    (htube : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.ball (p.clockLift.path s) δ,
      (s, z) ∈ P.clockAugment.stateDomain ∧ z ∈ K)
    (D : ℝ × Clock × U → Clock →L[ℝ] Y) (hD : Measurable D)
    (hSmooth : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      ∀ u ∈ Ω, ContinuousOn (fun z ↦ D (s, z, u)) K ∧
        ∀ z ∈ K, HasFDerivAt (fun y ↦ P.clockAugment.bolzaStateField (s, y, u)) (D (s, z, u)) z)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {fallback : ℕ → ℝ → U} (hfb : ∀ n, Measurable (fallback n))
    (hfbmem : ∀ n, ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), fallback n s ∈ Ω ∧ ‖fallback n s‖ ≤ r n)
    (hCutBounds : ∀ n, ∃ B : ℝ → ℝ, IntegrableOn B (Icc (0 : ℝ) 1) ∧
      0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] B ∧
      ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
        ∀ z ∈ K, ∀ u ∈ Ω, ‖u‖ ≤ r n →
          ‖P.clockAugment.bolzaStateField (s, z, u)‖ ≤ B s ∧ ‖D (s, z, u)‖ ≤ B s)
    {B : ℝ → ℝ} (hBi : IntegrableOn B (Icc (0 : ℝ) 1))
    (hB₀ : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] B)
    (hB : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), ∀ u ∈ Ω,
      ‖P.clockAugment.bolzaStateField (s, p.clockLift.path s, u)‖ ≤ B s)
    {Λ : ℝ → NNReal} (hΛ : IntegrableOn (fun s ↦ (Λ s : ℝ)) (Icc (0 : ℝ) 1))
    (hLip : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), ∀ i,
      LipschitzOnWith (Λ s) (fun z ↦
        P.clockAugment.bolzaStateField (s, z, (p.clockLift.control s).2 i)) K)
    (G : Z → M) (g' : Z →L[ℝ] ℝ) (G' : Z →L[ℝ] M)
    (hregular : Function.Surjective G') :
    let a : ℝ := p.startTime
    let b : ℝ := p.endTime
    let e : Z := ((a, p.path a), (b, p.path b))
    let g (z : Z) := P.terminalCost (z.1.1, z.1.2, z.2.1, z.2.2)
    (∀ z : Z, G z = G e → (z.1.1, z.1.2, z.2.1, z.2.2) ∈ P.boundary) →
    ContDiffAt ℝ 1 g e → ContDiffAt ℝ 1 G e →
    HasFDerivAt g g' e → HasFDerivAt G G' e →
    let Dnom (s : ℝ) := ∑ i, (p.clockLift.control s).1 i •
      D (s, p.clockLift.path (projIcc 0 1 zero_le_one s), (p.clockLift.control s).2 i)
    let A (s : ℝ) := (WithLp.fstL (p := 2) ℝ Clock ℝ).comp (Dnom s)
    let Lx (s : ℝ) := (WithLp.sndL (p := 2) ℝ Clock ℝ).comp (Dnom s)
    ∃ (c : ℝ) (q : ℝ → Clock →L[ℝ] ℝ),
      IsFiniteRelaxedBolzaMaximumPrinciple p.clockLift (fun _ ↦ Ω) A Lx
        (g'.comp bolzaClockEndpoints) (G'.comp bolzaClockEndpoints) c q ∧
      q 0 (bolzaClockDurationLift 1) = 0 ∧ q 1 (bolzaClockDurationLift 1) = 0 ∧
      ∀ z : Z, G' z = 0 →
        q 0 (bolzaClockPhysicalLift z.1) - q 1 (bolzaClockPhysicalLift z.2) = -c * g' z := by
  intro a b e g hlev hgc hGc hgd hGd Dnom A Lx
  let ref := p.clockLift
  let ep := (ref.path ref.startTime, ref.path ref.endTime)
  have he : bolzaClockEndpoints ep = e := by
    change bolzaClockEndpoints (p.clockLift.path 0, p.clockLift.path 1) = e
    change ((bolzaClockCoordinates (p.clockLift.path 0)).1,
      (bolzaClockCoordinates (p.clockLift.path 1)).1) = e
    rw [p.clockLift_coordinates, p.clockLift_coordinates]
    simp only [mul_zero, mul_one, add_zero, p.start_add_duration, e, a, b]
  let H := G ∘ bolzaClockEndpoints
  let J := g ∘ bolzaClockEndpoints
  have hC : ∀ s z u, (s, z, u) ∈ P.clockAugment.controlGraph ↔ u ∈ Ω :=
    fun _ z u ↦ hΩ z.fst.fst z.fst.snd u
  have hreg : Function.Surjective (G'.comp bolzaClockEndpoints) :=
    hregular.comp bolzaClockEndpoints_surjective
  have hEnd (x y : Clock) (h : H (x, y) = H ep) :
      ((ref.startTime : ℝ), x, (ref.endTime : ℝ), y) ∈ P.clockAugment.boundary := by
    change G (bolzaClockEndpoints (x, y)) = G (bolzaClockEndpoints ep) at h
    rw [he] at h
    exact hlev _ h
  have hGc₀ : ContDiffAt ℝ 1 G (bolzaClockEndpoints ep) := by rwa [he]
  have hgc₀ : ContDiffAt ℝ 1 g (bolzaClockEndpoints ep) := by rwa [he]
  have hGd₀ : HasFDerivAt G G' (bolzaClockEndpoints ep) := by rwa [he]
  have hgd₀ : HasFDerivAt g g' (bolzaClockEndpoints ep) := by rwa [he]
  have hJ : ContDiffAt ℝ 1 J ep := hgc₀.comp ep (bolzaClockEndpoints (E := E)).contDiff.contDiffAt
  have hH : ContDiffAt ℝ 1 H ep := hGc₀.comp ep (bolzaClockEndpoints (E := E)).contDiff.contDiffAt
  have hJ' : HasFDerivAt J (g'.comp bolzaClockEndpoints) ep :=
    hgd₀.comp ep (bolzaClockEndpoints (E := E)).hasFDerivAt
  have hH' : HasFDerivAt H (G'.comp bolzaClockEndpoints) ep :=
    hGd₀.comp ep (bolzaClockEndpoints (E := E)).hasFDerivAt
  obtain ⟨q, _, _, _, _, hq⟩ :=
    exists_integratedBolzaPMP_of_bolzaMinimum_localAtomicBounds ref hC
      (p.clockLift_optimal hopt) hK hKbounded δ hδ htube
      (measurable_clockAugment_dynamics hF) (measurable_clockAugment_cost hL) D hD hSmooth
      hr hfb hfbmem hCutBounds hBi hB₀ hB hΛ hLip
      H (g'.comp bolzaClockEndpoints) (G'.comp bolzaClockEndpoints) hEnd hreg hJ hH hJ' hH'
  let c := -(q (projIcc 0 1 zero_le_one 0)).snd
  let q₀ (s : ℝ) := bolzaMaximizingStateCovector (q (projIcc 0 1 zero_le_one s))
  have hp : IsFiniteRelaxedBolzaMaximumPrinciple ref (fun _ ↦ Ω) A Lx
      (g'.comp bolzaClockEndpoints) (G'.comp bolzaClockEndpoints) c q₀ := hq
  have ht := hp.transversality
  have ha : (ref.startTime : ℝ) = 0 := rfl
  have hb : (ref.endTime : ℝ) = 1 := rfl
  refine ⟨c, q₀, hp, ?_, ?_, ?_⟩
  · have hh := ht (bolzaClockDurationLift 1, 0) (by
      simp only [comp_apply, bolzaClockEndpoints_durationLeft, map_zero])
    simpa only [ha, comp_apply, bolzaClockEndpoints_durationLeft, map_zero, sub_zero, mul_zero]
      using hh
  · have hh := ht (0, bolzaClockDurationLift 1) (by
      simp only [comp_apply, bolzaClockEndpoints_durationRight, map_zero])
    simpa only [hb, comp_apply, bolzaClockEndpoints_durationRight, map_zero, zero_sub, mul_zero,
      neg_eq_zero] using hh
  · intro z hz
    have hh := ht (bolzaClockPhysicalLift z.1, bolzaClockPhysicalLift z.2) (by
      simpa only [comp_apply, bolzaClockEndpoints_physicalLift] using hz)
    simpa only [ha, hb, comp_apply, bolzaClockEndpoints_physicalLift] using hh

end OptimalControl

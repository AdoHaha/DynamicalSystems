/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CesariRelaxedMinimizer
import DynamicalSystems.OptimalControl.ContinuousTime.BookFrozenBolzaPMP
import DynamicalSystems.OptimalControl.ContinuousTime.VariableGraphHamiltonian

/-! Cesari minimizers with a pointwise Hamiltonian maximum on moving control fibers. -/

open Set Filter MeasureTheory
open DynamicalSystems.ClassicalEquiAC
open scoped ContDiff Topology

namespace OptimalControl

variable {E M U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U] [PolishSpace U]
  [SigmaCompactSpace U]

local notation "N" => (Module.finrank ℝ (E × ℝ) + 1)
local notation "Y" => BolzaMayerState E

/-- Weak Cesari compactness produces a relaxed Bolza minimum whose positive-weight
atoms maximize the Hamiltonian on the original moving fibers. The source sequence
may vary both endpoint times. The adjoint and endpoint conditions concern
variations at the selected horizon. The tube and atomic bounds are imposed on
the compact containment set of the source sequence. -/
theorem exists_relaxedMinimizer_variableGraphPMP_of_weakCesariProperty
    (P : FiniteRelaxedBolzaData E U)
    {Ω : ℝ → Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    (hC : IsClosed P.controlGraph) (hf : ContinuousOn P.dynamics P.controlGraph)
    (hc : LowerSemicontinuousOn P.runningCost P.controlGraph)
    (hfMeas : Measurable P.dynamics) (hcMeas : Measurable P.runningCost)
    (β : ℝ → ℝ) (hβ : IntegrableOn β (Icc P.a P.b))
    (hlower : ∀ z ∈ P.controlGraph, β z.1 ≤ P.runningCost z)
    (hB : IsClosed P.boundary) (hBtime : ∀ z ∈ P.boundary, z.1 < z.2.2.1)
    (hg : LowerSemicontinuousOn P.terminalCost P.boundary)
    (source : ℕ → FiniteRelaxedAdmissiblePair N P)
    (hmin : IsRelaxedMinimizingSequence N P source)
    (R : Set (ℝ × E)) (hR : IsCompact R) (hRD : R ⊆ P.stateDomain)
    (hstate : ∀ n t, t ∈ Icc ((source n).startTime : ℝ) (source n).endTime →
      (t, (source n).path t) ∈ R)
    (hAC : EquiAbsolutelyContinuousOn (fun n ↦ (source n).path)
      (fun n ↦ ((source n).startTime : ℝ)) (fun n ↦ ((source n).endTime : ℝ)))
    (hcesari : ∀ z ∈ R, HasWeakCesariProperty (P.relaxedEpigraph N) z.1 z.2)
    {K : Set E} (hK : IsOpen K) (hKb : Bornology.IsBounded K) {ρ : ℝ} (hρ : 0 < ρ)
    (htube : ∀ z ∈ R, ∀ x ∈ Metric.ball z.2 ρ, (z.1, x) ∈ P.stateDomain ∧ x ∈ K)
    (D : ℝ × E × U → E →L[ℝ] Y) (hD : Measurable D)
    (hSmooth : ∀ᵐ t ∂volume.restrict (Icc P.a P.b),
      ∀ u ∈ Ω t, ContinuousOn (fun x ↦ D (t, x, u)) K ∧
        ∀ x ∈ K, HasFDerivAt (fun y ↦ P.bolzaStateField (t, y, u)) (D (t, x, u)) x)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {fallback : ℕ → ℝ → U} (hfb : ∀ n, Measurable (fallback n))
    (hfbmem : ∀ n, ∀ᵐ t ∂volume.restrict (Icc P.a P.b),
      fallback n t ∈ Ω t ∧ ‖fallback n t‖ ≤ r n)
    (hCutBounds : ∀ n, ∃ B : ℝ → ℝ, IntegrableOn B (Icc P.a P.b) ∧
      0 ≤ᵐ[volume.restrict (Icc P.a P.b)] B ∧
      ∀ᵐ t ∂volume.restrict (Icc P.a P.b), ∀ x ∈ K, ∀ u ∈ Ω t, ‖u‖ ≤ r n →
        ‖P.bolzaStateField (t, x, u)‖ ≤ B t ∧ ‖D (t, x, u)‖ ≤ B t)
    {B : ℝ → ℝ} (hBi : IntegrableOn B (Icc P.a P.b))
    (hB₀ : 0 ≤ᵐ[volume.restrict (Icc P.a P.b)] B)
    (hBound : ∀ᵐ t ∂volume.restrict (Icc P.a P.b),
      ∀ x, (t, x) ∈ R → ∀ u ∈ Ω t, ‖P.bolzaStateField (t, x, u)‖ ≤ B t)
    {Λ : ℝ → NNReal} (hΛ : IntegrableOn (fun t ↦ (Λ t : ℝ)) (Icc P.a P.b))
    (hLip : ∀ᵐ t ∂volume.restrict (Icc P.a P.b), ∀ u ∈ Ω t,
      LipschitzOnWith (Λ t) (fun x ↦ P.bolzaStateField (t, x, u)) K)
    (H : ℝ → ℝ → (E × E) → M)
    (dg : ℝ → ℝ → (E × E) → (E × E) →L[ℝ] ℝ)
    (DH : ℝ → ℝ → (E × E) → (E × E) →L[ℝ] M)
    (hChart : ∀ (a b : ℝ) (e : E × E), (a, e.1, b, e.2) ∈ P.boundary →
      (∀ x y, H a b (x, y) = H a b e → (a, x, b, y) ∈ P.boundary) ∧
      Function.Surjective (DH a b e) ∧ ContDiffAt ℝ 1 (H a b) e ∧
      ContDiffAt ℝ 1 (fun z : E × E ↦ P.terminalCost (a, z.1, b, z.2)) e ∧
      HasFDerivAt (H a b) (DH a b e) e ∧
      HasFDerivAt (fun z : E × E ↦ P.terminalCost (a, z.1, b, z.2)) (dg a b e) e) :
    ∃ q : FiniteRelaxedAdmissiblePair N P,
      (∀ t ∈ Icc (q.startTime : ℝ) q.endTime, (t, q.path t) ∈ R) ∧
      (∀ z : FiniteRelaxedAdmissiblePair N P, q.objective ≤ z.objective) ∧
      let a : ℝ := q.startTime
      let b : ℝ := q.endTime
      let e := (q.path a, q.path b)
      let Dnom (t : ℝ) := ∑ i, (q.control t).1 i •
        D (t, q.path (projIcc a b q.time_lt.le t), (q.control t).2 i)
      let A (t : ℝ) := (WithLp.fstL (p := 2) ℝ E ℝ).comp (Dnom t)
      let Lx (t : ℝ) := (WithLp.sndL (p := 2) ℝ E ℝ).comp (Dnom t)
      ∃ (c : ℝ) (p : ℝ → E →L[ℝ] ℝ),
        IsFiniteRelaxedBolzaMaximumPrinciple q Ω A Lx (dg a b e) (DH a b e) c p ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, 0 < (q.control t).1 i → ∀ u ∈ Ω t,
          P.maxHamiltonian c (p t) t (q.path t) u ≤
            P.maxHamiltonian c (p t) t (q.path t) ((q.control t).2 i) := by
  obtain ⟨q, hqR, hqmin⟩ := exists_relaxedMinimizer_of_weakCesariProperty N P hC hf hc β hβ
    hlower hB hBtime hg source hmin R hR hRD hstate hAC hcesari
  refine ⟨q, hqR, hqmin, ?_⟩
  intro a b e Dnom A Lx
  have hsub : Icc a b ⊆ Icc P.a P.b := Icc_subset_Icc q.startTime.2.1 q.endTime.2.2
  have hμ := Measure.restrict_mono_set volume hsub
  have hqBound : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ u ∈ Ω t, ‖P.bolzaStateField (t, q.path t, u)‖ ≤ B t := by
    filter_upwards [ae_mono hμ hBound, ae_restrict_mem measurableSet_Icc] with t hb ht
    exact hb _ (hqR _ ht)
  have hqLip : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i,
      LipschitzOnWith (Λ t) (fun x ↦ P.bolzaStateField (t, x, (q.control t).2 i)) K := by
    filter_upwards [ae_mono hμ hLip, q.graph_mem] with t ht hu i
    exact ht _ ((hΩ _ _ _).mp (hu.2.2 i))
  obtain ⟨hlevel, hreg, hHs, hgs, hHd, hgd⟩ := hChart a b e q.boundary_mem
  obtain ⟨p, _, _, _, _, hp⟩ :=
    exists_integratedBolzaPMP_of_bolzaMinimum_localAtomicBounds q hΩ
      (fun z _ _ ↦ hqmin z) hK hKb ρ hρ (fun t ht ↦ htube _ (hqR t ht))
      hfMeas hcMeas D hD (ae_mono hμ hSmooth) hr hfb (fun n ↦ ae_mono hμ (hfbmem n))
      (fun n ↦ by
        obtain ⟨Bn, hBn, hBn₀, hBnBd⟩ := hCutBounds n
        exact ⟨Bn, hBn.mono_set hsub, ae_mono hμ hBn₀, ae_mono hμ hBnBd⟩)
      (hBi.mono_set hsub) (ae_mono hμ hB₀) hqBound (hΛ.mono_set hsub) hqLip
      (H a b) (dg a b e) (DH a b e) hlevel hreg hgs hHs hgd hHd
  have hGraph : AnalyticSet {x : ℝ × U | x.2 ∈ Ω x.1} := by
    have hEq : {x : ℝ × U | x.2 ∈ Ω x.1} =
        (fun x : ℝ × U ↦ (x.1, (0 : E), x.2)) ⁻¹' P.controlGraph :=
      Set.ext fun x ↦ (hΩ x.1 0 x.2).symm
    rw [hEq]
    exact (hC.preimage
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).analyticSet
  exact ⟨_, _, hp, hp.ae_atoms_maximize_of_stateField_bound hGraph (fallback 0 a)
    hΩ hfMeas hcMeas (hBi.mono_set hsub) hqBound⟩

end OptimalControl

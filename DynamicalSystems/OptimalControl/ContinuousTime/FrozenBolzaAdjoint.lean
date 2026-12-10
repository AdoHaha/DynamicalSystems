/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedBolzaMayerLift
public import DynamicalSystems.OptimalControl.ContinuousTime.FrozenRelaxedFieldEnvelope
public import DynamicalSystems.OptimalControl.ContinuousTime.FrozenTruncationPMPLimit
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Normalizing the lifted Bolza adjoint

The lower endpoint cost direction identifies the cost multiplier with the
last component of the minimizing adjoint. This turns the cost sign and
transversality into a closed, positively homogeneous endpoint constraint
that can pass through truncation limits.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace OptimalControl

variable {E M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  {a b : ℝ}

/-- The pure accumulated-cost tangent vector. -/
noncomputable def bolzaCostDirection : BolzaMayerState E :=
  WithLp.toLp 2 (0, 1)

/-- The closed endpoint condition for the minimizing lifted adjoint.
The last coordinate at the initial time is its cost multiplier. -/
def bolzaMayerMultiplierEndpoints
    (DΦ : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] ℝ)
    (DG : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] M) :
    Set (BolzaMayerState E × BolzaMayerState E) :=
  {p | 0 ≤ p.1.snd ∧ ∀ z, DG z = 0 →
    ⟪p.2, z.2⟫ - ⟪p.1, z.1⟫ = p.1.snd * DΦ z}

omit [FiniteDimensional ℝ E] in
/-- Transversality and the sign of the cost multiplier survive taking a
limit of lifted endpoint adjoints. -/
theorem isClosed_bolzaMayerMultiplierEndpoints
    (DΦ : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] ℝ)
    (DG : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] M) :
    IsClosed (bolzaMayerMultiplierEndpoints DΦ DG) := by
  let s := {p : BolzaMayerState E × BolzaMayerState E | 0 ≤ p.1.snd}
  have hs : IsClosed s := isClosed_le continuous_const
    ((WithLp.sndL (p := 2) ℝ E ℝ).continuous.comp continuous_fst)
  let t (z : {z : BolzaMayerState E × BolzaMayerState E // DG z = 0}) :=
    {p : BolzaMayerState E × BolzaMayerState E |
      ⟪p.2, z.val.2⟫ - ⟪p.1, z.val.1⟫ = p.1.snd * DΦ z.val}
  have ht (z) : IsClosed (t z) := isClosed_eq
    ((continuous_snd.inner continuous_const).sub (continuous_fst.inner continuous_const))
    (((WithLp.sndL (p := 2) ℝ E ℝ).continuous.comp continuous_fst).mul continuous_const)
  convert hs.inter (isClosed_iInter ht) using 1
  ext p
  simp only [bolzaMayerMultiplierEndpoints, s, t, mem_ofPred_eq, mem_inter_iff,
    mem_iInter, Subtype.forall]

omit [FiniteDimensional ℝ E] in
/-- Initial cost variations differentiate exactly through a
Bolza-to-Mayer lift. The endpoint level set depends only on physical
endpoints, so its derivative annihilates the cost direction. -/
theorem mayerEndpoint_costDirection {U : Type*}
    (P : FiniteRelaxedBolzaData E U) (G : E × E → M)
    {q : BolzaMayerState E × BolzaMayerState E}
    {DΦ : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] ℝ}
    {DG : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] M}
    (hΦ : HasFDerivAt (P.mayerObjective a b) DΦ q)
    (hG : HasFDerivAt (fun z : BolzaMayerState E × BolzaMayerState E ↦
      G (z.1.fst, z.2.fst)) DG q) :
    let e : BolzaMayerState E × BolzaMayerState E := (bolzaCostDirection, 0)
    DΦ e = -1 ∧ DG e = 0 := by
  intro e
  have he : HasDerivAt (fun s : ℝ ↦ q + s • e) e 0 :=
    by simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
  have hΦq : HasFDerivAt (P.mayerObjective a b) DΦ (q + (0 : ℝ) • e) := by simpa using hΦ
  have hGq : HasFDerivAt (fun z : BolzaMayerState E × BolzaMayerState E ↦
      G (z.1.fst, z.2.fst)) DG (q + (0 : ℝ) • e) := by simpa using hG
  have hΦ' := hΦq.comp_hasDerivAt (0 : ℝ) he
  have hG' := hGq.comp_hasDerivAt (0 : ℝ) he
  have hΦeq : (fun s : ℝ ↦ P.mayerObjective a b (q + s • e)) =
      (fun s ↦ P.mayerObjective a b q - s) := by
    funext s
    simp [e, bolzaCostDirection, FiniteRelaxedBolzaData.mayerObjective]
    ring
  have hGeq : (fun s : ℝ ↦ G ((q + s • e).1.fst, (q + s • e).2.fst)) =
      fun _ ↦ G (q.1.fst, q.2.fst) := by
    funext s
    simp [e, bolzaCostDirection]
  change HasDerivAt (fun s : ℝ ↦ P.mayerObjective a b (q + s • e)) (DΦ e) 0 at hΦ'
  change HasDerivAt (fun s : ℝ ↦ G ((q + s • e).1.fst, (q + s • e).2.fst)) (DG e) 0 at hG'
  rw [hΦeq] at hΦ'
  rw [hGeq] at hG'
  have hlin : HasDerivAt (fun s : ℝ ↦ P.mayerObjective a b q - s) (-1) 0 := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using
      (hasDerivAt_id (0 : ℝ)).const_sub (P.mayerObjective a b q)
  exact ⟨hΦ'.unique hlin, hG'.unique (hasDerivAt_const _ _)⟩

set_option maxSynthPendingDepth 20 in
/-- A maximizing backward Mayer adjoint yields a normalized minimizing
forward adjoint, with the original multiplier sign and endpoint conditions
encoded in its endpoint pair. -/
theorem exists_normalizedBolzaAdjoint
    (hab : a ≤ b) {A : ℝ → BolzaMayerState E →L[ℝ] BolzaMayerState E}
    (hA : IntervalIntegrable A volume a b)
    {DΦ : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] ℝ}
    {DG : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] M}
    (hΦe : DΦ (bolzaCostDirection, 0) = -1)
    (hGe : DG (bolzaCostDirection, 0) = 0)
    {c : ℝ} (hc : 0 ≤ c) {p : ℝ → BolzaMayerState E} (hp : Continuous p)
    (hne : c ≠ 0 ∨ p a ≠ 0 ∨ p b ≠ 0)
    (hpi : IntervalIntegrable (fun t ↦ (A t).adjoint (p t)) volume a b)
    (hsol : ∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s))
    (hends : ∀ z, DG z = 0 → ⟪p a, z.1⟫ - ⟪p b, z.2⟫ = c * DΦ z) :
    ∃ (k : ℝ) (q : C(Icc a b, BolzaMayerState E)), 0 < k ∧
      (∀ t, q t = k • (-p t)) ∧ ‖q ⟨a, left_mem_Icc.mpr hab⟩‖ = 1 ∧
      (q ⟨a, left_mem_Icc.mpr hab⟩, q ⟨b, right_mem_Icc.mpr hab⟩) ∈
        bolzaMayerMultiplierEndpoints DΦ DG ∧
      ∀ t : Icc a b, q t = q ⟨a, left_mem_Icc.mpr hab⟩ +
        ∫ s in a..(t : ℝ), (-(A s).adjoint) (q (projIcc a b hab s)) := by
  let B (t : ℝ) := -(A t).adjoint
  have hB : IntervalIntegrable B volume a b := by
    apply IntervalIntegrable.neg
    apply intervalIntegrable_iff.2
    change Integrable (fun t ↦ (A t).adjoint) (volume.restrict (uIoc a b))
    exact (LinearIsometryEquiv.integrable_comp_iff (ContinuousLinearMap.adjoint (𝕜 := ℝ))).2 hA.def'
  have hpCost : (p a).snd = -c := by
    have h := hends (bolzaCostDirection, 0) hGe
    rw [hΦe] at h
    simpa [bolzaCostDirection, WithLp.prod_inner_apply] using h
  have hpne : -p a ≠ 0 ∨ -p b ≠ 0 := by
    rcases hne with hn | hn | hn
    · left
      intro hz
      have hz' : (p a).snd = 0 := by rw [neg_eq_zero.mp hz, WithLp.zero_snd]
      exact hn (neg_eq_zero.mp (hpCost.symm.trans hz'))
    · exact Or.inl (neg_ne_zero.mpr hn)
    · exact Or.inr (neg_ne_zero.mpr hn)
  have hBi : IntervalIntegrable (fun t ↦ B t (-p t)) volume a b := by
    simpa only [B, neg_apply, map_neg, neg_neg] using hpi
  have hBs (t : ℝ) (ht : t ∈ Icc a b) :
      -p t = -p b - ∫ s in t..b, B s (-p s) := by
    rw [hsol t ht, neg_add_rev]
    simp only [B, neg_apply, map_neg, neg_neg]
    abel
  obtain ⟨k, q, hk, hq, hqn, hsol'⟩ :=
    exists_normalizedForwardAdjoint hab hB hp.neg hBi hBs hpne
  refine ⟨k, q, hk, hq, hqn, ?_, hsol'⟩
  have h0 : (q ⟨a, left_mem_Icc.mpr hab⟩).snd = k * c := by
    rw [hq]
    simp [hpCost, smul_eq_mul]
  refine ⟨h0 ▸ mul_nonneg hk.le hc, fun z hz ↦ ?_⟩
  rw [h0, hq, hq]
  simp only [real_inner_smul_left, Pi.neg_apply, inner_neg_left]
  calc
    k * (-⟪p b, z.2⟫) - k * (-⟪p a, z.1⟫) = k * (⟪p a, z.1⟫ - ⟪p b, z.2⟫) := by ring
    _ = k * c * DΦ z := by rw [hends z hz, mul_assoc]

section Limit

variable {U : Type*} [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace E] [BorelSpace E] {N : ℕ}

/-- The integrated Hamiltonian in a frozen cutoff, where both laws give the
same field off the set of times when all nominal atoms lie within the cutoff. -/
noncomputable def frozenBolzaHamiltonianIntegral
    (ref : ℝ → FiniteRelaxedControl N U) (r : ℝ)
    (f : ℝ × U → BolzaMayerState E) (p : ℝ → BolzaMayerState E)
    (v : ℝ → FiniteRelaxedControl N U) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, (finiteRelaxedBoundedTimes ref r).indicator
    (fun s ↦ ⟪p s, relaxedSample f v s⟫) t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace U] [BorelSpace U] in
/-- The integrated comparison from the bounded frozen Bolza problem equals
the cutoff comparison of the original field sampled along the reference.
The two frozen fields cancel at times excluded by the cutoff. -/
theorem frozenBolzaHamiltonianIntegral_le_of_mayerDifference
    (hab : a ≤ b) (P : FiniteRelaxedBolzaData E U) (x p : ℝ → BolzaMayerState E)
    (ref v : ℝ → FiniteRelaxedControl N U) (fallback : ℝ → U) (r : ℝ)
    (href : ∀ᵐ t ∂volume.restrict (Icc a b), (∑ i, (ref t).1 i) = 1)
    (hv : ∀ᵐ t ∂volume.restrict (Icc a b), (∑ i, (v t).1 i) = 1) :
    let s := finiteRelaxedBoundedTimes ref r
    let P' := P.freezeOutside s ref r
    let f := fun z : ℝ × U ↦ P.mayerField z.1 (x z.1) z.2
    let cut (u : ℝ → FiniteRelaxedControl N U) := s.indicator
      (fun t ↦ ⟪p t, relaxedSample f u t⟫)
    IntegrableOn (cut ref) (Icc a b) → IntegrableOn (cut v) (Icc a b) →
    (∫ t in a..b, ⟪p t, P'.mayerVelocity t (x t) (v t) -
      P'.mayerVelocity t (x t) (truncateFiniteRelaxedControl ref fallback r t)⟫) ≤ 0 →
    frozenBolzaHamiltonianIntegral ref r f p v a b ≤
      frozenBolzaHamiltonianIntegral ref r f p ref a b := by
  classical
  intro s P' f cut hiref hiv hcmp
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hcmp
  change (∫ t in Icc a b, cut v t) ≤ ∫ t in Icc a b, cut ref t
  rw [← sub_nonpos, ← integral_sub hiv hiref]
  refine (le_of_eq (integral_congr_ae ?_)).trans hcmp
  filter_upwards [href, hv] with t hs hu
  rw [show P'.mayerVelocity t (x t) (truncateFiniteRelaxedControl ref fallback r t) =
      P.mayerVelocity t (x t) (ref t) from
    congrFun (P.mayerVelocity_freezeOutside_truncatedReference ref fallback r t hs) (x t),
    show P'.mayerVelocity t (x t) (v t) = _ from P.mayerVelocity_freezeOutside s ref r t (x t) _ hu]
  by_cases h : t ∈ s
  · simp only [cut, indicator_of_mem h, ite_eq_left h, inner_sub_right]
    rfl
  · simp [cut, h]

set_option maxHeartbeats 650000 in
-- The limit uses normalization and subsequence compactness on the lifted Hilbert space.
set_option maxSynthPendingDepth 20 in
/-- Maximizing Mayer adjoints on bounded frozen cutoffs suffice for the full
minimizing Bolza Hamiltonian comparison. The proof changes the sign, normalizes
the adjoints on the shared nominal equation, then takes a uniformly convergent
subsequence. Its limit keeps the endpoint condition and is everywhere nonzero. -/
theorem exists_integratedBolzaPMP_of_frozenMayerComparisons
    (hab : a ≤ b) {Ω : ℝ → Set U}
    {ref : ℝ → FiniteRelaxedControl N U} (href : Measurable ref)
    (hweights : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∀ i, 0 ≤ (ref t).1 i) ∧ (∑ i, (ref t).1 i) = 1)
    (hrefmem : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (ref t).2 i ∈ Ω t)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {fallback : ℕ → ℝ → U} (hfb : ∀ n, Measurable (fallback n))
    (hfbmem : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), fallback n t ∈ Ω t ∧ ‖fallback n t‖ ≤ r n)
    {f : ℝ × U → BolzaMayerState E} (hf : Measurable f) {bound : ℝ → ℝ}
    (hbound : IntegrableOn bound (Icc a b)) (hbound₀ : 0 ≤ᵐ[volume.restrict (Icc a b)] bound)
    (hfield : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ w ∈ Ω t, ‖f (t, w)‖ ≤ bound t)
    {A : ℝ → BolzaMayerState E →L[ℝ] BolzaMayerState E} (hA : IntervalIntegrable A volume a b)
    {DΦ : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] ℝ}
    {DG : (BolzaMayerState E × BolzaMayerState E) →L[ℝ] M}
    (hΦe : DΦ (bolzaCostDirection, 0) = -1) (hGe : DG (bolzaCostDirection, 0) = 0)
    (hcutoff : ∀ n : ℕ, ∃ (c : ℝ) (p : ℝ → BolzaMayerState E),
      0 ≤ c ∧ Continuous p ∧ (c ≠ 0 ∨ p a ≠ 0 ∨ p b ≠ 0) ∧
      IntervalIntegrable (fun t ↦ (A t).adjoint (p t)) volume a b ∧
      (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s)) ∧
      (∀ z, DG z = 0 → ⟪p a, z.1⟫ - ⟪p b, z.2⟫ = c * DΦ z) ∧
      ∀ (v : ℝ → FiniteRelaxedControl N U), Measurable v →
        (∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1) →
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t ∧ ‖(v t).2 i‖ ≤ r n) →
        frozenBolzaHamiltonianIntegral ref (r n) f p v a b ≤
        frozenBolzaHamiltonianIntegral ref (r n) f p ref a b) :
    ∃ p : C(Icc a b, BolzaMayerState E),
      (p ⟨a, left_mem_Icc.mpr hab⟩, p ⟨b, right_mem_Icc.mpr hab⟩) ∈
        bolzaMayerMultiplierEndpoints DΦ DG ∧
      (∀ t, p t ≠ 0) ∧
      (∀ t : Icc a b, p t = p ⟨a, left_mem_Icc.mpr hab⟩ +
        ∫ s in a..(t : ℝ), (-(A s).adjoint) (p (projIcc a b hab s))) ∧
      ∀ (v : ℝ → FiniteRelaxedControl N U), Measurable v →
        (∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1) →
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t) →
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f ref t⟫) ≤
        (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f v t⟫) := by
  classical
  choose c p hc hp hne hi hsol hends hcmp using hcutoff
  choose k q hk hq hqnorm hqends hqsol using fun n ↦
    exists_normalizedBolzaAdjoint hab hA hΦe hGe (hc n) (hp n) (hne n) (hi n) (hsol n) (hends n)
  have hAA : IntervalIntegrable (fun s ↦ -(A s).adjoint) volume a b := by
    apply IntervalIntegrable.neg
    apply intervalIntegrable_iff.2
    change Integrable (fun s ↦ (A s).adjoint) (volume.restrict (uIoc a b))
    exact (LinearIsometryEquiv.integrable_comp_iff (ContinuousLinearMap.adjoint (𝕜 := ℝ))).2 hA.def'
  refine exists_integratedPMP_of_frozenTruncations hab href hweights hrefmem hr hfb hfbmem
    hf hbound hbound₀ hfield hAA (isClosed_bolzaMayerMultiplierEndpoints DΦ DG)
    q hqnorm hqsol hqends ?_
  intro n v hv hw hg
  have heq (u : ℝ → FiniteRelaxedControl N U) :
      (∫ t in Icc a b, (finiteRelaxedBoundedTimes ref (r n)).indicator
        (fun s ↦ ⟪q n (projIcc a b hab s), relaxedSample f u s⟫) t) =
      (-k n) * frozenBolzaHamiltonianIntegral ref (r n) f (p n) u a b := by
    unfold frozenBolzaHamiltonianIntegral
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    by_cases hmem : t ∈ finiteRelaxedBoundedTimes ref (r n)
    · rw [indicator_of_mem hmem, indicator_of_mem hmem, projIcc_of_mem hab ht, hq n]
      simp only [real_inner_smul_left, inner_neg_left, neg_mul, mul_neg]
    · simp [indicator_of_notMem hmem]
  rw [heq ref, heq v]
  exact mul_le_mul_of_nonpos_left (hcmp n v hv hw hg) (neg_nonpos.mpr (hk n).le)

end Limit

end OptimalControl

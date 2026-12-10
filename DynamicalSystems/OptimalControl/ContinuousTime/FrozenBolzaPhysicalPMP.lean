/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FrozenBolzaMayerComparisons
import DynamicalSystems.Mathlib.Analysis.ODE.BackwardLinearAdjoint
import DynamicalSystems.OptimalControl.ContinuousTime.StateMultiplierCostate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Physical maximum principle from the frozen Bolza adjoint

The accumulated-cost coordinate has no influence on the lifted field. Its
adjoint component is therefore constant. Negating the limiting minimizing
adjoint gives the maximizing Hamiltonian convention and an ordinary state
covector on the physical time interval.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Interval

namespace OptimalControl

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M]

local notation "Y" => BolzaMayerState E
local notation "Dual" => E →L[ℝ] ℝ

/-- Lift the physical dynamics and running cost derivatives. The derivative
in the accumulated-cost direction vanishes. -/
def bolzaMayerJacobian (A : E →L[ℝ] E) (Lx : Dual) : Y →L[ℝ] Y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    ((A.prod Lx).comp (WithLp.fstL (p := 2) ℝ E ℝ))

@[simp] theorem bolzaMayerJacobian_apply (A : E →L[ℝ] E) (Lx : Dual) (y : Y) :
    bolzaMayerJacobian A Lx y = WithLp.toLp 2 (A y.fst, Lx y.fst) := rfl

/-- Splitting a physical-state derivative of the augmented field into its
two outputs recovers the lifted derivative. -/
theorem bolzaMayerJacobian_split (D : E →L[ℝ] Y) :
    bolzaMayerJacobian ((WithLp.fstL (p := 2) ℝ E ℝ).comp D)
      ((WithLp.sndL (p := 2) ℝ E ℝ).comp D) = D.comp (WithLp.fstL (p := 2) ℝ E ℝ) := by
  ext1 y
  exact WithLp.toLp_ofLp 2 (D y.fst)

/-- Project the two Mayer endpoints to the two physical endpoints. -/
def bolzaPhysicalEndpoints : (Y × Y) →L[ℝ] (E × E) :=
  (WithLp.fstL (p := 2) ℝ E ℝ).prodMap (WithLp.fstL (p := 2) ℝ E ℝ)

/-- The accumulated-cost contribution to the terminal objective differential. -/
def bolzaCostIncrement : (Y × Y) →L[ℝ] ℝ :=
  (WithLp.sndL (p := 2) ℝ E ℝ).comp (snd ℝ Y Y) -
    (WithLp.sndL (p := 2) ℝ E ℝ).comp (fst ℝ Y Y)

/-- Include a physical state direction with zero accumulated-cost component. -/
def bolzaStateInclusion : E →L[ℝ] Y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp (inl ℝ E ℝ)

/-- The maximizing physical costate of a minimizing lifted adjoint. -/
def bolzaMaximizingStateCovector : Y →L[ℝ] Dual :=
  -(((compL ℝ E Y ℝ).flip bolzaStateInclusion).comp (innerSL ℝ))

@[simp] theorem bolzaMaximizingStateCovector_apply (q : Y) (v : E) :
    bolzaMaximizingStateCovector q v = -⟪q.fst, v⟫ := by
  change -⟪q, WithLp.toLp 2 (v, 0)⟫ = _
  simp [WithLp.prod_inner_apply]

variable [FiniteDimensional ℝ E]

private theorem bolzaMayerJacobian_adjoint_snd (A : E →L[ℝ] E) (Lx : Dual) (q : Y) :
    ((bolzaMayerJacobian A Lx).adjoint q).snd = 0 := by
  have h := adjoint_inner_left (bolzaMayerJacobian A Lx) (bolzaCostDirection (E := E)) q
  simpa [WithLp.prod_inner_apply, bolzaCostDirection, Real.inner_apply] using h

private theorem bolzaMayerJacobian_project (A : E →L[ℝ] E) (Lx : Dual) (q : Y) :
    bolzaMaximizingStateCovector (-(bolzaMayerJacobian A Lx).adjoint q) =
      -((bolzaMaximizingStateCovector q).comp A + (-q.snd) • Lx) := by
  ext v
  change -⟪-((bolzaMayerJacobian A Lx).adjoint q), WithLp.toLp 2 (v, 0)⟫ = _
  rw [inner_neg_left, neg_neg, adjoint_inner_left]
  simp [WithLp.prod_inner_apply, mul_comm, add_comm]

set_option maxHeartbeats 450000 in
-- The integral derivative uses finite-dimensional Bochner differentiation.
private theorem ac_ae_hasDerivAt_of_forwardIntegral
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {a b : ℝ} (hab : a ≤ b) {p D : ℝ → X} (hD : IntervalIntegrable D volume a b)
    (hp : ∀ t ∈ Icc a b, p t = p a + ∫ s in a..t, D s) :
    AbsolutelyContinuousOnInterval p a b ∧
      ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt p (D t) t := by
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ p a) a b :=
    (LipschitzOnWith.of_dist_le_mul (f := fun _ : ℝ ↦ p a) (K := 0)
      (by simp)).absolutelyContinuousOnInterval
  have hInt : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in a..t, D s) a b := by
    refine BoundedState.absolutelyContinuousOnInterval_of_dist_le (K := 1)
      (hD.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc) fun s hs t ht ↦ ?_
    have hsD := hD.mono_set (uIcc_subset_uIcc_left hs)
    have htD := hD.mono_set (uIcc_subset_uIcc_left ht)
    rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left hsD htD,
      intervalIntegral.integral_interval_sub_left hsD.norm htD.norm, one_mul]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  have hAC := hconst.fun_add hInt
  refine ⟨hAC.congr (by rw [uIcc_of_le hab]; exact fun t ht ↦ (hp t ht).symm), ?_⟩
  filter_upwards [hD.ae_hasDerivAt_integral, (Ioo_ae_eq_Icc : Ioo a b =ᵐ[volume] Icc a b)]
    with t ht he htI
  have htI' := he.mpr htI
  refine ((ht (uIcc_of_le hab ▸ htI) a left_mem_uIcc).const_add (p a)).congr_of_eventuallyEq ?_
  exact eventuallyEq_of_mem (Icc_mem_nhds htI'.1 htI'.2) hp

/-- The physical state equation follows almost everywhere from the integral
law of the actual finite relaxed trajectory. -/
theorem FiniteRelaxedAdmissiblePair.physicalPath_absolutelyContinuous_ae_hasDerivAt
    {U : Type*} [MeasurableSpace U] {N : ℕ} {P : FiniteRelaxedBolzaData E U}
    (ref : FiniteRelaxedAdmissiblePair N P) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    AbsolutelyContinuousOnInterval ref.path a b ∧
      ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt ref.path (ref.velocity t) t := by
  intro a b
  have hD := (intervalIntegrable_iff_integrableOn_Icc_of_le ref.time_lt.le).2
    ref.velocity_integrable
  refine ac_ae_hasDerivAt_of_forwardIntegral ref.time_lt.le hD fun t ht ↦ ?_
  have h := ref.integral_law a (left_mem_Icc.mpr ref.time_lt.le) t ht ht.1
  rw [intervalIntegral.integral_of_le ht.1]
  exact eq_add_of_sub_eq' h

set_option maxHeartbeats 550000 in
-- Projecting the integral law uses the Hilbert product and two linear maps under the integral.
set_option maxSynthPendingDepth 20 in
/-- A nonzero lifted adjoint on the shared nominal equation gives a
nonpositive cost coefficient, an absolutely continuous physical adjoint,
and endpoint orthogonality in the maximizing convention. -/
theorem bolzaMayerAdjoint_physicalProjection {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → E →L[ℝ] E) (Lx : ℝ → Dual) {J : ℝ → Y →L[ℝ] Y}
    (hJ : IntervalIntegrable J volume a b)
    (hJform : ∀ᵐ t ∂volume.restrict (Icc a b), J t = bolzaMayerJacobian (A t) (Lx t))
    (g : (E × E) →L[ℝ] ℝ) (G : (E × E) →L[ℝ] M)
    (q : C(Icc a b, Y)) (hnz : ∀ t, q t ≠ 0)
    (hend : (q ⟨a, left_mem_Icc.mpr hab⟩, q ⟨b, right_mem_Icc.mpr hab⟩) ∈
      bolzaMayerMultiplierEndpoints (g.comp bolzaPhysicalEndpoints + bolzaCostIncrement)
        (G.comp bolzaPhysicalEndpoints))
    (hsol : ∀ t : Icc a b, q t = q ⟨a, left_mem_Icc.mpr hab⟩ +
      ∫ s in a..(t : ℝ), (-(J s).adjoint) (q (projIcc a b hab s))) :
    let p := fun t ↦ q (projIcc a b hab t)
    let c := -(p a).snd
    let costate := fun t ↦ bolzaMaximizingStateCovector (p t)
    let D := fun t ↦ -((costate t).comp (A t) + c • Lx t)
    c ≤ 0 ∧ (∀ t ∈ Icc a b, -(p t).snd = c) ∧
      (∀ t ∈ Icc a b, c ≠ 0 ∨ costate t ≠ 0) ∧ IntervalIntegrable D volume a b ∧
      AbsolutelyContinuousOnInterval costate a b ∧
      (∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt costate (D t) t) ∧
      ∀ z, G z = 0 → costate a z.1 - costate b z.2 = -c * g z := by
  intro p c costate D
  let W (t : ℝ) := (-(J t).adjoint) (p t)
  let S := WithLp.sndL (p := 2) ℝ E ℝ
  let B := bolzaMaximizingStateCovector (E := E)
  have hp : Continuous p := q.continuous.comp continuous_projIcc
  have hJ' : IntervalIntegrable (fun t ↦ -(J t).adjoint) volume a b := by
    apply IntervalIntegrable.neg
    apply intervalIntegrable_iff.2
    change Integrable (fun t ↦ (J t).adjoint) (volume.restrict (uIoc a b))
    exact (LinearIsometryEquiv.integrable_comp_iff (ContinuousLinearMap.adjoint (𝕜 := ℝ))).2 hJ.def'
  have hW : IntervalIntegrable W volume a b :=
    DynamicalSystems.intervalIntegrable_apply_of_continuousOn hab hJ' hp.continuousOn
  have hP (t : ℝ) (ht : t ∈ Icc a b) : p t = p a + ∫ s in a..t, W s := by
    simpa only [p, W, projIcc_of_mem hab ht, projIcc_of_mem hab (left_mem_Icc.mpr hab)]
      using hsol ⟨t, ht⟩
  have hind (t : ℝ) (ht : t ∈ Icc a b) : Ioc a t ⊆ Icc a b :=
    fun _ hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
  have hWsub (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable W volume a t :=
    hW.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ ht))
  have hS (t : ℝ) (ht : t ∈ Icc a b) : (p t).snd = (p a).snd := by
    have h := congrArg S (hP t ht)
    rw [map_add, ← S.intervalIntegral_comp_comm (hWsub t ht)] at h
    have hz : (∫ s in a..t, S (W s)) = 0 := by
      rw [intervalIntegral.integral_of_le ht.1]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono_set volume (hind t ht)) hJform] with s hs
      simp [S, W, hs, bolzaMayerJacobian_adjoint_snd]
    rwa [hz, add_zero] at h
  have hAD : (fun t ↦ B (W t)) =ᵐ[volume.restrict (Icc a b)] D := by
    filter_upwards [hJform, ae_restrict_mem measurableSet_Icc] with t ht htI
    change B ((-(J t).adjoint) (p t)) = -((B (p t)).comp (A t) + c • Lx t)
    rw [ht, neg_apply, bolzaMayerJacobian_project, hS t htI]
  have hD : IntervalIntegrable D volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (B.integrable_comp ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hW)).congr hAD
  have hcostate (t : ℝ) (ht : t ∈ Icc a b) : costate t = costate a + ∫ s in a..t, D s := by
    have h := congrArg B (hP t ht)
    rw [map_add, ← B.intervalIntegral_comp_comm (hWsub t ht)] at h
    change costate t = costate a + ∫ s in a..t, B (W s) at h
    rw [intervalIntegral.integral_of_le ht.1] at h ⊢
    rwa [integral_congr_ae (ae_mono (Measure.restrict_mono_set volume (hind t ht)) hAD)] at h
  obtain ⟨hAC, hder⟩ := ac_ae_hasDerivAt_of_forwardIntegral hab hD hcostate
  have hsign : c ≤ 0 := by
    change -(p a).snd ≤ 0
    rw [neg_nonpos]
    simpa [p, projIcc_of_mem hab (left_mem_Icc.mpr hab)] using hend.1
  refine ⟨hsign, fun t ht ↦ congrArg Neg.neg (hS t ht), ?_, hD, hAC, hder, ?_⟩
  · intro t ht
    by_contra! h
    have hs : (p t).snd = 0 := by
      rw [hS t ht]
      exact neg_eq_zero.mp h.1
    have he := congrArg (fun l : Dual ↦ l (p t).fst) h.2
    rw [zero_apply, bolzaMaximizingStateCovector_apply, real_inner_self_eq_norm_sq] at he
    have hf : (p t).fst = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(p t).fst‖])
    have hz : p t = 0 := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).injective
      exact Prod.ext hf hs
    exact hnz (projIcc a b hab t) hz
  · intro z hz
    let w := (bolzaStateInclusion z.1, bolzaStateInclusion z.2)
    have hw : bolzaPhysicalEndpoints w = z := rfl
    have hwCost : bolzaCostIncrement w = 0 := by
      simp [bolzaCostIncrement, w, bolzaStateInclusion]
    have he := hend.2 w (by simpa only [comp_apply, hw] using hz)
    simp only [add_apply, comp_apply, hw, hwCost, add_zero] at he
    change ⟪q ⟨b, right_mem_Icc.mpr hab⟩, WithLp.toLp 2 (z.2, 0)⟫ -
      ⟪q ⟨a, left_mem_Icc.mpr hab⟩, WithLp.toLp 2 (z.1, 0)⟫ =
      (q ⟨a, left_mem_Icc.mpr hab⟩).snd * g z at he
    simp only [costate, c, bolzaMaximizingStateCovector_apply, neg_neg, p,
      projIcc_of_mem hab (left_mem_Icc.mpr hab), projIcc_of_mem hab (right_mem_Icc.mpr hab)]
    simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero] at he
    rw [neg_sub_neg]
    exact he

section Hamiltonian

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- Physical Hamiltonian in the maximizing convention with nonpositive running-cost weight. -/
def FiniteRelaxedBolzaData.maxHamiltonian (P : FiniteRelaxedBolzaData E U)
    (c : ℝ) (costate : Dual) (t : ℝ) (x : E) (u : U) : ℝ :=
  c * P.runningCost (t, x, u) + costate (P.dynamics (t, x, u))

omit [FiniteDimensional ℝ E] [MeasurableSpace U] in
/-- The maximizing physical Hamiltonian is the negative of the lifted pairing. -/
theorem FiniteRelaxedBolzaData.maxHamiltonian_eq_neg_mayerPairing
    (P : FiniteRelaxedBolzaData E U) (t : ℝ) (x p : Y) (u : U) :
    P.maxHamiltonian (-p.snd) (bolzaMaximizingStateCovector p) t x.fst u =
      -⟪p, P.mayerField t x u⟫ := by
  simp [FiniteRelaxedBolzaData.maxHamiltonian, FiniteRelaxedBolzaData.mayerField,
    WithLp.prod_inner_apply, mul_comm, add_comm]

/-- Physical maximum principle for a fixed-horizon finite relaxed Bolza trajectory.
`A` and `Lx` are the averaged state derivative and running-cost derivative.
The endpoint derivative `G` describes the tangent space by its kernel. -/
structure IsFiniteRelaxedBolzaMaximumPrinciple
    {P : FiniteRelaxedBolzaData E U} (ref : FiniteRelaxedAdmissiblePair N P)
    (Ω : ℝ → Set U) (A : ℝ → E →L[ℝ] E) (Lx : ℝ → Dual)
    (g : (E × E) →L[ℝ] ℝ) (G : (E × E) →L[ℝ] M)
    (c : ℝ) (costate : ℝ → Dual) : Prop where
  cost_nonpos : c ≤ 0
  nontrivial : ∀ t ∈ Icc (ref.startTime : ℝ) ref.endTime, c ≠ 0 ∨ costate t ≠ 0
  state_ac : AbsolutelyContinuousOnInterval ref.path ref.startTime ref.endTime
  state_equation : ∀ᵐ t : ℝ, t ∈ Icc (ref.startTime : ℝ) ref.endTime →
    HasDerivAt ref.path (ref.velocity t) t
  adjoint_ac : AbsolutelyContinuousOnInterval costate ref.startTime ref.endTime
  adjoint_equation : ∀ᵐ t : ℝ, t ∈ Icc (ref.startTime : ℝ) ref.endTime →
    HasDerivAt costate (-((costate t).comp (A t) + c • Lx t)) t
  transversality : ∀ z, G z = 0 → costate ref.startTime z.1 - costate ref.endTime z.2 = -c * g z
  integrated_maximum : ∀ (v : ℝ → FiniteRelaxedControl N U), Measurable v →
    (∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1) →
    (∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime), ∀ i, (v t).2 i ∈ Ω t) →
    (∫ t in Icc (ref.startTime : ℝ) ref.endTime,
      ∑ i, (v t).1 i * P.maxHamiltonian c (costate t) t (ref.path t) ((v t).2 i)) ≤
    (∫ t in Icc (ref.startTime : ℝ) ref.endTime,
      ∑ i, (ref.control t).1 i *
        P.maxHamiltonian c (costate t) t (ref.path t) ((ref.control t).2 i))

set_option maxHeartbeats 600000 in
-- Convert the lifted inner-product comparison for every atom on the horizon.
set_option maxSynthPendingDepth 20 in
/-- Project the output of the integrated unbounded-control Mayer theorem to
the physical state and maximizing Hamiltonian. This uses the actual nominal
state equation and preserves comparison against every admissible relaxed law. -/
theorem FiniteRelaxedAdmissiblePair.physicalPMP_of_liftedPMP
    {P : FiniteRelaxedBolzaData E U} (ref : FiniteRelaxedAdmissiblePair N P)
    (Ω : ℝ → Set U) (A : ℝ → E →L[ℝ] E) (Lx : ℝ → Dual)
    (J : ℝ → Y →L[ℝ] Y) (hJ : IntervalIntegrable J volume ref.startTime ref.endTime)
    (hJform : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      J t = bolzaMayerJacobian (A t) (Lx t))
    (g : (E × E) →L[ℝ] ℝ) (G : (E × E) →L[ℝ] M) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let hab := ref.time_lt.le
    let proj := projIcc a b hab
    let f := fun z : ℝ × U ↦ P.mayerField z.1 (ref.mayerReference (proj z.1)) z.2
    ∀ q : C(Icc a b, Y), (∀ t, q t ≠ 0) →
      (q ⟨a, left_mem_Icc.mpr hab⟩, q ⟨b, right_mem_Icc.mpr hab⟩) ∈
        bolzaMayerMultiplierEndpoints (g.comp bolzaPhysicalEndpoints + bolzaCostIncrement)
          (G.comp bolzaPhysicalEndpoints) →
      (∀ t : Icc a b, q t = q ⟨a, left_mem_Icc.mpr hab⟩ +
        ∫ s in a..(t : ℝ), (-(J s).adjoint) (q (proj s))) →
      (∀ (v : ℝ → FiniteRelaxedControl N U), Measurable v →
        (∀ᵐ t ∂volume.restrict (Icc a b), (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1) →
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, (v t).2 i ∈ Ω t) →
        (∫ t in Icc a b, ⟪q (proj t), relaxedSample f ref.control t⟫) ≤
        (∫ t in Icc a b, ⟪q (proj t), relaxedSample f v t⟫)) →
      IsFiniteRelaxedBolzaMaximumPrinciple ref Ω A Lx g G (-(q (proj a)).snd)
        (fun t ↦ bolzaMaximizingStateCovector (q (proj t))) := by
  intro a b hab proj f q hnz hend hsol hmin
  let c := -(q (proj a)).snd
  let costate (t : ℝ) := bolzaMaximizingStateCovector (q (proj t))
  obtain ⟨hc, hconstant, hnonzero, _, hAC, hdiff, hends⟩ :=
    bolzaMayerAdjoint_physicalProjection hab A Lx hJ hJform g G q hnz hend hsol
  obtain ⟨hxAC, hxdiff⟩ := ref.physicalPath_absolutelyContinuous_ae_hasDerivAt
  refine ⟨hc, hnonzero, hxAC, hxdiff, hAC, hdiff, hends, ?_⟩
  intro v hv hw hg
  have hpair (u : ℝ → FiniteRelaxedControl N U) :
      (∫ t in Icc a b, ∑ i, (u t).1 i * P.maxHamiltonian c (costate t) t (ref.path t) ((u t).2 i)) =
      -(∫ t in Icc a b, ⟪q (proj t), relaxedSample f u t⟫) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hx : (ref.mayerReference (proj t)).fst = ref.path t := by
      rw [FiniteRelaxedAdmissiblePair.mayerReference_fst]
      exact congrArg (fun s : Icc a b ↦ ref.path s) (projIcc_of_mem hab ht)
    have he (w : U) : P.maxHamiltonian c (costate t) t (ref.path t) w = -⟪q (proj t), f (t,w)⟫ := by
      have hc_eq : -(q (proj t)).snd = c := hconstant t ht
      rw [← hc_eq, ← hx]
      exact P.maxHamiltonian_eq_neg_mayerPairing t _ _ w
    simp only [he, relaxedSample, inner_sum, real_inner_smul_right, mul_neg, Finset.sum_neg_distrib]
  change (∫ t in Icc a b, ∑ i, (v t).1 i *
    P.maxHamiltonian c (costate t) t (ref.path t) ((v t).2 i)) ≤
    ∫ t in Icc a b, ∑ i, (ref.control t).1 i *
      P.maxHamiltonian c (costate t) t (ref.path t) ((ref.control t).2 i)
  rw [hpair v, hpair ref.control]
  exact neg_le_neg (hmin v hv hw hg)

end Hamiltonian

section CutoffApplication

variable {U : Type*} [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ M]

local notation "N" => (Module.finrank ℝ (E × ℝ) + 1)

set_option maxHeartbeats 650000 in
-- Apply the integrated cutoff theorem with the derivatives of the lifted endpoint data.
set_option maxSynthPendingDepth 20 in
/-- An actual fixed-horizon optimum with analytic cutoff data satisfies the
physical maximizing principle, including the state and adjoint equations and
the physical joint-endpoint condition. -/
theorem exists_physicalBolzaPMP_of_bolzaMinimum_cutoffData
    {P : FiniteRelaxedBolzaData E U} (ref : FiniteRelaxedAdmissiblePair N P)
    {Ω : ℝ → Set U} (hΩ : ∀ t x u, (t, x, u) ∈ P.controlGraph ↔ u ∈ Ω t)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair N P, q.startTime = ref.startTime →
      q.endTime = ref.endTime → ref.objective ≤ q.objective)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {fallback : ℕ → ℝ → U} (hfb : ∀ n, Measurable (fallback n))
    (hfbmem : ∀ n, ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      fallback n t ∈ Ω t ∧ ‖fallback n t‖ ≤ r n)
    (A : ℝ → E →L[ℝ] E) (Lx : ℝ → Dual) (J : ℝ → Y →L[ℝ] Y)
    (hJ : IntervalIntegrable J volume ref.startTime ref.endTime)
    (hJform : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      J t = bolzaMayerJacobian (A t) (Lx t))
    (level : E × E → M) (g : (E × E) →L[ℝ] ℝ) (G : (E × E) →L[ℝ] M)
    (hregular : Function.Surjective G)
    (hdata : ∀ n,
      let Pk := P.freezeOutside (finiteRelaxedBoundedTimes ref.control (r n)) ref.control (r n)
      ∀ q : FiniteRelaxedAdmissiblePair N Pk, q.startTime = ref.startTime →
        q.endTime = ref.endTime → q.path = ref.path →
        q.control = truncateFiniteRelaxedControl ref.control (fallback n) (r n) →
        FrozenBolzaAnalyticData q J (fun z ↦ level (bolzaPhysicalEndpoints z))
          (g.comp bolzaPhysicalEndpoints + bolzaCostIncrement) (G.comp bolzaPhysicalEndpoints))
    (bound : ℝ → ℝ) (hbound : IntegrableOn bound (Icc (ref.startTime : ℝ) ref.endTime))
    (hbound₀ : 0 ≤ᵐ[volume.restrict (Icc (ref.startTime : ℝ) ref.endTime)] bound) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let x := fun t ↦ ref.mayerReference (projIcc a b ref.time_lt.le t)
    let f := fun z : ℝ × U ↦ P.mayerField z.1 (x z.1) z.2
    Measurable f →
    (∀ᵐ t ∂volume.restrict (Icc a b), ∀ v ∈ Ω t, ‖f (t, v)‖ ≤ bound t) →
    ∃ (c : ℝ) (costate : ℝ → Dual),
      IsFiniteRelaxedBolzaMaximumPrinciple ref Ω A Lx g G c costate := by
  intro a b x f hf hfbound
  have hproj : Function.Surjective (bolzaPhysicalEndpoints (E := E)) :=
    fun z ↦ ⟨(bolzaStateInclusion z.1, bolzaStateInclusion z.2), rfl⟩
  let e : Y × Y := (bolzaCostDirection, 0)
  have he : bolzaPhysicalEndpoints e = 0 := rfl
  have hi : bolzaCostIncrement e = -1 := by
    simp [bolzaCostIncrement, e, bolzaCostDirection]
  let DΦ : (Y × Y) →L[ℝ] ℝ := g.comp bolzaPhysicalEndpoints + bolzaCostIncrement
  have hΦe : DΦ e = -1 := by
    change (g.comp bolzaPhysicalEndpoints) e + bolzaCostIncrement e = -1
    simp only [comp_apply, he, map_zero, hi, zero_add]
  have hGe : G.comp bolzaPhysicalEndpoints e = 0 := by simp only [comp_apply, he, map_zero]
  obtain ⟨p, hpends, hnz, hsol, hmin⟩ :=
    exists_integratedBolzaPMP_of_bolzaMinimum_cutoffData ref hΩ hopt hr hfb hfbmem hJ
      (hregular.comp hproj) hΦe hGe hdata bound hbound hbound₀ hf hfbound
  exact ⟨_, _, ref.physicalPMP_of_liftedPMP Ω A Lx J hJ hJform g G p hnz hpends hsol hmin⟩

end CutoffApplication

section Pointwise

variable {U : Type*} [NormedAddCommGroup U] [MeasurableSpace U]
  [SecondCountableTopology U] {N : ℕ}

set_option maxHeartbeats 540000 in
-- Localize the real-valued Hamiltonian through the finite weighted sample theorem.
omit [FiniteDimensional ℝ E] in
/-- For a fixed admissible control set, the physical integrated comparison
gives one full-measure set on which every positive-weight atom maximizes
the physical Hamiltonian over all admissible controls. -/
theorem IsFiniteRelaxedBolzaMaximumPrinciple.ae_atoms_maximize
    {P : FiniteRelaxedBolzaData E U} {ref : FiniteRelaxedAdmissiblePair N P}
    {A : ℝ → E →L[ℝ] E} {Lx : ℝ → Dual} {g : (E × E) →L[ℝ] ℝ} {G : (E × E) →L[ℝ] M}
    {c : ℝ} {costate : ℝ → Dual} {C : Set U}
    (hPMP : IsFiniteRelaxedBolzaMaximumPrinciple ref (fun _ ↦ C) A Lx g G c costate)
    (hmem : ∀ᵐ t ∂volume.restrict (Icc (ref.startTime : ℝ) ref.endTime),
      ∀ i, (ref.control t).2 i ∈ C) :
    let a : ℝ := ref.startTime
    let b : ℝ := ref.endTime
    let H (z : ℝ × U) := P.maxHamiltonian c (costate z.1) z.1 (ref.path z.1) z.2
    Measurable H →
    (∃ bound : ℝ → ℝ, IntegrableOn bound (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u ∈ C, ‖H (t,u)‖ ≤ bound t) →
    (∀ᵐ t ∂volume.restrict (Icc a b), Continuous (fun u : C ↦ H (t,u))) →
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, 0 < (ref.control t).1 i → ∀ u ∈ C,
      H (t,u) ≤ H (t,(ref.control t).2 i) := by
  intro a b H hm hb hc
  obtain ⟨bound, hbound, hHbound⟩ := hb
  let f (z : ℝ × U) := -H z
  let hab := ref.time_lt.le
  let p : C(Icc a b, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
  have href : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∀ i, 0 ≤ (ref.control t).1 i) ∧ (∑ i, (ref.control t).1 i) = 1 :=
    ref.graph_mem.mono fun _ h ↦ ⟨h.1, h.2.1⟩
  have hfnorm : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u ∈ C, ‖f (t,u)‖ ≤ bound t := by
    simpa only [f, norm_neg] using hHbound
  have hfcont : ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (fun u : C ↦ f (t,u)) :=
    hc.mono fun _ h ↦ h.neg
  have hpair (v : ℝ → FiniteRelaxedControl N U) :
      (∫ t in Icc a b, ⟪p (projIcc a b hab t), relaxedSample f v t⟫) =
      -(∫ t in Icc a b, ∑ i, (v t).1 i * H (t, (v t).2 i)) := by
    rw [← integral_neg]
    apply integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    change ⟪(1 : ℝ), relaxedSample f v t⟫ = -(∑ i, (v t).1 i * H (t, (v t).2 i))
    simp [relaxedSample, f, Finset.sum_neg_distrib]
  have h := ae_minimizing_atoms_of_integrated_relaxedSample (f := f) hab C
    ref.measurable_control href hmem hm.neg hbound hfnorm hfcont p (fun v hv hs hvC ↦ by
      rw [hpair ref.control, hpair v]
      exact neg_le_neg (hPMP.integrated_maximum v hv hs hvC))
  filter_upwards [h] with t ht i hi u hu
  have ht' := ht i hi u hu
  change ⟪(1 : ℝ), -H (t, (ref.control t).2 i)⟫ ≤ ⟪(1 : ℝ), -H (t,u)⟫ at ht'
  simpa only [Real.inner_apply, mul_one, one_mul, neg_le_neg_iff] using ht'

end Pointwise

end OptimalControl

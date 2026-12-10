/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.EndpointInequalitySlack
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeRelaxedPMP
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimePMPReindex
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Physical Pontryagin multipliers for a finite family of endpoint inequalities. -/

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff Interval Topology

namespace OptimalControl

attribute [local instance] Classical.decEq

variable {E M U I : Type*} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

local notation "Slack" => (I → ℝ)
local notation "SlackBox" => EndpointSlackBox I
local notation "SlackControl" => EndpointSlackControl I U
local notation "Endpoint" => (ℝ × E) × (ℝ × E)
local notation "SlackEndpoint" => (ℝ × (E × Slack)) × (ℝ × (E × Slack))
local notation "Dual" => E →L[ℝ] ℝ
local notation "SlackDual" => (E × Slack) →L[ℝ] ℝ

/-- Pontryagin conditions with one nonnegative multiplier per endpoint inequality.
The sign convention is minimization of the physical Hamiltonian. -/
structure IsEndpointInequalityPMP
    (a b : ℝ) (bounds : Slack) (X : ℝ → E) (ν : ℝ → Measure U)
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (L : (ℝ × E) → U → ℝ) (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (DG : Endpoint →L[ℝ] M) (dg : Endpoint →L[ℝ] ℝ) (DB : Endpoint →L[ℝ] Slack)
    (c : ℝ) (β : Slack) (p : ℝ → Dual) : Prop where
  cost_nonneg : 0 ≤ c
  inequality_nonneg : ∀ i, 0 ≤ β i
  complementary_slackness : ∀ i, β i * bounds i = 0
  adjoint_ac : AbsolutelyContinuousOnInterval p a b
  adjoint_equation :
    ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt p
      (∫ u, controlHamiltonianStateDerivative c DL DF (t, X t) (p t) u ∂ν t) t
  minimum :
    ∀ᵐ t : ℝ, t ∈ Icc a b → ∀ u,
      (∫ v, controlHamiltonian c L F ((t, X t), p t) v ∂ν t) ≤
        controlHamiltonian c L F ((t, X t), p t) u
  transversality :
    let m := fun t ↦ sInf (range (controlHamiltonian c L F ((t, X t), p t)))
    ∀ η ∈ DG.ker, m a * η.1.1 + p a η.1.2 - m b * η.2.1 - p b η.2.2 - c * dg η =
      ∑ i, β i * DB η i
  nontrivial : ¬ (c = 0 ∧ β = 0 ∧ ∀ t ∈ Icc a b, p t = 0)

private def dropSlack : (ℝ × (E × Slack)) →L[ℝ] ℝ × E :=
  (fst ℝ ℝ (E × Slack)).prod ((fst ℝ E Slack).comp (snd ℝ ℝ (E × Slack)))

private def dropEndpointSlack : SlackEndpoint →L[ℝ] Endpoint :=
  (dropSlack (I := I)).prodMap dropSlack

private def slackStart : SlackEndpoint →L[ℝ] Slack :=
  (snd ℝ E Slack).comp ((snd ℝ ℝ (E × Slack)).comp (fst ℝ _ _))

private def slackEnd : SlackEndpoint →L[ℝ] Slack :=
  (snd ℝ E Slack).comp ((snd ℝ ℝ (E × Slack)).comp (snd ℝ _ _))

local notation "RawChart" => (M × (Slack × Slack))
local notation "Chart" => EuclideanSpace ℝ (Fin (Module.finrank ℝ RawChart))

private noncomputable def chartCoordinates : RawChart ≃L[ℝ] Chart :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

private noncomputable def slackChart (G : Endpoint → M) (B : Endpoint → Slack)
    (z : SlackEndpoint) : Chart :=
  chartCoordinates (G (dropEndpointSlack z), slackStart z, B (dropEndpointSlack z) + slackEnd z)

private noncomputable def slackChartDerivative (DG : Endpoint →L[ℝ] M)
    (DB : Endpoint →L[ℝ] Slack) : SlackEndpoint →L[ℝ] Chart :=
  chartCoordinates.toContinuousLinearMap.comp
    ((DG.comp dropEndpointSlack).prod (slackStart.prod (DB.comp dropEndpointSlack + slackEnd)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem slackChartDerivative_surjective (DG : Endpoint →L[ℝ] M)
    (DB : Endpoint →L[ℝ] Slack) (hDG : Function.Surjective DG) :
    Function.Surjective (slackChartDerivative DG DB) := by
  intro z
  let y := (chartCoordinates (M := M) (I := I)).symm z
  obtain ⟨η, h⟩ := hDG y.1
  refine ⟨((η.1.1, η.1.2, y.2.1), (η.2.1, η.2.2, y.2.2 - DB η)), ?_⟩
  trans chartCoordinates y
  · apply congrArg (chartCoordinates (M := M) (I := I))
    exact Prod.ext h (Prod.ext rfl (by change DB η + (y.2.2 - DB η) = y.2.2; abel))
  · exact (chartCoordinates (M := M) (I := I)).apply_symm_apply z

private noncomputable def spatialCovector : SlackDual →L[ℝ] Dual :=
  (compL ℝ E (E × Slack) ℝ).flip (inl ℝ E Slack)

private noncomputable def slackCovector : SlackDual →L[ℝ] (Slack →L[ℝ] ℝ) :=
  (compL ℝ Slack (E × Slack) ℝ).flip (inr ℝ E Slack)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem slackCovector_split (p : SlackDual) (x : E) (s : Slack) :
    p (x, s) = spatialCovector p x + slackCovector p s := by
  have he : (x, s) = (x, 0) + (0, s) := by simp
  rw [he, map_add]
  rfl

private theorem slackCoefficients (q : Slack →L[ℝ] ℝ) (s : Slack) :
    q s = ∑ i, s i * q (Pi.single i 1) := by
  classical
  have hs : (∑ i, s i • (Pi.single i 1 : Slack)) = s := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  conv_lhs => rw [← hs]
  simp [smul_eq_mul]

omit [Fintype I] in
private theorem endpointSlackRate_update (k : ℝ) (w : SlackBox) (i : I)
    (z : Icc (0 : ℝ) 1) :
    endpointSlackRate k (Function.update w i z) =
      endpointSlackRate k w + (k * ((z : ℝ) - (w i : ℝ))) • Pi.single i 1 := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [endpointSlackRate]
    ring
  · simp [endpointSlackRate, Function.update_of_ne hj, Pi.single_eq_of_ne hj]

omit [Fintype I] in
private theorem box_dual_signs (k : ℝ) (hk : 0 < k) (w : SlackBox)
    (hw : ∀ i, (w i : ℝ) < 1) (q : Slack →L[ℝ] ℝ)
    (hmax : ∀ v, q (endpointSlackRate k v) ≤ q (endpointSlackRate k w)) :
    (∀ i, q (Pi.single i 1) ≤ 0) ∧ (∀ i, 0 < (w i : ℝ) → q (Pi.single i 1) = 0) := by
  classical
  have hchange (i : I) (z : Icc (0 : ℝ) 1) :
      k * ((z : ℝ) - (w i : ℝ)) * q (Pi.single i 1) ≤ 0 := by
    have h := hmax (Function.update w i z)
    rw [endpointSlackRate_update, map_add, map_smul, smul_eq_mul] at h
    linarith
  have hn (i : I) : q (Pi.single i 1) ≤ 0 := by
    have h := hchange i ⟨1, by simp⟩
    exact nonpos_of_mul_nonpos_right h (mul_pos hk (sub_pos.mpr (hw i)))
  refine ⟨hn, fun i hwi ↦ le_antisymm (hn i) ?_⟩
  have h := hchange i ⟨0, by simp⟩
  by_contra! hneg
  exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg hk (show (0 : ℝ) - w i < 0 by linarith)) hneg)

private theorem eq_left_of_ae_deriv_zero {a b : ℝ} (hab : a ≤ b) {p : ℝ → ℝ}
    (hp : AbsolutelyContinuousOnInterval p a b)
    (hder : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt p 0 t) :
    ∀ t ∈ Icc a b, p t = p a := by
  intro t ht
  have hAC := hp.mono (show uIcc a t ⊆ uIcc a b by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2)
  have he : (∫ s in a..t, deriv p s) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    trans ∫ _s in Ioc a t, (0 : ℝ)
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (μ := volume) (s := Ioc a t) hder] with s hs h
      exact (h ⟨hs.1.le, hs.2.trans ht.2⟩).deriv
    · simp
  rw [hAC.integral_deriv_eq_sub] at he
  exact sub_eq_zero.mp he
private def slackDynamicsDerivative (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (z : ℝ × (E × Slack)) (u : SlackControl) : (ℝ × (E × Slack)) →L[ℝ] E × Slack :=
  ((DF (dropSlack z) u.1).comp dropSlack).prod 0

private def slackCostDerivative (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (z : ℝ × (E × Slack)) (u : SlackControl) : (ℝ × (E × Slack)) →L[ℝ] ℝ :=
  (DL (dropSlack z) u.1).comp dropSlack

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MetricSpace U] [MeasurableSpace U]
  [BorelSpace U] [CompactSpace U] [Nonempty U] in
private theorem slackHamiltonian_apply (c k t : ℝ) (x : E) (r : Slack) (Q : SlackDual)
    (F : (ℝ × E) → U → E) (L : (ℝ × E) → U → ℝ) (u : SlackControl) :
    controlHamiltonian c (endpointSlackRunningCost L) (endpointSlackDynamics k F)
        ((t, x, r), Q) u =
      controlHamiltonian c L F ((t, x), spatialCovector Q) u.1 -
        slackCovector Q (endpointSlackRate k u.2) := by
  change c * L (t, x) u.1 - Q (F (t, x) u.1, endpointSlackRate k u.2) = _
  rw [slackCovector_split Q]
  unfold controlHamiltonian
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MetricSpace U] [MeasurableSpace U]
  [BorelSpace U] [CompactSpace U] [Nonempty U] in
private theorem slackHamiltonianDerivative_apply (c t : ℝ) (x : E) (r : Slack)
    (Q : SlackDual) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ) (u : SlackControl) (v : E × Slack) :
    controlHamiltonianStateDerivative (E := E × Slack) (U := SlackControl) c
        (slackCostDerivative (I := I) DL) (slackDynamicsDerivative (I := I) DF)
        (t, x, r) Q u v =
      controlHamiltonianStateDerivative (E := E) (U := U) c DL DF
        (t, x) (spatialCovector (I := I) Q) u.1 v.1 := by
  rfl

omit [Fintype I] [MetricSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U] in
private theorem integral_slack_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : SlackBox) (ν : Measure U) (g : SlackControl → Y) (hg : StronglyMeasurable g) :
    ∫ u, g u ∂(ν.map (fun v ↦ (v, w))) = ∫ u, g (u, w) ∂ν :=
  integral_map_of_stronglyMeasurable (measurable_id.prodMk measurable_const) hg

omit [Fintype I] [MeasurableSpace U] [BorelSpace U] in
private theorem sInf_slack_eq [Finite I] (H : U → ℝ) (hH : Continuous H) (k : ℝ)
    (q : Slack →L[ℝ] ℝ) (hk : 0 ≤ k) (hq : ∀ i, q (Pi.single i 1) ≤ 0) :
    sInf (range (fun v : SlackControl ↦ H v.1 - q (endpointSlackRate k v.2))) = sInf (range H) := by
  classical
  let _ := Fintype.ofFinite I
  let R := range (fun v : SlackControl ↦ H v.1 - q (endpointSlackRate k v.2))
  let z : SlackBox := fun _ ↦ ⟨0, by simp⟩
  have hz : endpointSlackRate k z = 0 := by ext i; simp [endpointSlackRate, z]
  have hB : BddBelow (range H) := (isCompact_range hH).bddBelow
  have hlower : ∀ y ∈ R, sInf (range H) ≤ y := by
    rintro y ⟨v, rfl⟩
    apply (csInf_le hB (mem_range_self v.1)).trans
    have hm : q (endpointSlackRate k v.2) ≤ 0 := by
      rw [slackCoefficients]
      exact Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk (v.2 i).2.1) (hq i)
    linarith only [hm]
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨(Classical.choice ‹Nonempty U›, z), rfl⟩⟩ hlower)
  apply le_csInf (range_nonempty H)
  rintro y ⟨u, rfl⟩
  apply csInf_le ⟨_, hlower⟩
  exact ⟨(u, z), by simp [hz]⟩

set_option maxHeartbeats 900000 in
-- Projecting the adjoint uses continuity on the compact control space and the integral CLM rules.
omit [FiniteDimensional ℝ E] [CompleteSpace E] [Nonempty U] in
private theorem slackAdjoint_project
    {a b : ℝ} (hab : a ≤ b) (w : SlackBox) (X : ℝ → E) (r : ℝ → Slack)
    (ν : ℝ → Measure U) (νs : ℝ → Measure SlackControl)
    (hνs : ∀ t, IsProbabilityMeasure (νs t))
    (hmap : ∀ᵐ t : ℝ, t ∈ Icc a b → νs t = (ν t).map (fun u ↦ (u, w)))
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (hDF : Continuous (Function.uncurry DF)) (hDL : Continuous (Function.uncurry DL))
    (c : ℝ) (Q : ℝ → SlackDual) (hAC : AbsolutelyContinuousOnInterval Q a b)
    (hder : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt Q
      (∫ u, controlHamiltonianStateDerivative (E := E × Slack) (U := SlackControl) c
        (slackCostDerivative (I := I) DL) (slackDynamicsDerivative (I := I) DF)
        (t, X t, r t) (Q t) u ∂νs t) t) :
    let p (t : ℝ) := spatialCovector (Q t)
    let q (t : ℝ) := slackCovector (Q t)
    (∀ t ∈ Icc a b, q t = q a) ∧
      (∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt p
        (∫ u, controlHamiltonianStateDerivative c DL DF (t, X t) (p t) u ∂ν t) t) := by
  let p (t : ℝ) := spatialCovector (Q t)
  let q (t : ℝ) := slackCovector (Q t)
  let D (t : ℝ) := controlHamiltonianStateDerivative c DL DF (t, X t) (p t)
  let Ds (t : ℝ) := controlHamiltonianStateDerivative (E := E × Slack) (U := SlackControl) c
    (slackCostDerivative (I := I) DL) (slackDynamicsDerivative (I := I) DF)
    (t, X t, r t) (Q t)
  have hD (t : ℝ) : Continuous (D t) := by
    exact (((hDL.comp (continuous_const.prodMk continuous_id)).const_smul c).sub
      ((hDF.comp (continuous_const.prodMk continuous_id)).const_clm_comp (p t))).clm_comp_const _
  have hDs_eq (t : ℝ) (v : SlackControl) :
      Ds t v = (D t v.1).comp (fst ℝ E Slack) :=
    ContinuousLinearMap.ext fun z ↦ slackHamiltonianDerivative_apply _ _ _ _ _ _ _ _ z
  have hDs (t : ℝ) : Continuous (Ds t) := by
    rw [show Ds t = (fun v ↦ (D t v.1).comp (fst ℝ E Slack)) from funext (hDs_eq t)]
    exact ((hD t).comp continuous_fst).clm_comp_const _
  have hQint (t : ℝ) : Integrable (Ds t) (νs t) := by
    let : IsProbabilityMeasure (νs t) := hνs t
    exact (hDs t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq (t : ℝ) (ht : t ∈ Icc a b) : q t = q a := by
    apply ContinuousLinearMap.ext
    intro z
    let ev : SlackDual →L[ℝ] ℝ := apply ℝ ℝ (0, z)
    have hqder : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt (fun s ↦ q s z) 0 t := by
      filter_upwards [hder] with t hd htI
      have hh := ev.hasFDerivAt.comp_hasDerivAt t (hd htI)
      refine hh.congr_deriv ?_
      change ev (∫ u, Ds t u ∂νs t) = 0
      rw [← ev.integral_comp_comm (hQint t)]
      have he (u : SlackControl) : ev (Ds t u) = 0 := by
        rw [hDs_eq]
        change D t u.1 0 = 0
        exact map_zero _
      simp [he]
    exact eq_left_of_ae_deriv_zero hab
      (ev.lipschitzWith.comp_absolutelyContinuousOnInterval hAC) hqder t ht
  have hpder : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt p (∫ u, D t u ∂ν t) t := by
    filter_upwards [hder, hmap] with t ht hm htI
    have hh := spatialCovector.hasFDerivAt.comp_hasDerivAt t (ht htI)
    refine hh.congr_deriv ?_
    change spatialCovector (∫ u, Ds t u ∂νs t) = ∫ u, D t u ∂ν t
    rw [← spatialCovector.integral_comp_comm (hQint t), hm htI]
    rw [integral_slack_map w _ (fun u ↦ spatialCovector (Ds t u))
      (spatialCovector.continuous.comp (hDs t)).stronglyMeasurable]
    rfl
  exact ⟨hq, hpder⟩

set_option maxHeartbeats 500000 in
-- Eliminate the product occupation measure and test all slack controls.
omit [Fintype I] [Nonempty U] in
private theorem slackHamiltonian_compare
    {a b k : ℝ} (hab : a < b) (w : SlackBox) (q : Slack →L[ℝ] ℝ)
    (ν : ℝ → Measure U) (νs : ℝ → Measure SlackControl)
    (hν : ∀ t, IsProbabilityMeasure (ν t))
    (hmap : ∀ᵐ t : ℝ, t ∈ Icc a b → νs t = (ν t).map (fun u ↦ (u, w)))
    (H : ℝ → U → ℝ) (Hs : ℝ → SlackControl → ℝ)
    (hH : ∀ t, Continuous (H t)) (hHs : ∀ t, StronglyMeasurable (Hs t))
    (hHs_eq : ∀ t ∈ Icc a b, ∀ u,
      Hs t u = H t u.1 - q (endpointSlackRate k u.2))
    (hmin : ∀ᵐ t : ℝ, t ∈ Icc a b → ∀ u, (∫ v, Hs t v ∂νs t) ≤ Hs t u) :
    (∀ᵐ t : ℝ, t ∈ Icc a b → ∀ u, (∫ v, H t v ∂ν t) ≤ H t u) ∧
      (∀ v, q (endpointSlackRate k v) ≤ q (endpointSlackRate k w)) := by
  have hcompare : ∀ᵐ t : ℝ, t ∈ Icc a b → ∀ u (v : SlackBox),
      (∫ u', H t u' ∂ν t) - q (endpointSlackRate k w) ≤ H t u - q (endpointSlackRate k v) := by
    filter_upwards [hmin, hmap] with t ht hm htI u v
    let : IsProbabilityMeasure (ν t) := hν t
    have hi : Integrable (H t) (ν t) :=
      (hH t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hh := ht htI (u, v)
    rw [hm htI, integral_slack_map w _ _ (hHs t)] at hh
    simpa only [hHs_eq t htI, integral_sub hi (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul] using hh
  have hcompareSlack (v : SlackBox) :
      q (endpointSlackRate k v) ≤ q (endpointSlackRate k w) := by
    have hcomp := (ae_restrict_iff' measurableSet_Icc).mpr hcompare
    have hpos : volume (Icc a b) ≠ 0 := by
      rw [Real.volume_Icc]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    obtain ⟨t, _, ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos hcomp
    let : IsProbabilityMeasure (ν t) := hν t
    have hi : Integrable (H t) (ν t) :=
      (hH t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := integral_mono
      (integrable_const (μ := ν t) ((∫ u', H t u' ∂ν t) - q (endpointSlackRate k w)))
      (hi.sub (integrable_const (q (endpointSlackRate k v)))) (fun u ↦ ht u v)
    change (∫ _ : U, (∫ u', H t u' ∂ν t) - q (endpointSlackRate k w) ∂ν t) ≤
      (∫ u, H t u - q (endpointSlackRate k v) ∂ν t) at h
    rw [integral_const, integral_sub hi (integrable_const _), integral_const] at h
    simp only [probReal_univ, smul_eq_mul, one_mul] at h
    linarith only [h]
  refine ⟨?_, hcompareSlack⟩
  filter_upwards [hcompare] with t ht htI u
  exact (sub_le_sub_iff_right _).mp (ht htI u w)

set_option maxHeartbeats 500000 in
-- Check the tangent equation after eliminating the terminal slack variation.
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem slackEndpoint_project {a b : ℝ} (m ms : ℝ → ℝ)
    (hma : ms a = m a) (hmb : ms b = m b)
    (DG : Endpoint →L[ℝ] M) (dg : Endpoint →L[ℝ] ℝ) (DB : Endpoint →L[ℝ] Slack)
    (c : ℝ) (Q : ℝ → SlackDual)
    (hq : slackCovector (Q b) = slackCovector (Q a))
    (htan : ∀ η ∈ (slackChartDerivative DG DB).ker,
      ms a * η.1.1 + Q a η.1.2 - ms b * η.2.1 - Q b η.2.2 - c * dg (dropEndpointSlack η) = 0) :
    let p (t : ℝ) := spatialCovector (Q t)
    let β (i : I) := -slackCovector (Q a) (Pi.single i 1)
    ∀ η ∈ DG.ker, m a * η.1.1 + p a η.1.2 - m b * η.2.1 - p b η.2.2 - c * dg η =
      ∑ i, β i * DB η i := by
  let p (t : ℝ) := spatialCovector (Q t)
  let q (t : ℝ) := slackCovector (Q t)
  let β (i : I) := -q a (Pi.single i 1)
  change q b = q a at hq
  dsimp only
  intro η hη
  let ξ : SlackEndpoint := ((η.1.1, η.1.2, 0), (η.2.1, η.2.2, -DB η))
  have hξ : ξ ∈ (slackChartDerivative DG DB).ker := by
    have hh : DG η = 0 := hη
    change chartCoordinates (DG η, 0, DB η + -DB η) = 0
    rw [hh, add_neg_cancel]
    exact map_zero (chartCoordinates (M := M) (I := I)).toContinuousLinearMap
  have h := htan ξ hξ
  change ms a * η.1.1 + Q a (η.1.2, 0) -
    ms b * η.2.1 - Q b (η.2.2, -DB η) - c * dg η = 0 at h
  rw [hma, hmb, slackCovector_split, slackCovector_split] at h
  change m a * η.1.1 + (p a η.1.2 + q a 0) - m b * η.2.1 -
    (p b η.2.2 + q b (-DB η)) - c * dg η = 0 at h
  rw [map_zero, hq, map_neg] at h
  have hsum : (∑ i, β i * DB η i) = -(q a (DB η)) := by
    rw [slackCoefficients, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [β]; ring
  rw [hsum]
  linarith only [h]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem slackCovector_nontrivial {a b : ℝ} (c : ℝ) (Q : ℝ → SlackDual)
    (hq : ∀ t ∈ Icc a b, slackCovector (Q t) = slackCovector (Q a))
    (hnt : ¬ (c = 0 ∧ ∀ t ∈ Icc a b, Q t = 0)) :
    let p (t : ℝ) := spatialCovector (Q t)
    let β (i : I) := -slackCovector (Q a) (Pi.single i 1)
    ¬ (c = 0 ∧ β = 0 ∧ ∀ t ∈ Icc a b, p t = 0) := by
  let p (t : ℝ) := spatialCovector (Q t)
  let q (t : ℝ) := slackCovector (Q t)
  change ∀ t ∈ Icc a b, q t = q a at hq
  dsimp only
  rintro ⟨hc₀, hβ₀, hp₀⟩
  change ∀ t ∈ Icc a b, p t = 0 at hp₀
  apply hnt
  refine ⟨hc₀, fun t ht ↦ ?_⟩
  apply ContinuousLinearMap.ext
  rintro ⟨z, s⟩
  rw [slackCovector_split]
  change p t z + q t s = 0
  rw [hq t ht, hp₀ t ht, slackCoefficients]
  have hzero (i : I) : q a (Pi.single i 1) = 0 := neg_eq_zero.mp (congrFun hβ₀ i)
  simp [hzero]

set_option maxHeartbeats 1300000 in
-- Project the integral conditions and endpoint relation through the slack coordinates.
set_option maxSynthPendingDepth 20 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem endpointInequality_project
    {a b k : ℝ} (hab : a < b) (hk : 0 < k) (w : SlackBox)
    (hw : ∀ i, (w i : ℝ) < 1) (bounds : Slack)
    (hslack : (b - a) • endpointSlackRate k w = -bounds)
    (X : ℝ → E) (r : ℝ → Slack) (ν : ℝ → Measure U) (νs : ℝ → Measure SlackControl)
    (hν : ∀ t, IsProbabilityMeasure (ν t))
    (hmap : ∀ᵐ t : ℝ, t ∈ Icc a b → νs t = (ν t).map (fun u ↦ (u, w)))
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (L : (ℝ × E) → U → ℝ) (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (hF : Continuous (Function.uncurry F)) (hL : Continuous (Function.uncurry L))
    (DG : Endpoint →L[ℝ] M) (dg : Endpoint →L[ℝ] ℝ) (DB : Endpoint →L[ℝ] Slack)
    (c : ℝ) (Q : ℝ → SlackDual)
    (hc : 0 ≤ c) (hAC : AbsolutelyContinuousOnInterval Q a b)
    (hq : ∀ t ∈ Icc a b, slackCovector (Q t) = slackCovector (Q a))
    (hpder : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt (fun s ↦ spatialCovector (Q s))
      (∫ u, controlHamiltonianStateDerivative c DL DF (t, X t) (spatialCovector (Q t)) u ∂ν t) t)
    (hmin : ∀ᵐ t : ℝ, t ∈ Icc a b → ∀ u,
      (∫ v, controlHamiltonian c (endpointSlackRunningCost L) (endpointSlackDynamics k F)
        ((t, X t, r t), Q t) v ∂νs t) ≤
          controlHamiltonian c (endpointSlackRunningCost L) (endpointSlackDynamics k F)
            ((t, X t, r t), Q t) u)
    (htan :
      let m := fun t ↦ sInf (range (controlHamiltonian c (endpointSlackRunningCost L)
        (endpointSlackDynamics k F) ((t, X t, r t), Q t)))
      ∀ η ∈ (slackChartDerivative DG DB).ker, m a * η.1.1 + Q a η.1.2 - m b * η.2.1 -
        Q b η.2.2 - c * dg (dropEndpointSlack η) = 0)
    (hnt : ¬ (c = 0 ∧ ∀ t ∈ Icc a b, Q t = 0)) :
    ∃ (β : Slack) (p : ℝ → Dual),
      IsEndpointInequalityPMP a b bounds X ν F DF L DL DG dg DB c β p := by
  classical
  let p (t : ℝ) := spatialCovector (Q t)
  let q (t : ℝ) := slackCovector (Q t)
  let H (t : ℝ) := controlHamiltonian c L F ((t, X t), p t)
  let Hs (t : ℝ) :=
    controlHamiltonian c (endpointSlackRunningCost L) (endpointSlackDynamics k F)
      ((t, X t, r t), Q t)
  have hH (t : ℝ) : Continuous (H t) :=
    ((hL.comp (continuous_const.prodMk continuous_id)).const_mul c).sub
      ((p t).continuous.comp (hF.comp (continuous_const.prodMk continuous_id)))
  change ∀ t ∈ Icc a b, q t = q a at hq
  have hHs_eq (t : ℝ) (v : SlackControl) :
      Hs t v = H t v.1 - q t (endpointSlackRate k v.2) :=
    slackHamiltonian_apply _ _ _ _ _ _ _ _ _
  have hHs (t : ℝ) : Continuous (Hs t) := by
    rw [show Hs t = (fun v ↦ H t v.1 - q t (endpointSlackRate k v.2)) from funext (hHs_eq t)]
    exact ((hH t).comp continuous_fst).sub
      ((q t).continuous.comp ((continuous_endpointSlackRate k).comp continuous_snd))
  have hHs_eq' (t : ℝ) (ht : t ∈ Icc a b) (u : SlackControl) :
      Hs t u = H t u.1 - q a (endpointSlackRate k u.2) := by
    rw [hHs_eq, hq t ht]
  have hcomparison := slackHamiltonian_compare hab w (q a) ν νs hν hmap H Hs hH
    (fun t ↦ (hHs t).stronglyMeasurable) hHs_eq' hmin
  have hminimum := hcomparison.1
  have hsigns := box_dual_signs k hk w hw (q a) hcomparison.2
  have hqn := hsigns.1
  have hqz := hsigns.2
  let β (i : I) := -q a (Pi.single i 1)
  have hpAC : AbsolutelyContinuousOnInterval p a b :=
    (spatialCovector (E := E) (I := I)).lipschitzWith.comp_absolutelyContinuousOnInterval hAC
  refine ⟨β, p, ?_⟩
  refine { cost_nonneg := hc
           inequality_nonneg := fun i ↦ neg_nonneg.mpr (hqn i)
           complementary_slackness := ?_
           adjoint_ac := hpAC
           adjoint_equation := hpder
           minimum := hminimum
           transversality := ?_
           nontrivial := ?_ }
  · intro i
    rcases eq_or_lt_of_le (w i).2.1 with h | h
    · have hsl := congrFun hslack i
      change (b - a) * (k * (w i : ℝ)) = -bounds i at hsl
      rw [← h, mul_zero, mul_zero] at hsl
      rw [neg_eq_zero.mp hsl.symm, mul_zero]
    · simp [β, hqz i h]
  · have hm (t : ℝ) (ht : t ∈ Icc a b) : sInf (range (Hs t)) = sInf (range (H t)) := by
      have he : Hs t = fun u ↦ H t u.1 - q a (endpointSlackRate k u.2) := by
        funext u
        rw [hHs_eq, hq t ht]
      rw [he]
      exact sInf_slack_eq _ (hH t) _ _ hk.le hqn
    exact slackEndpoint_project (fun t ↦ sInf (range (H t))) (fun t ↦ sInf (range (Hs t)))
      (hm a (left_mem_Icc.mpr hab.le)) (hm b (right_mem_Icc.mpr hab.le)) DG dg DB c Q
      (hq b (right_mem_Icc.mpr hab.le)) htan
  · exact slackCovector_nontrivial c Q hq hnt

set_option maxHeartbeats 1100000 in
-- Lift the actual comparison problem and then return its physical-time multipliers.
set_option maxSynthPendingDepth 20 in
/-- A finite family of endpoint inequalities at a compact-control variable-time optimum
has joint Pontryagin multipliers with componentwise complementarity. The slack controls
vary independently and retain the original rate law and physical objective under projection. -/
theorem exists_variableTimeRelaxedPMP_with_endpointInequalities
    (a d : ℝ) (hd : 0 < d) (x : ControlTime d →ᵇ E)
    (ρ : RelaxedControl (ControlTime d) U (horizonProbability d hd))
    {F : (ℝ × E) → U → E} {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E}
    {L : (ℝ × E) → U → ℝ} {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hL : Continuous (Function.uncurry L)) (hDL : Continuous (Function.uncurry DL))
    (hF' : ∀ z u, HasFDerivAt (F · u) (DF z u) z)
    (hL' : ∀ z u, HasFDerivAt (L · u) (DL z u) z)
    (g : Endpoint → ℝ) (G : Endpoint → M) (level : M) (B : Endpoint → Slack)
    (dg : Endpoint →L[ℝ] ℝ) (DG : Endpoint →L[ℝ] M) (DB : Endpoint →L[ℝ] Slack)
    (hg : ContDiffAt ℝ 1 g ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hG : ContDiffAt ℝ 1 G ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hB : ContDiffAt ℝ 1 B ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hg' : HasFDerivAt g dg ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hG' : HasFDerivAt G DG ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hB' : HasFDerivAt B DB ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hregular : Function.Surjective DG)
    (hx : IsVariableTimeRelaxedAdmissible (fun t y ↦ F (t, y))
      {z | G z = level ∧ ∀ i, B z i ≤ 0} a d hd x ρ)
    (W : Set (ℝ × ℝ)) (hW : IsOpen W) (hwindow : (a, a + d) ∈ W)
    (hopt : ∀ a' d' (hd' : 0 < d') (y : ControlTime d' →ᵇ E)
      (σ : RelaxedControl (ControlTime d') U (horizonProbability d' hd')),
      (a', a' + d') ∈ W →
      IsVariableTimeRelaxedAdmissible (fun t y ↦ F (t, y))
        {z | G z = level ∧ ∀ i, B z i ≤ 0} a' d' hd' y σ →
        variableTimeCost (fun t y ↦ L (t, y)) (fun v w ↦ g (v, w)) a d hd x ρ ≤
          variableTimeCost (fun t y ↦ L (t, y)) (fun v w ↦ g (v, w)) a' d' hd' y σ) :
    ∃ (c : ℝ) (β : Slack) (p : ℝ → Dual),
      IsEndpointInequalityPMP a (a + d)
        (B ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
        (fun t ↦ x (projIcc 0 d hd.le (t - a)))
        (fun t ↦ ρ.kernel (projIcc 0 d hd.le (t - a))) F DF L DL DG dg DB c β p := by
  let e : Endpoint := ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le)))
  have href : G e = level ∧ ∀ i, B e i ≤ 0 := hx.2
  let r (i : I) := -(B e i) / d
  let k := (∑ i, r i) + 1
  have hr (i : I) : 0 ≤ r i := div_nonneg (neg_nonneg.mpr (href.2 i)) hd.le
  have hk : 0 < k := by
    dsimp [k]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ hr i) zero_lt_one
  have hwlt (i : I) : r i / k < 1 := by
    refine (div_lt_one hk).mpr ?_
    have hi := Finset.single_le_sum (f := r) (fun j _ ↦ hr j) (Finset.mem_univ i)
    dsimp [k]
    linarith
  let w : SlackBox := fun i ↦ ⟨r i / k, div_nonneg (hr i) hk.le, (hwlt i).le⟩
  have hk_rate : d • endpointSlackRate k w = -B e := by
    ext i
    change d * (k * (r i / k)) = -B e i
    have hg₀ : k * (r i / k) = r i := by rw [mul_comm, div_mul_cancel₀ _ hk.ne']
    rw [hg₀, mul_comm d]
    exact div_mul_cancel₀ _ hd.ne'
  let y := endpointSlackPath x k w
  let σ := ρ.endpointSlackLift w
  let σ₀ := (scaleRelaxedControl d hd).symm σ
  have hσ : scaleRelaxedControl d hd σ₀ = σ := Equiv.apply_symm_apply _ _
  let Γ := slackChart G B
  let G₀ : Chart := chartCoordinates (level, 0, 0)
  let γ := g ∘ dropEndpointSlack (I := I)
  let e' : SlackEndpoint := ((a, y (timeZero d hd.le)), (a + d, y (timeEnd d hd.le)))
  have he : dropEndpointSlack e' = e := rfl
  have hΓ (z : SlackEndpoint) : Γ z = G₀ ↔
      G (dropEndpointSlack z) = level ∧ slackStart z = 0 ∧
        B (dropEndpointSlack z) + slackEnd z = 0 := by
    change chartCoordinates _ = chartCoordinates _ ↔ _
    rw [(chartCoordinates (M := M) (I := I)).injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq]
  have hΓc : ContDiffAt ℝ 1 Γ e' := by
    have hG₁ : ContDiffAt ℝ 1 G (dropEndpointSlack e') := by rw [he]; exact hG
    have hB₁ : ContDiffAt ℝ 1 B (dropEndpointSlack e') := by rw [he]; exact hB
    have hGc := hG₁.comp e' (dropEndpointSlack (E := E) (I := I)).contDiff.contDiffAt
    have hBc := (hB₁.comp e' (dropEndpointSlack (E := E) (I := I)).contDiff.contDiffAt).add
      (slackEnd (E := E) (I := I)).contDiff.contDiffAt
    exact chartCoordinates.toContinuousLinearMap.contDiff.contDiffAt.comp e'
      (hGc.prodMk ((slackStart (E := E) (I := I)).contDiff.contDiffAt.prodMk hBc))
  have hΓd : HasFDerivAt Γ (slackChartDerivative DG DB) e' := by
    have hG₁ : HasFDerivAt G DG (dropEndpointSlack e') := by rw [he]; exact hG'
    have hB₁ : HasFDerivAt B DB (dropEndpointSlack e') := by rw [he]; exact hB'
    have hGd := hG₁.comp e' (dropEndpointSlack (E := E) (I := I)).hasFDerivAt
    have hBd := (hB₁.comp e' (dropEndpointSlack (E := E) (I := I)).hasFDerivAt).add
      (slackEnd (E := E) (I := I)).hasFDerivAt
    exact chartCoordinates.toContinuousLinearMap.hasFDerivAt.comp e'
      (hGd.prodMk ((slackStart (E := E) (I := I)).hasFDerivAt.prodMk hBd))
  have hγc : ContDiffAt ℝ 1 γ e' := by
    have hG₁ : ContDiffAt ℝ 1 g (dropEndpointSlack e') := by rw [he]; exact hg
    exact hG₁.comp e' (dropEndpointSlack (E := E) (I := I)).contDiff.contDiffAt
  have hγd : HasFDerivAt γ (dg.comp dropEndpointSlack) e' := by
    have hG₁ : HasFDerivAt g dg (dropEndpointSlack e') := by rw [he]; exact hg'
    exact hG₁.comp e' (dropEndpointSlack (E := E) (I := I)).hasFDerivAt
  have hπ : Continuous (fun z : (ℝ × (E × Slack)) × SlackControl ↦ (dropSlack z.1, z.2.1)) :=
    (dropSlack.continuous.comp continuous_fst).prodMk continuous_snd.fst
  have hFy : Continuous (Function.uncurry (endpointSlackDynamics k F)) :=
    (hF.comp hπ).prodMk ((continuous_endpointSlackRate k).comp continuous_snd.snd)
  have hLy : Continuous (Function.uncurry (endpointSlackRunningCost L)) := hL.comp hπ
  have hDFy : Continuous (Function.uncurry (slackDynamicsDerivative (I := I) DF)) := by
    change Continuous (fun z : (ℝ × (E × Slack)) × SlackControl ↦
      (inl ℝ E Slack).comp ((DF (dropSlack z.1) z.2.1).comp dropSlack))
    have hh := hDF.comp hπ
    exact (hh.clm_comp_const _).const_clm_comp _
  have hDLy : Continuous (Function.uncurry (slackCostDerivative (I := I) DL)) :=
    (hDL.comp hπ).clm_comp_const _
  have hFy' (z : ℝ × (E × Slack)) (u : SlackControl) :
      HasFDerivAt (endpointSlackDynamics k F · u) (slackDynamicsDerivative DF z u) z := by
    have hf := (hF' (dropSlack z) u.1).comp z (dropSlack (E := E) (I := I)).hasFDerivAt
    have hy : HasFDerivAt (fun _ : ℝ × (E × Slack) ↦ endpointSlackRate k u.2)
        (0 : (ℝ × (E × Slack)) →L[ℝ] Slack) z :=
      hasFDerivAt_const _ _
    exact hf.prodMk hy
  have hLy' (z : ℝ × (E × Slack)) (u : SlackControl) :
      HasFDerivAt (endpointSlackRunningCost L · u) (slackCostDerivative DL z u) z :=
    (hL' (dropSlack z) u.1).comp z (dropSlack (E := E) (I := I)).hasFDerivAt
  have hy : IsVariableTimeRelaxedAdmissible (fun t z ↦ endpointSlackDynamics k F (t, z))
      {z | Γ z = G₀} a d hd y (scaleRelaxedControl d hd σ₀) := by
    rw [hσ]
    refine ⟨endpointSlackTrajectory_lift a hd x ρ k w hF hx.1, ?_⟩
    apply (hΓ e').mpr
    refine ⟨he.symm ▸ href.1, ?_, ?_⟩
    · change (0 : ℝ) • endpointSlackRate k w = 0
      exact zero_smul _ _
    · change B (dropEndpointSlack e') + d • endpointSlackRate k w = 0
      rw [he, hk_rate, add_neg_cancel]
  have hopt' (a' d' : ℝ) (hd' : 0 < d') (z : ControlTime d' →ᵇ (E × Slack))
      (τ : RelaxedControl (ControlTime d') SlackControl (horizonProbability d' hd'))
      (hw' : (a', a' + d') ∈ W)
      (hz : IsVariableTimeRelaxedAdmissible (fun t z ↦ endpointSlackDynamics k F (t, z))
        {e' | Γ e' = G₀} a' d' hd' z τ) :
      variableTimeCost (fun t z ↦ endpointSlackRunningCost L (t, z)) (fun v w' ↦ γ (v, w'))
          a d hd y (scaleRelaxedControl d hd σ₀) ≤
        variableTimeCost (fun t z ↦ endpointSlackRunningCost L (t, z)) (fun v w' ↦ γ (v, w'))
          a' d' hd' z τ := by
    obtain ⟨htraj, hmono⟩ := endpointSlackTrajectory_project a' hd' z τ k hk.le hF hz.1
    obtain ⟨heq, hstart, hend⟩ := (hΓ _).mp hz.2
    have hi : (z (timeZero d' hd'.le)).2 = 0 := hstart
    have hh := hmono (timeEnd d' hd'.le)
    rw [hi] at hh
    let e₀ : Endpoint := ((a', (z (timeZero d' hd'.le)).1),
      (a' + d', (z (timeEnd d' hd'.le)).1))
    have hend' : B e₀ + (z (timeEnd d' hd'.le)).2 = 0 := hend
    have hle (i : I) : B e₀ i ≤ 0 := by
      have hh₁ := hh i
      have hh₂ := congrFun hend' i
      change 0 ≤ (z (timeEnd d' hd'.le)).2 i at hh₁
      change B e₀ i + (z (timeEnd d' hd'.le)).2 i = 0 at hh₂
      linarith only [hh₁, hh₂]
    have hz' : IsVariableTimeRelaxedAdmissible (fun t y ↦ F (t, y))
        {e' | G e' = level ∧ ∀ i, B e' i ≤ 0} a' d' hd' (endpointSlackProjectPath z)
        τ.endpointSlackProject :=
      ⟨htraj, heq, hle⟩
    rw [hσ]
    have h₁ := endpointSlackCost_project a hd y σ hL (fun v w' ↦ g (v, w'))
    have h₂ := endpointSlackCost_project a' hd' z τ hL (fun v w' ↦ g (v, w'))
    change variableTimeCost (fun t z ↦ endpointSlackRunningCost L (t, z)) (fun v w' ↦ γ (v, w'))
      a d hd y σ = _ at h₁
    change variableTimeCost (fun t z ↦ endpointSlackRunningCost L (t, z)) (fun v w' ↦ γ (v, w'))
      a' d' hd' z τ = _ at h₂
    rw [h₁, h₂]
    simpa [y, σ] using hopt a' d' hd' _ _ hw' hz'
  obtain ⟨c, P, hc, hp, hpd, hpm, hpt, hpn⟩ :=
    exists_variableTimeRelaxedPMP_on a d hd y σ₀ hFy hDFy hLy hDLy hFy' hLy'
      γ Γ G₀ (dg.comp dropEndpointSlack) (slackChartDerivative DG DB) hγc hΓc hγd hΓd
      (slackChartDerivative_surjective DG DB hregular) hy W hW hwindow hopt'
  obtain ⟨hAC, hder, hmin, htan, hnt⟩ :=
    variableTimeRelaxedPMP_reindex a d hd y σ₀ (endpointSlackDynamics k F)
      (slackDynamicsDerivative DF) (endpointSlackRunningCost L) (slackCostDerivative DL)
      (slackChartDerivative DG DB)
      (dg.comp dropEndpointSlack) c P hp hpd hpm hpt hpn
  let X (t : ℝ) := x (projIcc 0 d hd.le (t - a))
  let R (t : ℝ) := (y (projIcc 0 d hd.le (t - a))).2
  let ν (t : ℝ) := ρ.kernel (projIcc 0 d hd.le (t - a))
  let νs (t : ℝ) := σ.kernel (projIcc 0 d hd.le (t - a))
  let Q (t : ℝ) := P ((t - a) / d)
  have hker := ae_horizonProbability_clamp hd (ρ.kernel_endpointSlackLift_ae w)
  have hker₀ : ∀ᵐ τ : ℝ, τ ∈ Icc 0 d → σ.kernel (projIcc 0 d hd.le τ) =
      (ρ.kernel (projIcc 0 d hd.le τ)).map (fun u ↦ (u, w)) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hker,
      (Ioc_ae_eq_Icc : Ioc (0 : ℝ) d =ᵐ[volume] Icc 0 d)] with t h he ht
    exact h (he.mpr ht)
  have hmap : ∀ᵐ t : ℝ, t ∈ Icc a (a + d) → νs t = (ν t).map (fun u ↦ (u, w)) := by
    filter_upwards [(measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hker₀]
      with t h ht
    exact h ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  have heqQ (t : ℝ) : y (projIcc 0 d hd.le (t - a)) = (X t, R t) := rfl
  obtain ⟨hq, hpder⟩ := slackAdjoint_project (le_add_of_nonneg_right hd.le) w X R ν νs
    (fun _ ↦ inferInstance) hmap DF DL hDF hDL c Q hAC
    (by simpa only [heqQ, hσ] using hder)
  obtain ⟨β, p, hproj⟩ := endpointInequality_project (lt_add_of_pos_right _ hd) hk w hwlt (B e)
    (by simpa only [add_sub_cancel_left] using hk_rate) X R ν νs
      (fun _ ↦ inferInstance) hmap F DF L DL hF hL DG dg DB c Q hc hAC hq hpder
      (by simpa only [heqQ, hσ] using hmin)
      (by simpa only [heqQ, comp_apply] using htan) hnt
  exact ⟨c, β, p, hproj⟩

end OptimalControl

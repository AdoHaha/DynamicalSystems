/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.TerminalTimeSlack
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimeRelaxedPMP
import DynamicalSystems.OptimalControl.ContinuousTime.VariableTimePMPReindex
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! A bounded terminal time represented by a nonnegative accumulated slack. -/

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff Interval Topology

namespace OptimalControl

variable {E M U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

local notation "Endpoint" => (ℝ × E) × (ℝ × E)
local notation "SlackEndpoint" => (ℝ × (E × ℝ)) × (ℝ × (E × ℝ))
local notation "Dual" => E →L[ℝ] ℝ
local notation "SlackDual" => (E × ℝ) →L[ℝ] ℝ

/-- The physical Pontryagin conditions with one upper terminal-time bound.
The multiplier sign uses the Hamiltonian minimization convention. -/
structure IsTerminalTimeBoundPMP
    (a b bound : ℝ) (X : ℝ → E) (ν : ℝ → Measure U)
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (L : (ℝ × E) → U → ℝ) (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (DG : Endpoint →L[ℝ] M) (dg : Endpoint →L[ℝ] ℝ) (c β : ℝ) (p : ℝ → Dual) :
    Prop where
  cost_nonneg : 0 ≤ c
  time_nonneg : 0 ≤ β
  complementary_slackness : β * (bound - b) = 0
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
      β * η.2.1
  nontrivial : ¬ (c = 0 ∧ β = 0 ∧ ∀ t ∈ Icc a b, p t = 0)

private def dropSlack : (ℝ × (E × ℝ)) →L[ℝ] ℝ × E :=
  (fst ℝ ℝ (E × ℝ)).prod ((fst ℝ E ℝ).comp (snd ℝ ℝ (E × ℝ)))

private def dropEndpointSlack : SlackEndpoint →L[ℝ] Endpoint :=
  (dropSlack (E := E)).prodMap dropSlack

private def slackStart : SlackEndpoint →L[ℝ] ℝ :=
  (snd ℝ E ℝ).comp ((snd ℝ ℝ (E × ℝ)).comp (fst ℝ _ _))

private def slackEnd : SlackEndpoint →L[ℝ] ℝ :=
  ((fst ℝ ℝ (E × ℝ)) + (snd ℝ E ℝ).comp (snd ℝ ℝ (E × ℝ))).comp (snd ℝ _ _)

local notation "Chart" => WithLp 2 (M × WithLp 2 (ℝ × ℝ))

private noncomputable def chartCoordinates : (M × (ℝ × ℝ)) ≃L[ℝ] Chart :=
  ((ContinuousLinearEquiv.refl ℝ M).prodCongr
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ M (WithLp 2 (ℝ × ℝ))).symm

private noncomputable def slackChart (G : Endpoint → M) (z : SlackEndpoint) : Chart :=
  chartCoordinates (G (dropEndpointSlack z), slackStart z, slackEnd z)

private noncomputable def slackChartDerivative (DG : Endpoint →L[ℝ] M) :
    SlackEndpoint →L[ℝ] Chart :=
  chartCoordinates.toContinuousLinearMap.comp
    ((DG.comp dropEndpointSlack).prod (slackStart.prod slackEnd))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [FiniteDimensional ℝ M] in
private theorem slackChartDerivative_surjective (DG : Endpoint →L[ℝ] M)
    (hDG : Function.Surjective DG) : Function.Surjective (slackChartDerivative DG) := by
  intro z
  let y := (chartCoordinates (M := M)).symm z
  obtain ⟨⟨⟨a, x⟩, ⟨b, q⟩⟩, h⟩ := hDG y.1
  refine ⟨((a, x, y.2.1), (b, q, y.2.2 - b)), ?_⟩
  trans chartCoordinates y
  · apply congrArg (chartCoordinates (M := M))
    exact Prod.ext h (Prod.ext rfl (by change b + (y.2.2 - b) = y.2.2; ring))
  · exact (chartCoordinates (M := M)).apply_symm_apply z

private noncomputable def spatialCovector : SlackDual →L[ℝ] Dual :=
  (compL ℝ E (E × ℝ) ℝ).flip (inl ℝ E ℝ)

private noncomputable def slackCovector : SlackDual →L[ℝ] ℝ := apply ℝ ℝ (0, 1)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem slackCovector_split (p : SlackDual) (x : E) (s : ℝ) :
    p (x, s) = spatialCovector p x + slackCovector p * s := by
  have he : (x, s) = (x, 0) + s • ((0, 1) : E × ℝ) := by simp
  rw [he, map_add, map_smul]
  change p (x, 0) + s * p (0, 1) = p (x, 0) + p (0, 1) * s
  ring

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
local notation "SlackValue" => Icc (0 : ℝ) 1
local notation "SlackControl" => U × SlackValue

local notation "slackDynamics" => terminalTimeSlackDynamics
local notation "slackRunningCost" => terminalTimeSlackRunningCost

private def slackDynamicsDerivative (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (z : ℝ × (E × ℝ)) (u : SlackControl) : (ℝ × (E × ℝ)) →L[ℝ] E × ℝ :=
  ((DF (dropSlack z) u.1).comp dropSlack).prod 0

private def slackCostDerivative (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (z : ℝ × (E × ℝ)) (u : SlackControl) : (ℝ × (E × ℝ)) →L[ℝ] ℝ :=
  (DL (dropSlack z) u.1).comp dropSlack

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MetricSpace U] [MeasurableSpace U]
  [BorelSpace U] [CompactSpace U] [Nonempty U] in
private theorem slackHamiltonian_apply (c k t : ℝ) (x : E) (r : ℝ) (Q : SlackDual)
    (F : (ℝ × E) → U → E) (L : (ℝ × E) → U → ℝ) (u : SlackControl) :
    controlHamiltonian c (slackRunningCost L) (slackDynamics k F) ((t, x, r), Q) u =
      controlHamiltonian c L F ((t, x), spatialCovector Q) u.1 -
        slackCovector Q * (k * u.2) := by
  change c * L (t, x) u.1 - Q (F (t, x) u.1, k * u.2) = _
  rw [slackCovector_split Q]
  unfold controlHamiltonian
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MetricSpace U] [MeasurableSpace U]
  [BorelSpace U] [CompactSpace U] [Nonempty U] in
private theorem slackHamiltonianDerivative_apply (c t : ℝ) (x : E) (r : ℝ) (Q : SlackDual)
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ) (u : SlackControl) (v : E × ℝ) :
    controlHamiltonianStateDerivative c (slackCostDerivative DL) (slackDynamicsDerivative DF)
        (t, x, r) Q u v =
      controlHamiltonianStateDerivative c DL DF (t, x) (spatialCovector Q) u.1 v.1 := by
  rfl

omit [Nonempty U] in
private theorem integral_slack_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : SlackValue) (ν : Measure U) (g : SlackControl → Y) (hg : Continuous g) :
    ∫ u, g u ∂(ν.map (fun v ↦ (v, w))) = ∫ u, g (u, w) ∂ν :=
  integral_map_of_stronglyMeasurable (measurable_id.prodMk measurable_const) hg.stronglyMeasurable

omit [MeasurableSpace U] [BorelSpace U] in
private theorem sInf_slack_eq (H : U → ℝ) (hH : Continuous H) (k q : ℝ)
    (hk : 0 ≤ k) (hq : q ≤ 0) :
    sInf (range (fun v : SlackControl ↦ H v.1 - q * (k * v.2))) = sInf (range H) := by
  let R := range (fun v : SlackControl ↦ H v.1 - q * (k * v.2))
  have hB : BddBelow (range H) := (isCompact_range hH).bddBelow
  have hlower : ∀ z ∈ R, sInf (range H) ≤ z := by
    rintro z ⟨v, rfl⟩
    apply (csInf_le hB (mem_range_self v.1)).trans
    have hm := mul_nonpos_of_nonpos_of_nonneg hq (mul_nonneg hk v.2.2.1)
    linarith
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨(Classical.choice ‹Nonempty U›, ⟨0, by simp⟩), rfl⟩⟩ hlower)
  apply le_csInf (range_nonempty H)
  rintro z ⟨u, rfl⟩
  apply csInf_le ⟨_, hlower⟩
  exact ⟨(u, ⟨0, by simp⟩), by simp⟩

set_option maxHeartbeats 1000000 in
-- Project the integral conditions and endpoint relation through the slack coordinates.
omit [FiniteDimensional ℝ E] [CompleteSpace E] [FiniteDimensional ℝ M] in
private theorem terminalTimeBound_project
    {a b bound k : ℝ} (hab : a < b) (hk : 0 < k) (w : SlackValue)
    (hw : (w : ℝ) < 1) (hslack : k * w * (b - a) = bound - b)
    (X : ℝ → E) (r : ℝ → ℝ) (ν : ℝ → Measure U) (νs : ℝ → Measure SlackControl)
    (hν : ∀ t, IsProbabilityMeasure (ν t)) (hνs : ∀ t, IsProbabilityMeasure (νs t))
    (hmap : ∀ᵐ t : ℝ, t ∈ Icc a b → νs t = (ν t).map (fun u ↦ (u, w)))
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (L : (ℝ × E) → U → ℝ) (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hL : Continuous (Function.uncurry L)) (hDL : Continuous (Function.uncurry DL))
    (DG : Endpoint →L[ℝ] M) (dg : Endpoint →L[ℝ] ℝ) (c : ℝ) (Q : ℝ → SlackDual)
    (hc : 0 ≤ c) (hAC : AbsolutelyContinuousOnInterval Q a b)
    (hder : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt Q
      (∫ u, controlHamiltonianStateDerivative c (slackCostDerivative DL)
        (slackDynamicsDerivative DF) (t, X t, r t) (Q t) u ∂νs t) t)
    (hmin : ∀ᵐ t : ℝ, t ∈ Icc a b → ∀ u,
      (∫ v, controlHamiltonian c (slackRunningCost L) (slackDynamics k F)
        ((t, X t, r t), Q t) v ∂νs t) ≤
          controlHamiltonian c (slackRunningCost L) (slackDynamics k F) ((t, X t, r t), Q t) u)
    (htan :
      let m := fun t ↦ sInf (range (controlHamiltonian c (slackRunningCost L) (slackDynamics k F)
        ((t, X t, r t), Q t)))
      ∀ η ∈ (slackChartDerivative DG).ker, m a * η.1.1 + Q a η.1.2 - m b * η.2.1 -
        Q b η.2.2 - c * dg (dropEndpointSlack η) = 0)
    (hnt : ¬ (c = 0 ∧ ∀ t ∈ Icc a b, Q t = 0)) :
    ∃ (β : ℝ) (p : ℝ → Dual), IsTerminalTimeBoundPMP a b bound X ν F DF L DL DG dg c β p := by
  let p (t : ℝ) := spatialCovector (Q t)
  let q (t : ℝ) := slackCovector (Q t)
  let H (t : ℝ) := controlHamiltonian c L F ((t, X t), p t)
  let Hs (t : ℝ) :=
    controlHamiltonian c (slackRunningCost L) (slackDynamics k F) ((t, X t, r t), Q t)
  let D (t : ℝ) := controlHamiltonianStateDerivative c DL DF (t, X t) (p t)
  let Ds (t : ℝ) := controlHamiltonianStateDerivative c (slackCostDerivative DL)
    (slackDynamicsDerivative DF) (t, X t, r t) (Q t)
  have hH (t : ℝ) : Continuous (H t) :=
    ((hL.comp (continuous_const.prodMk continuous_id)).const_mul c).sub
      ((p t).continuous.comp (hF.comp (continuous_const.prodMk continuous_id)))
  have hD (t : ℝ) : Continuous (D t) := by
    exact (((hDL.comp (continuous_const.prodMk continuous_id)).const_smul c).sub
      ((hDF.comp (continuous_const.prodMk continuous_id)).const_clm_comp (p t))).clm_comp_const _
  have hDs_eq (t : ℝ) (v : SlackControl) :
      Ds t v = (D t v.1).comp (fst ℝ E ℝ) :=
    ContinuousLinearMap.ext fun z ↦ slackHamiltonianDerivative_apply _ _ _ _ _ _ _ _ z
  have hDs (t : ℝ) : Continuous (Ds t) := by
    rw [show Ds t = (fun v ↦ (D t v.1).comp (fst ℝ E ℝ)) from funext (hDs_eq t)]
    exact ((hD t).comp continuous_fst).clm_comp_const _
  have hQint (t : ℝ) : Integrable (Ds t) (νs t) := by
    let : IsProbabilityMeasure (νs t) := hνs t
    exact (hDs t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hqder : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt q 0 t := by
    filter_upwards [hder] with t ht htI
    have hh := slackCovector.hasFDerivAt.comp_hasDerivAt t (ht htI)
    refine hh.congr_deriv ?_
    change slackCovector (∫ u, Ds t u ∂νs t) = 0
    rw [← slackCovector.integral_comp_comm (hQint t)]
    have he (u : SlackControl) : slackCovector (Ds t u) = 0 := by
      rw [hDs_eq]
      change D t u.1 0 = 0
      exact map_zero _
    simp [he]
  have hq (t : ℝ) (ht : t ∈ Icc a b) : q t = q a :=
    eq_left_of_ae_deriv_zero hab.le
      ((slackCovector (E := E)).lipschitzWith.comp_absolutelyContinuousOnInterval hAC) hqder t ht
  have hpder : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt p (∫ u, D t u ∂ν t) t := by
    filter_upwards [hder, hmap] with t ht hm htI
    have hh := spatialCovector.hasFDerivAt.comp_hasDerivAt t (ht htI)
    refine hh.congr_deriv ?_
    change spatialCovector (∫ u, Ds t u ∂νs t) = ∫ u, D t u ∂ν t
    rw [← spatialCovector.integral_comp_comm (hQint t), hm htI]
    rw [integral_slack_map w _ (fun u ↦ spatialCovector (Ds t u))
      (spatialCovector.continuous.comp (hDs t))]
    rfl
  have hHs_eq (t : ℝ) (v : SlackControl) :
      Hs t v = H t v.1 - q t * (k * v.2) :=
    slackHamiltonian_apply _ _ _ _ _ _ _ _ _
  have hHs (t : ℝ) : Continuous (Hs t) := by
    rw [show Hs t = (fun v ↦ H t v.1 - q t * (k * v.2)) from funext (hHs_eq t)]
    exact ((hH t).comp continuous_fst).sub
      ((continuous_subtype_val.comp continuous_snd).const_mul k |>.const_mul (q t))
  have hcompare : ∀ᵐ t : ℝ, t ∈ Icc a b → ∀ u (v : SlackValue),
      (∫ u', H t u' ∂ν t) - q a * (k * w) ≤ H t u - q a * (k * v) := by
    filter_upwards [hmin, hmap] with t ht hm htI u v
    let : IsProbabilityMeasure (ν t) := hν t
    have hi : Integrable (H t) (ν t) :=
      (hH t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hh := ht htI (u, v)
    change (∫ v', Hs t v' ∂νs t) ≤ Hs t (u, v) at hh
    rw [hm htI, integral_slack_map w _ _ (hHs t)] at hh
    simpa only [hHs_eq, integral_sub hi (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, hq t htI] using hh
  have hcompareSlack (v : SlackValue) : q a * (k * v) ≤ q a * (k * w) := by
    have hcomp := (ae_restrict_iff' measurableSet_Icc).mpr hcompare
    have hpos : volume (Icc a b) ≠ 0 := by
      rw [Real.volume_Icc]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    obtain ⟨t, htI, ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos hcomp
    let : IsProbabilityMeasure (ν t) := hν t
    have hi : Integrable (H t) (ν t) :=
      (hH t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := integral_mono (integrable_const (μ := ν t) ((∫ u', H t u' ∂ν t) - q a * (k * w)))
      (hi.sub (integrable_const (q a * (k * v)))) (fun u ↦ ht u v)
    change (∫ _ : U, (∫ u', H t u' ∂ν t) - q a * (k * w) ∂ν t) ≤
      (∫ u, H t u - q a * (k * v) ∂ν t) at h
    rw [integral_const, integral_sub hi (integrable_const _), integral_const] at h
    simp only [probReal_univ, smul_eq_mul, one_mul] at h
    linarith
  have hqn : q a ≤ 0 := by
    have h := hcompareSlack ⟨1, by simp⟩
    change q a * (k * 1) ≤ q a * (k * (w : ℝ)) at h
    by_contra! hpos
    exact (not_le_of_gt (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hw hk) hpos)) h
  have hqz (hw0 : 0 < (w : ℝ)) : q a = 0 := by
    have h := hcompareSlack ⟨0, by simp⟩
    change q a * (k * 0) ≤ q a * (k * (w : ℝ)) at h
    apply le_antisymm hqn
    by_contra! hneg
    have hn := mul_neg_of_neg_of_pos hneg (mul_pos hk hw0)
    linarith
  have hpAC : AbsolutelyContinuousOnInterval p a b :=
    (spatialCovector (E := E)).lipschitzWith.comp_absolutelyContinuousOnInterval hAC
  refine ⟨-q a, p, ?_⟩
  refine { cost_nonneg := hc
           time_nonneg := neg_nonneg.mpr hqn
           complementary_slackness := ?_
           adjoint_ac := hpAC
           adjoint_equation := hpder
           minimum := ?_
           transversality := ?_
           nontrivial := ?_ }
  · rcases eq_or_lt_of_le w.2.1 with h | h
    · rw [← hslack, ← h]
      ring
    · rw [hqz h]
      simp
  · filter_upwards [hcompare] with t ht htI u
    exact (sub_le_sub_iff_right _).mp (ht htI u w)
  · have hm (t : ℝ) (ht : t ∈ Icc a b) : sInf (range (Hs t)) = sInf (range (H t)) := by
      have he : Hs t = fun u ↦ H t u.1 - q a * (k * u.2) := by
        funext u
        rw [hHs_eq, hq t ht]
      rw [he]
      exact sInf_slack_eq _ (hH t) _ _ hk.le hqn
    dsimp only
    intro η hη
    let ξ : SlackEndpoint := ((η.1.1, η.1.2, 0), (η.2.1, η.2.2, -η.2.1))
    have hξ : ξ ∈ (slackChartDerivative DG).ker := by
      have hh : DG η = 0 := hη
      change chartCoordinates ((DG η), 0, η.2.1 + -η.2.1) = 0
      rw [hh, add_neg_cancel]
      exact map_zero (chartCoordinates (M := M)).toContinuousLinearMap
    have h := htan ξ hξ
    change sInf (range (Hs a)) * η.1.1 + Q a (η.1.2, 0) -
      sInf (range (Hs b)) * η.2.1 - Q b (η.2.2, -η.2.1) - c * dg η = 0 at h
    rw [hm a (left_mem_Icc.mpr hab.le), hm b (right_mem_Icc.mpr hab.le),
      slackCovector_split, slackCovector_split] at h
    change sInf (range (H a)) * η.1.1 + (p a η.1.2 + q a * 0) -
      sInf (range (H b)) * η.2.1 - (p b η.2.2 + q b * -η.2.1) - c * dg η = 0 at h
    rw [hq b (right_mem_Icc.mpr hab.le)] at h
    exact (show sInf (range (H a)) * η.1.1 + p a η.1.2 - sInf (range (H b)) * η.2.1 -
        p b η.2.2 - c * dg η = -q a * η.2.1 by linarith)
  · rintro ⟨hc₀, hq₀, hp₀⟩
    apply hnt
    refine ⟨hc₀, fun t ht ↦ ?_⟩
    apply ContinuousLinearMap.ext
    rintro ⟨z, s⟩
    rw [slackCovector_split]
    change p t z + q t * s = 0
    rw [hq t ht, hp₀ t ht, neg_eq_zero.mp hq₀]
    simp

set_option maxHeartbeats 700000 in
-- Lift the actual comparison problem and then return its physical-time multipliers.
set_option maxSynthPendingDepth 20 in
/-- Pontryagin necessity at a compact-control variable-time optimum with one
upper bound on the final time. Nonnegative slack control gives the bound
multiplier and its complementary slackness. -/
theorem exists_variableTimeRelaxedPMP_with_terminalTimeBound
    (a d : ℝ) (hd : 0 < d) (x : ControlTime d →ᵇ E)
    (ρ : RelaxedControl (ControlTime d) U (horizonProbability d hd))
    {F : (ℝ × E) → U → E} {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E}
    {L : (ℝ × E) → U → ℝ} {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hL : Continuous (Function.uncurry L)) (hDL : Continuous (Function.uncurry DL))
    (hF' : ∀ z u, HasFDerivAt (F · u) (DF z u) z)
    (hL' : ∀ z u, HasFDerivAt (L · u) (DL z u) z)
    (g : Endpoint → ℝ) (G : Endpoint → M) (level : M)
    (dg : Endpoint →L[ℝ] ℝ) (DG : Endpoint →L[ℝ] M)
    (hg : ContDiffAt ℝ 1 g ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hG : ContDiffAt ℝ 1 G ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hg' : HasFDerivAt g dg ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hG' : HasFDerivAt G DG ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le))))
    (hregular : Function.Surjective DG)
    (hx : IsVariableTimeRelaxedAdmissible (fun t y ↦ F (t, y)) {z | G z = level} a d hd x ρ)
    (W : Set (ℝ × ℝ)) (hW : IsOpen W) (hwindow : (a, a + d) ∈ W)
    (bound : ℝ) (hbound : a + d ≤ bound)
    (hopt : ∀ a' d' (hd' : 0 < d') (y : ControlTime d' →ᵇ E)
      (σ : RelaxedControl (ControlTime d') U (horizonProbability d' hd')),
      (a', a' + d') ∈ W → a' + d' ≤ bound →
      IsVariableTimeRelaxedAdmissible (fun t y ↦ F (t, y)) {z | G z = level} a' d' hd' y σ →
        variableTimeCost (fun t y ↦ L (t, y)) (fun v w ↦ g (v, w)) a d hd x ρ ≤
          variableTimeCost (fun t y ↦ L (t, y)) (fun v w ↦ g (v, w)) a' d' hd' y σ) :
    ∃ (c β : ℝ) (p : ℝ → Dual),
      IsTerminalTimeBoundPMP a (a + d) bound
        (fun t ↦ x (projIcc 0 d hd.le (t - a)))
        (fun t ↦ ρ.kernel (projIcc 0 d hd.le (t - a))) F DF L DL DG dg c β p := by
  let r := (bound - (a + d)) / d
  let k := r + 1
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hbound) hd.le
  have hk : 0 < k := by dsimp [k]; linarith
  have hwlt : r / k < 1 := (div_lt_one hk).mpr (by dsimp [k]; linarith)
  let w : SlackValue := ⟨r / k, div_nonneg hr hk.le, hwlt.le⟩
  have hk_rate : k * (w : ℝ) * d = bound - (a + d) := by
    change k * (r / k) * d = _
    rw [mul_comm k, div_mul_cancel₀ _ hk.ne']
    exact div_mul_cancel₀ _ hd.ne'
  let y := terminalTimeSlackPath x k w
  let σ := ρ.terminalTimeSlackLift w
  let σ₀ := (scaleRelaxedControl d hd).symm σ
  have hσ : scaleRelaxedControl d hd σ₀ = σ := Equiv.apply_symm_apply _ _
  let Γ := slackChart G
  let G₀ : Chart := chartCoordinates (level, 0, bound)
  let γ := g ∘ dropEndpointSlack
  let e : Endpoint := ((a, x (timeZero d hd.le)), (a + d, x (timeEnd d hd.le)))
  let e' : SlackEndpoint := ((a, y (timeZero d hd.le)), (a + d, y (timeEnd d hd.le)))
  have he : dropEndpointSlack e' = e := rfl
  have hΓ (z : SlackEndpoint) : Γ z = G₀ ↔
      G (dropEndpointSlack z) = level ∧ slackStart z = 0 ∧ slackEnd z = bound := by
    change chartCoordinates _ = chartCoordinates _ ↔ _
    rw [(chartCoordinates (M := M)).injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq]
  have hΓc : ContDiffAt ℝ 1 Γ e' := by
    have hG₁ : ContDiffAt ℝ 1 G (dropEndpointSlack e') := by rw [he]; exact hG
    have hh := hG₁.comp e' (dropEndpointSlack (E := E)).contDiff.contDiffAt
    exact chartCoordinates.toContinuousLinearMap.contDiff.contDiffAt.comp e'
      (hh.prodMk ((slackStart (E := E)).prod slackEnd).contDiff.contDiffAt)
  have hΓd : HasFDerivAt Γ (slackChartDerivative DG) e' := by
    have hG₁ : HasFDerivAt G DG (dropEndpointSlack e') := by rw [he]; exact hG'
    have hh := hG₁.comp e' (dropEndpointSlack (E := E)).hasFDerivAt
    exact chartCoordinates.toContinuousLinearMap.hasFDerivAt.comp e'
      (hh.prodMk ((slackStart (E := E)).prod slackEnd).hasFDerivAt)
  have hγc : ContDiffAt ℝ 1 γ e' := by
    have hG₁ : ContDiffAt ℝ 1 g (dropEndpointSlack e') := by rw [he]; exact hg
    exact hG₁.comp e' (dropEndpointSlack (E := E)).contDiff.contDiffAt
  have hγd : HasFDerivAt γ (dg.comp dropEndpointSlack) e' := by
    have hG₁ : HasFDerivAt g dg (dropEndpointSlack e') := by rw [he]; exact hg'
    exact hG₁.comp e' (dropEndpointSlack (E := E)).hasFDerivAt
  have hπ : Continuous (fun z : (ℝ × (E × ℝ)) × SlackControl ↦ (dropSlack z.1, z.2.1)) :=
    (dropSlack.continuous.comp continuous_fst).prodMk continuous_snd.fst
  have hFy : Continuous (Function.uncurry (slackDynamics k F)) :=
    (hF.comp hπ).prodMk ((continuous_subtype_val.comp continuous_snd.snd).const_mul k)
  have hLy : Continuous (Function.uncurry (slackRunningCost L)) := hL.comp hπ
  have hDFy : Continuous (Function.uncurry (slackDynamicsDerivative DF)) := by
    change Continuous (fun z : (ℝ × (E × ℝ)) × SlackControl ↦
      (inl ℝ E ℝ).comp ((DF (dropSlack z.1) z.2.1).comp dropSlack))
    have hh := hDF.comp hπ
    exact (hh.clm_comp_const _).const_clm_comp _
  have hDLy : Continuous (Function.uncurry (slackCostDerivative DL)) :=
    (hDL.comp hπ).clm_comp_const _
  have hFy' (z : ℝ × (E × ℝ)) (u : SlackControl) :
      HasFDerivAt (slackDynamics k F · u) (slackDynamicsDerivative DF z u) z := by
    have hf := (hF' (dropSlack z) u.1).comp z (dropSlack (E := E)).hasFDerivAt
    have hy : HasFDerivAt (fun _ : ℝ × (E × ℝ) ↦ k * (u.2 : ℝ))
        (0 : (ℝ × (E × ℝ)) →L[ℝ] ℝ) z :=
      hasFDerivAt_const _ _
    exact hf.prodMk hy
  have hLy' (z : ℝ × (E × ℝ)) (u : SlackControl) :
      HasFDerivAt (slackRunningCost L · u) (slackCostDerivative DL z u) z :=
    (hL' (dropSlack z) u.1).comp z (dropSlack (E := E)).hasFDerivAt
  have hy : IsVariableTimeRelaxedAdmissible (fun t z ↦ slackDynamics k F (t, z))
      {z | Γ z = G₀} a d hd y (scaleRelaxedControl d hd σ₀) := by
    rw [hσ]
    refine ⟨terminalTimeSlackTrajectory_lift a hd x ρ k w hF hx.1, ?_⟩
    apply (hΓ e').mpr
    have hGe : G e = level := hx.2
    refine ⟨he.symm ▸ hGe, ?_, ?_⟩
    · change k * (w : ℝ) * 0 = 0
      ring
    · change a + d + k * (w : ℝ) * d = bound
      rw [hk_rate]
      ring
  have hopt' (a' d' : ℝ) (hd' : 0 < d') (z : ControlTime d' →ᵇ (E × ℝ))
      (τ : RelaxedControl (ControlTime d') SlackControl (horizonProbability d' hd'))
      (hw' : (a', a' + d') ∈ W)
      (hz : IsVariableTimeRelaxedAdmissible (fun t z ↦ slackDynamics k F (t, z))
        {e' | Γ e' = G₀} a' d' hd' z τ) :
      variableTimeCost (fun t z ↦ slackRunningCost L (t, z)) (fun v w' ↦ γ (v, w'))
          a d hd y (scaleRelaxedControl d hd σ₀) ≤
        variableTimeCost (fun t z ↦ slackRunningCost L (t, z)) (fun v w' ↦ γ (v, w'))
          a' d' hd' z τ := by
    obtain ⟨htraj, hmono⟩ := terminalTimeSlackTrajectory_project a' hd' z τ k hk.le hF hz.1
    obtain ⟨heq, hstart, hend⟩ := (hΓ _).mp hz.2
    have hi : (z (timeZero d' hd'.le)).2 = 0 := hstart
    have hf : a' + d' + (z (timeEnd d' hd'.le)).2 = bound := hend
    have hh := hmono (timeEnd d' hd'.le)
    rw [hi] at hh
    have hb' : a' + d' ≤ bound := by linarith
    have hz' : IsVariableTimeRelaxedAdmissible (fun t y ↦ F (t, y))
        {e' | G e' = level} a' d' hd' (terminalTimeSlackProjectPath z)
        τ.terminalTimeSlackProject :=
      ⟨htraj, heq⟩
    rw [hσ]
    have h₁ := terminalTimeSlackCost_project a hd y σ hL (fun v w' ↦ g (v, w'))
    have h₂ := terminalTimeSlackCost_project a' hd' z τ hL (fun v w' ↦ g (v, w'))
    change variableTimeCost (fun t z ↦ slackRunningCost L (t, z)) (fun v w' ↦ γ (v, w'))
      a d hd y σ = _ at h₁
    change variableTimeCost (fun t z ↦ slackRunningCost L (t, z)) (fun v w' ↦ γ (v, w'))
      a' d' hd' z τ = _ at h₂
    rw [h₁, h₂]
    simpa [y, σ] using hopt a' d' hd' _ _ hw' hb' hz'
  obtain ⟨c, P, hc, hp, hpd, hpm, hpt, hpn⟩ :=
    exists_variableTimeRelaxedPMP_on a d hd y σ₀ hFy hDFy hLy hDLy hFy' hLy'
      γ Γ G₀ (dg.comp dropEndpointSlack) (slackChartDerivative DG) hγc hΓc hγd hΓd
      (slackChartDerivative_surjective DG hregular) hy W hW hwindow hopt'
  obtain ⟨hAC, hder, hmin, htan, hnt⟩ :=
    variableTimeRelaxedPMP_reindex a d hd y σ₀ (slackDynamics k F) (slackDynamicsDerivative DF)
      (slackRunningCost L) (slackCostDerivative DL) (slackChartDerivative DG)
      (dg.comp dropEndpointSlack) c P hp hpd hpm hpt hpn
  let X (t : ℝ) := x (projIcc 0 d hd.le (t - a))
  let R (t : ℝ) := (y (projIcc 0 d hd.le (t - a))).2
  let ν (t : ℝ) := ρ.kernel (projIcc 0 d hd.le (t - a))
  let νs (t : ℝ) := σ.kernel (projIcc 0 d hd.le (t - a))
  let Q (t : ℝ) := P ((t - a) / d)
  have hker := ae_horizonProbability_clamp hd (ρ.kernel_terminalTimeSlackLift_ae w)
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
  obtain ⟨β, p, hproj⟩ := terminalTimeBound_project (lt_add_of_pos_right _ hd) hk w hwlt
    (by simpa only [add_sub_cancel_left] using hk_rate) X R ν νs
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hmap F DF L DL hF hDF hL hDL DG dg c Q hc
      hAC (by simpa only [heqQ, hσ] using hder) (by simpa only [heqQ, hσ] using hmin)
      (by simpa only [heqQ, comp_apply] using htan) hnt
  exact ⟨c, β, p, hproj⟩

end OptimalControl

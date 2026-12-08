/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact relaxed Hamiltonian balance

For a compact control space, the minimized Hamiltonian is an absolutely
continuous representative of the relaxed Hamiltonian. This formalizes the
balance in Berkovitz and Medhin, *Nonlinear Optimal Control Theory* (2012),
Theorem 6.3.17, equations (6.3.21)–(6.3.23), in a minimization convention.

The pointwise minimum fixes the value at each endpoint independently of the
choice of a representative for the conditional control law. Along a relaxed
state–costate pair, averaging the derivatives of the active controls cancels
the state and costate contributions and leaves the explicit time partial.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Interval NNReal Topology

namespace OptimalControl

section Minimum

variable {U : Type*} [TopologicalSpace U] [CompactSpace U] [Nonempty U]

private theorem integral_eq_controlMinimum_of_le [MeasurableSpace U] [BorelSpace U]
    (H : U → ℝ) (hH : Continuous H) (μ : Measure U) [IsProbabilityMeasure μ]
    (hmin : ∀ u, (∫ v, H v ∂μ) ≤ H u) :
    (∫ v, H v ∂μ) = sInf (Set.range H) := by
  obtain ⟨u, -, hu, hleast⟩ :=
    isCompact_univ.exists_sInf_image_eq_and_le (univ_nonempty : (univ : Set U).Nonempty)
      hH.continuousOn
  rw [← image_univ, hu]
  apply le_antisymm (hmin u)
  have hi : Integrable H μ :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace H)
  convert integral_mono (integrable_const (H u)) hi (fun v ↦ hleast v (mem_univ v)) using 1
  simp [measureReal_def]

private theorem ae_active_of_integral_le [MeasurableSpace U] [BorelSpace U]
    (H : U → ℝ) (hH : Continuous H) (μ : Measure U) [IsProbabilityMeasure μ]
    (hmin : ∀ u, (∫ v, H v ∂μ) ≤ H u) :
    ∀ᵐ u ∂μ, H u = sInf (Set.range H) := by
  let m := sInf (Set.range H)
  have he : (∫ u, H u ∂μ) = m := integral_eq_controlMinimum_of_le H hH μ hmin
  have hn : ∀ u, 0 ≤ H u - m := fun u ↦ sub_nonneg.mpr (he ▸ hmin u)
  have hHi : Integrable H μ :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace H)
  have hi : Integrable (fun u ↦ H u - m) μ := hHi.sub (integrable_const m)
  have h0 : (∫ u, H u - m ∂μ) = 0 := by
    rw [integral_sub hHi (integrable_const m), he]
    simp [measureReal_def]
  have haz := (integral_eq_zero_iff_of_nonneg hn hi).mp h0
  filter_upwards [haz] with u hu
  exact sub_eq_zero.mp hu

end Minimum

section Envelope

variable {U : Type*} [MeasurableSpace U]

private theorem deriv_eq_average_of_ae_active
    {H : ℝ → U → ℝ} {m : ℝ → ℝ} {dH : U → ℝ} {dm t : ℝ}
    (μ : Measure U) [IsProbabilityMeasure μ]
    (hlower : ∀ u, ∀ᶠ s in 𝓝 t, m s ≤ H s u)
    (hactive : ∀ᵐ u ∂μ, H t u = m t)
    (hH : ∀ u, HasDerivAt (fun s ↦ H s u) (dH u) t)
    (hm : HasDerivAt m dm t) :
    dm = ∫ u, dH u ∂μ := by
  have heq : dH =ᵐ[μ] fun _ ↦ dm := by
    filter_upwards [hactive] with u hu
    have hloc : IsLocalMax (fun s ↦ m s - H s u) t := by
      filter_upwards [hlower u] with s hs
      change m s - H s u ≤ m t - H t u
      rw [hu, sub_self]
      exact sub_nonpos.mpr hs
    exact (sub_eq_zero.mp (hloc.hasDerivAt_eq_zero (hm.sub (hH u)))).symm
  rw [integral_congr_ae heq]
  simp [measureReal_def]

end Envelope

section Lipschitz

variable {X U : Type*} [PseudoMetricSpace X] [TopologicalSpace U] [CompactSpace U] [Nonempty U]

private theorem lipschitzOnWith_controlMinimum {H : X → U → ℝ} {K : ℝ≥0} {s : Set X}
    (hc : ∀ x ∈ s, Continuous (H x)) (hK : ∀ u, LipschitzOnWith K (H · u) s) :
    LipschitzOnWith K (fun x ↦ sInf (Set.range (H x))) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  obtain ⟨u, -, hu, hleastu⟩ :=
    isCompact_univ.exists_sInf_image_eq_and_le (univ_nonempty : (univ : Set U).Nonempty)
      (hc x hx).continuousOn
  obtain ⟨v, -, hv, hleastv⟩ :=
    isCompact_univ.exists_sInf_image_eq_and_le (univ_nonempty : (univ : Set U).Nonempty)
      (hc y hy).continuousOn
  rw [← image_univ, ← image_univ, hu, hv, Real.dist_eq, abs_le]
  have hu' := (abs_le.mp (by simpa only [Real.dist_eq] using (hK u).dist_le_mul x hx y hy)).1
  have hv' := (abs_le.mp (by simpa only [Real.dist_eq] using (hK v).dist_le_mul x hx y hy)).2
  exact ⟨by linarith [hleastv u (mem_univ u)], by linarith [hleastu v (mem_univ v)]⟩

end Lipschitz

section Balance

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]

omit [MeasurableSpace U] [BorelSpace U] in
/-- A compact-control envelope is absolutely continuous along an absolutely continuous
path. Joint continuity of the derivative in the state and control gives a common local
Lipschitz bound over a closed ball containing the path. -/
private theorem absolutelyContinuousOnInterval_controlMinimum
    {H : X → U → ℝ} {D : X → U → X →L[ℝ] ℝ} {q : ℝ → X} {a b : ℝ}
    (hc : Continuous (Function.uncurry H)) (hDc : Continuous (Function.uncurry D))
    (hD : ∀ z u, HasFDerivAt (H · u) (D z u) z)
    (hq : AbsolutelyContinuousOnInterval q a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ sInf (Set.range (H (q t)))) a b := by
  obtain ⟨R, hR⟩ := hq.exists_bound
  let S := Metric.closedBall (0 : X) R
  have hqS : MapsTo q (uIcc a b) S := fun t ht ↦ by
    simpa [S, dist_zero_right] using hR t ht
  have hK : IsCompact (S ×ˢ (univ : Set U)) :=
    (isCompact_closedBall (0 : X) R).prod isCompact_univ
  obtain ⟨K, hK⟩ := hK.bddAbove_image hDc.nnnorm.continuousOn
  have hLc : ∀ u, LipschitzOnWith K (H · u) S := by
    intro u
    exact (convex_closedBall (0 : X) R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z hz ↦ (hD z u).hasFDerivWithinAt)
      (fun z hz ↦ hK ⟨(z, u), ⟨hz, mem_univ u⟩, rfl⟩)
  have hc' : ∀ z ∈ S, Continuous (H z) :=
    fun z _ ↦ hc.comp (.prodMk_right z)
  exact (lipschitzOnWith_controlMinimum hc' hLc).comp_absolutelyContinuousOnInterval hqS hq

/-- At almost every time, the derivative of the compact-control envelope equals the
average derivative of the active branches. This uses all minimizing controls and
applies to arbitrary probability kernels. -/
private theorem controlMinimum_ae_hasDerivAt
    {H : X → U → ℝ} {D : X → U → X →L[ℝ] ℝ} {q dq : ℝ → X} {a b : ℝ}
    (hc : Continuous (Function.uncurry H)) (hDc : Continuous (Function.uncurry D))
    (hD : ∀ z u, HasFDerivAt (H · u) (D z u) z)
    (hq : AbsolutelyContinuousOnInterval q a b)
    (hqd : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt q (dq t) t)
    (μ : ℝ → Measure U) [∀ t, IsProbabilityMeasure (μ t)]
    (hmin : ∀ᵐ t : ℝ, t ∈ uIcc a b →
      ∀ u, (∫ v, H (q t) v ∂μ t) ≤ H (q t) u) :
    ∀ᵐ t : ℝ, t ∈ uIcc a b →
      HasDerivAt (fun s ↦ sInf (Set.range (H (q s))))
        (∫ u, D (q t) u (dq t) ∂μ t) t := by
  let m := fun s ↦ sInf (Set.range (H (q s)))
  have hm := absolutelyContinuousOnInterval_controlMinimum hc hDc hD hq
  have hHc : ∀ z, Continuous (H z) := fun z ↦ hc.comp (.prodMk_right z)
  filter_upwards [hm.ae_differentiableAt, hqd, hmin] with t hmd hqdt hmint ht
  have hbranch : ∀ u, HasDerivAt (fun s ↦ H (q s) u) (D (q t) u (dq t)) t :=
    fun u ↦ (hD (q t) u).comp_hasDerivAt t (hqdt ht)
  have ha := ae_active_of_integral_le (H (q t)) (hHc (q t)) (μ t) (hmint ht)
  have hlower : ∀ u, ∀ᶠ s in 𝓝 t, m s ≤ H (q s) u :=
    fun u ↦ Eventually.of_forall fun s ↦
      csInf_le ((isCompact_range (hHc (q s))).bddBelow) ⟨u, rfl⟩
  have hd := (hmd ht).hasDerivAt
  have he := deriv_eq_average_of_ae_active (μ t) hlower ha hbranch hd
  rwa [← he]

end Balance
section Product

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private theorem absolutelyContinuousOnInterval_prodMk {f : ℝ → X} {g : ℝ → Y} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (f t, g t)) a b := by
  unfold AbsolutelyContinuousOnInterval at *
  apply squeeze_zero' ?_ ?_ (by simpa using hf.add hg)
  · exact .of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  filter_upwards with I
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ max_le_add_of_nonneg dist_nonneg dist_nonneg

end Product

section Hamiltonian

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Phase" => (ℝ × E) × (E →L[ℝ] ℝ)

/-- The Hamiltonian in the minimization convention, with running-cost coefficient `c`. -/
def controlHamiltonian (c : ℝ) (L : (ℝ × E) → U → ℝ) (F : (ℝ × E) → U → E)
    (q : Phase) (u : U) : ℝ :=
  c * L q.1 u - q.2 (F q.1 u)

private noncomputable def controlHamiltonianDerivative (c : ℝ)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (q : Phase) (u : U) : Phase →L[ℝ] ℝ :=
  let π := ContinuousLinearMap.fst ℝ (ℝ × E) Dual
  c • (DL q.1 u).comp π - ((q.2.comp (DF q.1 u)).comp π +
    (ContinuousLinearMap.apply ℝ ℝ (F q.1 u)).comp
      (ContinuousLinearMap.snd ℝ (ℝ × E) Dual))

private theorem controlHamiltonianDerivative_apply (c : ℝ)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (q : Phase) (u : U) (v : Phase) :
    controlHamiltonianDerivative c DL F DF q u v =
      (c * DL q.1 u v.1 - q.2 (DF q.1 u v.1)) - v.2 (F q.1 u) := by
  simp [controlHamiltonianDerivative]
  ring

private theorem hasFDerivAt_controlHamiltonian (c : ℝ)
    {L : (ℝ × E) → U → ℝ} {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    {F : (ℝ × E) → U → E} {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E}
    {q : Phase} {u : U}
    (hL : HasFDerivAt (L · u) (DL q.1 u) q.1)
    (hF : HasFDerivAt (F · u) (DF q.1 u) q.1) :
    HasFDerivAt (controlHamiltonian c L F · u) (controlHamiltonianDerivative c DL F DF q u) q := by
  let fst := ContinuousLinearMap.fst ℝ (ℝ × E) Dual
  let snd := ContinuousLinearMap.snd ℝ (ℝ × E) Dual
  have hL' := hL.comp q fst.hasFDerivAt
  have hF' := hF.comp q fst.hasFDerivAt
  have h := (hL'.const_smul c).sub (snd.hasFDerivAt.clm_apply hF')
  convert h using 1
  · funext v
    rfl
  · apply ContinuousLinearMap.ext
    intro v
    rw [controlHamiltonianDerivative_apply]
    simp [fst, snd]
    ring

variable [TopologicalSpace U]

private theorem continuous_controlHamiltonian (c : ℝ)
    {L : (ℝ × E) → U → ℝ} {F : (ℝ × E) → U → E}
    (hL : Continuous (Function.uncurry L)) (hF : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (controlHamiltonian c L F)) := by
  have hπ : Continuous (fun q : Phase × U ↦ (q.1.1, q.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  exact (continuous_const.mul (hL.comp hπ)).sub
    (continuous_fst.snd.clm_apply (hF.comp hπ))

private theorem continuous_controlHamiltonianDerivative (c : ℝ)
    {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    {F : (ℝ × E) → U → E} {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E}
    (hDL : Continuous (Function.uncurry DL)) (hF : Continuous (Function.uncurry F))
    (hDF : Continuous (Function.uncurry DF)) :
    Continuous (Function.uncurry (controlHamiltonianDerivative c DL F DF)) := by
  let fst := ContinuousLinearMap.fst ℝ (ℝ × E) Dual
  let snd := ContinuousLinearMap.snd ℝ (ℝ × E) Dual
  have hπ : Continuous (fun q : Phase × U ↦ (q.1.1, q.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have h₁ := ((hDL.comp hπ).clm_comp (continuous_const (y := fst))).const_smul c
  have h₂ := (continuous_fst.snd.clm_comp (hDF.comp hπ)).clm_comp
    (continuous_const (y := fst))
  have h₃ := ((ContinuousLinearMap.apply ℝ ℝ).continuous.comp (hF.comp hπ)).clm_comp
    (continuous_const (y := snd))
  exact h₁.sub (h₂.add h₃)

end Hamiltonian

section PhysicalBalance

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
  [MeasurableSpace U] [BorelSpace U]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Phase" => (ℝ × E) × (E →L[ℝ] ℝ)

/-- The spatial Hamiltonian derivative in the minimization convention. -/
noncomputable def controlHamiltonianStateDerivative (c : ℝ)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (z : ℝ × E) (p : Dual) (u : U) : Dual :=
  (c • DL z u - p.comp (DF z u)).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- The partial time Hamiltonian derivative, with state and costate held fixed. -/
def controlHamiltonianTimeDerivative (c : ℝ)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (z : ℝ × E) (p : Dual) (u : U) : ℝ :=
  c * DL z u (1, 0) - p (DF z u (1, 0))

omit [FiniteDimensional ℝ E] [Nonempty U] in
/-- The state and costate contributions to the averaged Hamiltonian derivative
cancel under their averaged equations. -/
private theorem integral_controlHamiltonianDerivative
    (c : ℝ) (F : (ℝ × E) → U → E)
    (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E) (z : ℝ × E) (p : Dual)
    (hF : Continuous (F z)) (hDL : Continuous (DL z)) (hDF : Continuous (DF z))
    (μ : Measure U) [IsProbabilityMeasure μ] :
    (∫ u, controlHamiltonianDerivative c DL F DF (z, p) u
        ((1, ∫ v, F z v ∂μ), ∫ v, controlHamiltonianStateDerivative c DL DF z p v ∂μ) ∂μ) =
      ∫ u, controlHamiltonianTimeDerivative c DL DF z p u ∂μ := by
  let dx := ∫ v, F z v ∂μ
  let A := controlHamiltonianStateDerivative c DL DF z p
  let dt := controlHamiltonianTimeDerivative c DL DF z p
  let dp := ∫ v, A v ∂μ
  have hcA : Continuous A :=
    ((hDL.const_smul c).sub (continuous_const.clm_comp hDF)).clm_comp continuous_const
  have hct : Continuous dt :=
    (continuous_const.mul (hDL.clm_apply continuous_const)).sub
      (p.continuous.comp (hDF.clm_apply continuous_const))
  have hiA : Integrable A μ :=
    hcA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace A)
  have hiF : Integrable (F z) μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (F z))
  have hit : Integrable dt μ :=
    hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace dt)
  let eval := ContinuousLinearMap.apply ℝ ℝ dx
  have hiAx : Integrable (fun u ↦ A u dx) μ := eval.integrable_comp hiA
  have hipF : Integrable (fun u ↦ dp (F z u)) μ := dp.integrable_comp hiF
  have hsplit (u : U) : controlHamiltonianDerivative c DL F DF (z, p) u ((1, dx), dp) =
      dt u + A u dx - dp (F z u) := by
    have hsplit : ((1 : ℝ), dx) = (1, 0) + (0, dx) := by simp
    rw [controlHamiltonianDerivative_apply, hsplit]
    simp only [map_add, dt, A, controlHamiltonianTimeDerivative,
      controlHamiltonianStateDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, sub_apply,
      smul_apply, smul_eq_mul]
    ring
  change (∫ u, controlHamiltonianDerivative c DL F DF (z, p) u ((1, dx), dp) ∂μ) =
    ∫ u, dt u ∂μ
  simp_rw [hsplit]
  calc
    _ = (∫ u, dt u + A u dx ∂μ) - ∫ u, dp (F z u) ∂μ :=
      integral_sub (hit.add hiAx) hipF
    _ = (∫ u, dt u ∂μ) + (∫ u, A u dx ∂μ) - ∫ u, dp (F z u) ∂μ := by
      exact congrArg (· - _) (integral_add hit hiAx)
    _ = ∫ u, dt u ∂μ := by
      have hAx : (∫ u, A u dx ∂μ) = dp dx := eval.integral_comp_comm hiA
      have hpF : (∫ u, dp (F z u) ∂μ) = dp dx := dp.integral_comp_comm hiF
      rw [hAx, hpF, add_sub_cancel_right]

/-- Hamiltonian balance along a moving absolutely continuous clock. The
state and costate equations are multiplied by the clock speed. The envelope
then has derivative equal to the averaged physical time partial multiplied
by that speed. -/
theorem relaxedHamiltonian_balance_clock (c a b : ℝ)
    {L : (ℝ × E) → U → ℝ} {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    {F : (ℝ × E) → U → E} {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E}
    (hL : Continuous (Function.uncurry L)) (hDL : Continuous (Function.uncurry DL))
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hL' : ∀ z u, HasFDerivAt (L · u) (DL z u) z)
    (hF' : ∀ z u, HasFDerivAt (F · u) (DF z u) z)
    {τ v : ℝ → ℝ} {x : ℝ → E} {p : ℝ → Dual}
    (hτ : AbsolutelyContinuousOnInterval τ a b)
    (hx : AbsolutelyContinuousOnInterval x a b) (hp : AbsolutelyContinuousOnInterval p a b)
    (μ : ℝ → Measure U) [∀ t, IsProbabilityMeasure (μ t)]
    (hτ' : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt τ (v t) t)
    (hx' : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt x (v t • ∫ u, F (τ t, x t) u ∂μ t) t)
    (hp' : ∀ᵐ t : ℝ, t ∈ uIcc a b →
      HasDerivAt p (v t • ∫ u, controlHamiltonianStateDerivative c DL DF (τ t, x t) (p t) u ∂μ t) t)
    (hmin : ∀ᵐ t : ℝ, t ∈ uIcc a b → ∀ u,
      (∫ v, controlHamiltonian c L F ((τ t, x t), p t) v ∂μ t) ≤
        controlHamiltonian c L F ((τ t, x t), p t) u) :
    let m := fun t ↦ sInf (Set.range (controlHamiltonian c L F ((τ t, x t), p t)))
    let htime := fun t ↦ v t * ∫ u, controlHamiltonianTimeDerivative c DL DF (τ t, x t) (p t) u ∂μ t
    AbsolutelyContinuousOnInterval m a b ∧
      (∀ᵐ t : ℝ, t ∈ uIcc a b →
        (∫ u, controlHamiltonian c L F ((τ t, x t), p t) u ∂μ t) = m t) ∧
      (∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt m (htime t) t) ∧
      (∀ t ∈ uIcc a b, m t = m a + ∫ r in a..t, htime r) := by
  let q : ℝ → Phase := fun t ↦ ((τ t, x t), p t)
  let m := fun t ↦ sInf (Set.range (controlHamiltonian c L F ((τ t, x t), p t)))
  let htime := fun t ↦ v t * ∫ u, controlHamiltonianTimeDerivative c DL DF (τ t, x t) (p t) u ∂μ t
  let dq₁ : ℝ → Phase := fun t ↦
    ((1, ∫ u, F (τ t, x t) u ∂μ t),
      ∫ u, controlHamiltonianStateDerivative c DL DF (τ t, x t) (p t) u ∂μ t)
  let dq : ℝ → Phase := fun t ↦ v t • dq₁ t
  have hq := absolutelyContinuousOnInterval_prodMk (absolutelyContinuousOnInterval_prodMk hτ hx) hp
  have hq' : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt q (dq t) t := by
    filter_upwards [hτ', hx', hp'] with t hτt hxt hpt ht
    simpa [q, dq, dq₁, smul_eq_mul] using ((hτt ht).prodMk (hxt ht)).prodMk (hpt ht)
  have hc := continuous_controlHamiltonian c hL hF
  have hDc := continuous_controlHamiltonianDerivative c hDL hF hDF
  have hD (z : Phase) (u : U) := hasFDerivAt_controlHamiltonian c (hL' z.1 u) (hF' z.1 u)
  have hm := absolutelyContinuousOnInterval_controlMinimum hc hDc hD hq
  have hme : ∀ᵐ t : ℝ, t ∈ uIcc a b →
      (∫ u, controlHamiltonian c L F (q t) u ∂μ t) = m t := by
    filter_upwards [hmin] with t hmint ht
    exact integral_eq_controlMinimum_of_le _ (hc.comp (.prodMk_right (q t))) (μ t) (hmint ht)
  have hmd : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt m (htime t) t := by
    filter_upwards [controlMinimum_ae_hasDerivAt hc hDc hD hq hq' μ hmin]
      with t hdt ht
    have hi := integral_controlHamiltonianDerivative c F DL DF (τ t, x t) (p t)
      (hF.comp (.prodMk_right _)) (hDL.comp (.prodMk_right _)) (hDF.comp (.prodMk_right _)) (μ t)
    have hd := hdt ht
    change HasDerivAt m (∫ u, controlHamiltonianDerivative c DL F DF (q t) u (v t • dq₁ t)
      ∂μ t) t at hd
    simpa only [map_smul, smul_eq_mul, integral_const_mul, q, dq₁, htime, hi] using hd
  change AbsolutelyContinuousOnInterval m a b ∧ _ ∧ _ ∧ _
  refine ⟨hm, hme, hmd, ?_⟩
  intro t ht
  have hi := (hm.mono (uIcc_subset_uIcc_left ht)).integral_deriv_eq_sub
  have he : (∫ r in a..t, htime r) = ∫ r in a..t, deriv m r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hmd] with r hdr hr
    exact (hdr (uIcc_subset_uIcc_left ht (uIoc_subset_uIcc hr))).deriv.symm
  linarith

/-- Compact-control Hamiltonian balance (Berkovitz–Medhin Theorem 6.3.17,
equations (6.3.21)–(6.3.23)). The actual pointwise minimum is an absolutely
continuous representative of the relaxed Hamiltonian. Its a.e. derivative
is the averaged partial time derivative, and its values at both endpoints
are determined by that representative. -/
theorem relaxedHamiltonian_balance (c a b : ℝ)
    {L : (ℝ × E) → U → ℝ} {DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ}
    {F : (ℝ × E) → U → E} {DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E}
    (hL : Continuous (Function.uncurry L)) (hDL : Continuous (Function.uncurry DL))
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hL' : ∀ z u, HasFDerivAt (L · u) (DL z u) z)
    (hF' : ∀ z u, HasFDerivAt (F · u) (DF z u) z)
    {x : ℝ → E} {p : ℝ → Dual}
    (hx : AbsolutelyContinuousOnInterval x a b) (hp : AbsolutelyContinuousOnInterval p a b)
    (μ : ℝ → Measure U) [∀ t, IsProbabilityMeasure (μ t)]
    (hx' : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt x (∫ u, F (t, x t) u ∂μ t) t)
    (hp' : ∀ᵐ t : ℝ, t ∈ uIcc a b →
      HasDerivAt p (∫ u, controlHamiltonianStateDerivative c DL DF (t, x t) (p t) u ∂μ t) t)
    (hmin : ∀ᵐ t : ℝ, t ∈ uIcc a b → ∀ u,
      (∫ v, controlHamiltonian c L F ((t, x t), p t) v ∂μ t) ≤
        controlHamiltonian c L F ((t, x t), p t) u) :
    let m := fun t ↦ sInf (Set.range (controlHamiltonian c L F ((t, x t), p t)))
    let htime := fun t ↦ ∫ u, controlHamiltonianTimeDerivative c DL DF (t, x t) (p t) u ∂μ t
    AbsolutelyContinuousOnInterval m a b ∧
      (∀ᵐ t : ℝ, t ∈ uIcc a b →
        (∫ u, controlHamiltonian c L F ((t, x t), p t) u ∂μ t) = m t) ∧
      (∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt m (htime t) t) ∧
      (∀ t ∈ uIcc a b, m t = m a + ∫ r in a..t, htime r) := by
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) a b :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) (by simp)).absolutelyContinuousOnInterval
  have hid' : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt (fun s : ℝ ↦ s) 1 t :=
    Eventually.of_forall fun t _ ↦ hasDerivAt_id t
  have h := relaxedHamiltonian_balance_clock (τ := fun t ↦ t) (v := fun _ ↦ 1) c a b
    hL hDL hF hDF hL' hF' hid hx hp μ hid'
    (by simpa only [one_smul] using hx') (by simpa only [one_smul] using hp') hmin
  simpa only [one_mul] using h

end PhysicalBalance

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.CompactOccupationMayerPMP
public import DynamicalSystems.OptimalControl.ContinuousTime.OccupationHamiltonianMinimum
import DynamicalSystems.OptimalControl.ContinuousTime.StateMultiplierCostate
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Covector form of compact occupation-control necessity

A continuous linear coordinate equivalence permits the Hilbert-space endpoint
proof to be applied in a finite-dimensional real normed state space. Adjoint
conditions are then intrinsic covector equations in the original coordinates.
-/

public section

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ContDiff Interval RealInnerProductSpace Topology
open ContinuousLinearMap

namespace OptimalControl

variable {X Y M U : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

private noncomputable def trajectoryCoordinates {T : ℝ} (e : X ≃L[ℝ] Y) (γ : C(Icc 0 T, X)) :
    C(Icc 0 T, Y) :=
  ⟨fun s ↦ e (γ s), e.continuous.comp γ.continuous⟩

omit [Nonempty U] in
private theorem relaxedTrajectory_coordinates_iff {T : ℝ} (hT : 0 < T)
    (e : X ≃L[ℝ] Y) {F : X → U → X} (hF : Continuous (Function.uncurry F))
    (γ : C(Icc 0 T, X)) (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (x₀ : X) :
    IsRelaxedTrajectory hT (fun _ x u ↦ e (F (e.symm x) u)) (e x₀)
      (BoundedContinuousFunction.mkOfCompact (trajectoryCoordinates e γ)) ρ ↔
      IsRelaxedTrajectory hT (fun _ ↦ F) x₀ (BoundedContinuousFunction.mkOfCompact γ) ρ := by
  let f : ControlTime T × U → X := fun z ↦ F (γ z.1) z.2
  have hf : Continuous f := hF.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
  have he (t : ControlTime T) :
      ∫ z in Ioc (timeZero T hT.le) t ×ˢ univ, e (f z) ∂ρ.measure =
        e (∫ z in Ioc (timeZero T hT.le) t ×ˢ univ, f z ∂ρ.measure) :=
    e.toContinuousLinearMap.integral_comp_comm
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hs (t : ControlTime T) : (trajectoryCoordinates e γ) t = e (γ t) := rfl
  constructor
  · intro h t
    have hh := h t
    simp only [BoundedContinuousFunction.mkOfCompact_apply, hs,
      ContinuousLinearEquiv.symm_apply_apply, he, ← map_smul, ← map_add, f] at hh
    exact e.injective hh
  · intro h t
    simp only [BoundedContinuousFunction.mkOfCompact_apply, hs,
      ContinuousLinearEquiv.symm_apply_apply, he, ← map_smul, ← map_add, f]
    exact congrArg e (h t)

private theorem absolutelyContinuous_hasDerivAt_of_backwardIntegral
    {T : ℝ} (hT : 0 < T) {P D : ℝ → X}
    (hD : IntervalIntegrable D volume 0 T)
    (hP : ∀ s ∈ Icc 0 T, P s = P T + ∫ r in s..T, D r) :
    AbsolutelyContinuousOnInterval P 0 T ∧
      ∀ᵐ s : ℝ, s ∈ Icc 0 T → HasDerivAt P (-D s) s := by
  have hP' (s : ℝ) (hs : s ∈ Icc 0 T) : P s = P 0 - ∫ r in 0..s, D r := by
    have hi₀ : IntervalIntegrable D volume 0 s :=
      hD.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT.le ▸ hs))
    rw [hP s hs, hP 0 (left_mem_Icc.mpr hT.le),
      ← intervalIntegral.integral_add_adjacent_intervals hi₀ (hi₀.symm.trans hD)]
    abel
  have hAC := (LipschitzOnWith.of_dist_le_mul (f := fun _ : ℝ ↦ P 0) (K := 0)
    (by simp)).absolutelyContinuousOnInterval.fun_sub
      (BoundedState.absolutelyContinuousOnInterval_integral hD)
  refine ⟨hAC.congr (by rw [uIcc_of_le hT.le]; exact fun s hs ↦ (hP' s hs).symm), ?_⟩
  filter_upwards [hD.ae_hasDerivAt_integral, (Ioo_ae_eq_Icc : Ioo (0 : ℝ) T =ᵐ[volume] Icc 0 T)]
    with s hs he hI
  have hs' := he.mpr hI
  apply ((hs (uIcc_of_le hT.le ▸ hI) 0 left_mem_uIcc).const_sub (P 0)).congr_of_eventuallyEq
  exact eventuallyEq_of_mem (Icc_mem_nhds hs'.1 hs'.2) fun t ht ↦ hP' t ht

set_option maxHeartbeats 900000 in
-- Changing coordinates in the actual comparison problem needs both endpoint and operator maps.
/-- Necessary Mayer covectors in any finite-dimensional real normed state
space. This includes an almost-everywhere minimum over the original controls.
The sign convention is to minimize minus the pairing with the field. -/
theorem exists_compactOccupationCovectorPMP {T : ℝ} (hT : 0 < T)
    {F : X → U → X} {DF : X → U → X →L[ℝ] X}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (γ : C(Icc 0 T, X))
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (S : Set X) (hS : IsOpen S) (hxS : γ (timeZero T hT.le) ∈ S)
    (Φ : X × X → ℝ) (G : X × X → M) (DΦ : X × X →L[ℝ] ℝ) (DG : X × X →L[ℝ] M)
    (hsol : IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
      (BoundedContinuousFunction.mkOfCompact γ) ρ)
    (hΦ : ContDiffAt ℝ 1 Φ (γ (timeZero T hT.le), γ (timeEnd T hT.le)))
    (hG : ContDiffAt ℝ 1 G (γ (timeZero T hT.le), γ (timeEnd T hT.le)))
    (hΦ' : HasFDerivAt Φ DΦ (γ (timeZero T hT.le), γ (timeEnd T hT.le)))
    (hG' : HasFDerivAt G DG (γ (timeZero T hT.le), γ (timeEnd T hT.le)))
    (hregular : Function.Surjective DG)
    (hopt : ∀ (ζ : C(Icc 0 T, X)) (σ : RelaxedControl
      (ControlTime T) U (horizonProbability T hT)),
      ζ (timeZero T hT.le) ∈ S →
      IsRelaxedTrajectory hT (fun _ ↦ F) (ζ (timeZero T hT.le))
        (BoundedContinuousFunction.mkOfCompact ζ) σ →
      G (ζ (timeZero T hT.le), ζ (timeEnd T hT.le)) =
        G (γ (timeZero T hT.le), γ (timeEnd T hT.le)) →
      Φ (γ (timeZero T hT.le), γ (timeEnd T hT.le)) ≤
        Φ (ζ (timeZero T hT.le), ζ (timeEnd T hT.le))) :
    let proj := projIcc 0 T hT.le
    let A := fun s ↦ ∫ u, DF (γ (proj s)) u ∂ρ.kernel (proj s)
    ∃ (c : ℝ) (P : ℝ → X →L[ℝ] ℝ), 0 ≤ c ∧ (c ≠ 0 ∨ P 0 ≠ 0 ∨ P T ≠ 0) ∧
      AbsolutelyContinuousOnInterval P 0 T ∧
      IntervalIntegrable (fun r ↦ (P r).comp (A r)) volume 0 T ∧
      (∀ s ∈ Icc 0 T, P s = P T + ∫ r in s..T, (P r).comp (A r)) ∧
      (∀ᵐ s : ℝ, s ∈ Icc 0 T → HasDerivAt P (-(P s).comp (A s)) s) ∧
      (∀ z : X × X, DG z = 0 → P 0 z.1 - P T z.2 = c * DΦ z) ∧
      ∀ᵐ s : ℝ, s ∈ Icc 0 T → ∀ u,
        (∫ v, -P s (F (γ (proj s)) v) ∂ρ.kernel (proj s)) ≤ -P s (F (γ (proj s)) u) := by
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ X))
  let e : X ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let e₂ := e.symm.prodCongr e.symm
  let E := e.toContinuousLinearMap
  let C := (e.arrowCongr e).toContinuousLinearMap
  let F' (x : V) (u : U) := e (F (e.symm x) u)
  let DF' (x : V) (u : U) := C (DF (e.symm x) u)
  let γ' := trajectoryCoordinates e γ
  let S' := e.symm ⁻¹' S
  let Φ' := Φ ∘ e₂
  let G' := G ∘ e₂
  let proj := projIcc 0 T hT.le
  let A (s : ℝ) := ∫ u, DF (γ (proj s)) u ∂ρ.kernel (proj s)
  let A' (s : ℝ) := ∫ u, DF' (γ' (proj s)) u ∂ρ.kernel (proj s)
  have heγ (t : ControlTime T) : e.symm (γ' t) = γ t := e.symm_apply_apply _
  have hF' : Continuous (Function.uncurry F') :=
    e.continuous.comp (hF.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  have hDF' : Continuous (Function.uncurry DF') :=
    C.continuous.comp (hDF.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  have hder' (x : V) (u : U) : HasFDerivAt (F' · u) (DF' x u) x :=
    E.hasFDerivAt.comp x ((hder (e.symm x) u).comp x e.symm.toContinuousLinearMap.hasFDerivAt)
  have hes : e₂ (γ' (timeZero T hT.le), γ' (timeEnd T hT.le)) =
      (γ (timeZero T hT.le), γ (timeEnd T hT.le)) := Prod.ext (heγ _) (heγ _)
  have htraj' := (relaxedTrajectory_coordinates_iff hT e hF γ ρ _).mpr hsol
  have hΦc := (hes ▸ hΦ).comp _ e₂.toContinuousLinearMap.contDiff.contDiffAt
  have hGc := (hes ▸ hG).comp _ e₂.toContinuousLinearMap.contDiff.contDiffAt
  have hΦd := (hes ▸ hΦ').comp _ e₂.toContinuousLinearMap.hasFDerivAt
  have hGd := (hes ▸ hG').comp _ e₂.toContinuousLinearMap.hasFDerivAt
  have hopt' (ζ : C(Icc 0 T, V))
      (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) :
      ζ (timeZero T hT.le) ∈ S' →
      IsRelaxedTrajectory hT (fun _ ↦ F') (ζ (timeZero T hT.le))
        (BoundedContinuousFunction.mkOfCompact ζ) σ →
      G' (ζ (timeZero T hT.le), ζ (timeEnd T hT.le)) =
        G' (γ' (timeZero T hT.le), γ' (timeEnd T hT.le)) →
      Φ' (γ' (timeZero T hT.le), γ' (timeEnd T hT.le)) ≤
        Φ' (ζ (timeZero T hT.le), ζ (timeEnd T hT.le)) := by
    intro hs hz hg
    let ζ₀ := trajectoryCoordinates e.symm ζ
    have heq : trajectoryCoordinates e ζ₀ = ζ := ContinuousMap.ext fun s ↦ e.apply_symm_apply _
    have htraj := (relaxedTrajectory_coordinates_iff hT e hF ζ₀ σ (ζ₀ (timeZero T hT.le))).mp
      (by simpa only [heq, show e (ζ₀ (timeZero T hT.le)) = ζ (timeZero T hT.le) from
        e.apply_symm_apply _] using hz)
    change G (ζ₀ (timeZero T hT.le), ζ₀ (timeEnd T hT.le)) = G (e₂ _) at hg
    rw [hes] at hg
    change Φ (e₂ _) ≤ Φ (ζ₀ (timeZero T hT.le), ζ₀ (timeEnd T hT.le))
    rw [hes]
    exact hopt ζ₀ σ hs htraj hg
  have hS' : γ' (timeZero T hT.le) ∈ S' := by
    change e.symm (γ' _) ∈ S
    rwa [heγ]
  obtain ⟨c, p, hc, hp, hn, hAi, hP, htan, hcomp⟩ := exists_compactOccupationMayerPMP hT
    hF' hDF' hder' γ' ρ S' (hS.preimage e.symm.continuous) hS' Φ' G'
    (DΦ.comp e₂.toContinuousLinearMap) (DG.comp e₂.toContinuousLinearMap)
    htraj' hΦc hGc hΦd hGd (hregular.comp e₂.surjective) hopt'
  let Ψ : V →L[ℝ] (X →L[ℝ] ℝ) :=
    ((compL ℝ X V ℝ).flip E).comp (innerSL ℝ)
  let P (s : ℝ) := Ψ (p s)
  have hPe (s : ℝ) (x : X) : P s x = ⟪p s, e x⟫ := rfl
  have hAi' (s : ℝ) : Integrable (DF (γ (proj s))) (ρ.kernel (proj s)) :=
    (hDF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hA (s : ℝ) : A' s = C (A s) := by
    unfold A'
    simp_rw [DF', heγ]
    exact C.integral_comp_comm (hAi' s)
  have hψ (s : ℝ) : Ψ ((A' s).adjoint (p s)) = (P s).comp (A s) := by
    ext x
    change ⟪(A' s).adjoint (p s), e x⟫ = ⟪p s, e (A s x)⟫
    rw [adjoint_inner_left, hA]
    change ⟪p s, ((e.arrowCongr e) (A s)) (e x)⟫ = ⟪p s, e (A s x)⟫
    rw [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_apply_apply]
  change IntervalIntegrable (fun s ↦ (A' s).adjoint (p s)) volume 0 T at hAi
  have hD : IntervalIntegrable (fun s ↦ (P s).comp (A s)) volume 0 T := by
    simp_rw [← hψ]
    exact intervalIntegrable_iff.2 (Ψ.integrable_comp hAi.def')
  have hPrim (s : ℝ) (hs : s ∈ Icc 0 T) :
      P s = P T + ∫ r in s..T, (P r).comp (A r) := by
    have hh := congrArg Ψ (hP s hs)
    rw [map_add, ← Ψ.intervalIntegral_comp_comm
      ((hAi.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT.le ▸ hs))).symm.trans hAi),
      show (fun r ↦ Ψ ((A' r).adjoint (p r))) = fun r ↦ (P r).comp (A r) from
        funext hψ] at hh
    exact hh
  have hn' (s : ℝ) (hz : P s = 0) : p s = 0 := by
    have h := hPe s (e.symm (p s))
    rw [hz, zero_apply, e.apply_symm_apply, real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖p s‖])
  have ht (z : X × X) (hz : DG z = 0) : P 0 z.1 - P T z.2 = c * DΦ z := by
    let w := (e z.1, e z.2)
    have hw : e₂ w = z := Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
    have hh := htan w (by change DG (e₂ w) = 0; rw [hw, hz])
    change ⟪p 0, e z.1⟫ - ⟪p T, e z.2⟫ = c * DΦ (e₂ w) at hh
    simpa only [hw, hPe] using hh
  obtain ⟨hAC, hDiff⟩ := absolutelyContinuous_hasDerivAt_of_backwardIntegral hT hD hPrim
  refine ⟨c, P, hc, ?_, hAC, hD, hPrim, hDiff, ht, ?_⟩
  · contrapose! hn
    exact ⟨hn.1, hn' 0 hn.2.1, hn' T hn.2.2⟩
  let H (s : ControlTime T) (u : U) := -P s (F (γ s) u)
  have hPc : Continuous P := Ψ.continuous.comp hp
  have hH : Continuous (Function.uncurry H) :=
    ((hPc.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
      (hF.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd))).neg
  have hmin (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) :
      (∫ s in 0..T, ∫ u, H (proj s) u ∂ρ.kernel (proj s)) ≤
        ∫ s in 0..T, ∫ u, H (proj s) u ∂σ.kernel (proj s) := by
    let w (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) (s : ℝ) :=
      ∫ u, H (proj s) u ∂σ.kernel (proj s)
    have hw (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) :
        IntervalIntegrable (w σ) volume 0 T :=
      intervalIntegrable_relaxed_average_horizon hT hH σ
    have hx (σ : RelaxedControl (ControlTime T) U (horizonProbability T hT)) (s : ℝ) :
        -w σ s = ⟪p (proj s), ∫ u, F' (γ' (proj s)) u ∂σ.kernel (proj s)⟫ := by
      let L := (innerSL ℝ (p (proj s))).comp E
      have hi : Integrable (F (γ (proj s))) (σ.kernel (proj s)) :=
        (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      dsimp only [w, H, F']
      rw [integral_neg, neg_neg]
      simp_rw [heγ]
      exact (L.integral_comp_comm hi).trans (congrArg (innerSL ℝ (p (proj s)))
        (E.integral_comp_comm hi).symm)
    have hh := hcomp σ
    change (∫ s in 0..T, w ρ s) ≤ ∫ s in 0..T, w σ s
    apply sub_nonpos.mp
    rw [← intervalIntegral.integral_sub (hw ρ) (hw σ)]
    refine le_trans (le_of_eq ?_) hh
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    have hI : s ∈ Icc 0 T := uIcc_of_le hT.le ▸ uIoc_subset_uIcc hs
    have hps : (proj s : ℝ) = s := by rw [show proj s = ⟨s, hI⟩ from projIcc_of_mem hT.le hI]
    have hps' (σ' : RelaxedControl (ControlTime T) U (horizonProbability T hT)) :
        -w σ' s = ⟪p s, ∫ u, F' (γ' (proj s)) u ∂σ'.kernel (proj s)⟫ := by
      simpa only [hps] using hx σ' s
    change w ρ s - w σ s = ⟪p s, (∫ u, F' (γ' (proj s)) u ∂σ.kernel (proj s)) -
      (∫ u, F' (γ' (proj s)) u ∂ρ.kernel (proj s))⟫
    rw [inner_sub_right, ← hps' σ, ← hps' ρ]
    ring
  have hm := ae_minimum_of_occupationComparisons hT ρ hH hmin
  have hm' := (ae_restrict_iff' measurableSet_Ioc).mp hm
  filter_upwards [hm', (Ioc_ae_eq_Icc : Ioc (0 : ℝ) T =ᵐ[volume] Icc 0 T)] with s hs he hI
  have hpj : (proj s : ℝ) = s := by rw [show proj s = ⟨s, hI⟩ from projIcc_of_mem hT.le hI]
  have hh := hs (he.mpr hI)
  change ∀ u, (∫ v, -P (proj s) (F (γ (proj s)) v) ∂ρ.kernel (proj s)) ≤
    -P (proj s) (F (γ (proj s)) u) at hh
  rwa [hpj] at hh

end OptimalControl

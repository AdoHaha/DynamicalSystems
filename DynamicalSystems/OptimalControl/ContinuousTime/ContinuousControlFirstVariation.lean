/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.Calculus.ContinuousMapReadout
public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory.FirstVariation

/-!
# First variations for nonlinear dynamics with continuous controls

Pointwise field differentiation acts between continuous profile spaces in the
supremum norm. The path primitive is a bounded linear map. The Volterra inverse
therefore solves the actual nonlinear state equation locally and differentiates
its solution with respect to the whole control profile.
-/

@[expose] public noncomputable section

open DynamicalSystems MeasureTheory Set Filter
open scoped Topology Interval

namespace OptimalControl

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A continuous control field with a jointly continuous derivative in control and state. -/
structure SmoothControlDynamics (T : ℝ) (E V : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : Icc (0 : ℝ) T × (V × E) → E
  field_continuous : Continuous field
  derivative : Icc (0 : ℝ) T × (V × E) → (V × E) →L[ℝ] E
  derivative_continuous : Continuous derivative
  hasFDerivAt_field : ∀ t q, HasFDerivAt (fun z ↦ field (t, z)) (derivative (t, q)) q

namespace SmoothControlDynamics

variable {T : ℝ} (D : SmoothControlDynamics T E V)

/-- Actual integral dynamics for a continuous control and state profile. -/
def IsTrajectory (hT : 0 ≤ T) (x₀ : E) (u : C(Icc (0 : ℝ) T, V))
    (γ : C(Icc (0 : ℝ) T, E)) : Prop :=
  IsCaratheodorySolutionOn (fun t ↦ γ (projIcc 0 T hT t))
    (fun t x ↦ D.field (projIcc 0 T hT t, u (projIcc 0 T hT t), x)) 0 x₀ (Icc 0 T)

/-- The state Jacobian along the reference trajectory. -/
def stateCoefficient (u : C(Icc (0 : ℝ) T, V)) (γ : C(Icc (0 : ℝ) T, E)) :
    C(Icc (0 : ℝ) T, E →L[ℝ] E) :=
  ⟨fun t ↦ (D.derivative (t, u t, γ t)).comp (ContinuousLinearMap.inr ℝ V E),
    (D.derivative_continuous.comp
      (continuous_id.prodMk (u.continuous.prodMk γ.continuous))).clm_comp continuous_const⟩

/-- The control Jacobian along the reference trajectory. -/
def controlCoefficient (u : C(Icc (0 : ℝ) T, V)) (γ : C(Icc (0 : ℝ) T, E)) :
    C(Icc (0 : ℝ) T, V →L[ℝ] E) :=
  ⟨fun t ↦ (D.derivative (t, u t, γ t)).comp (ContinuousLinearMap.inl ℝ V E),
    (D.derivative_continuous.comp
      (continuous_id.prodMk (u.continuous.prodMk γ.continuous))).clm_comp continuous_const⟩

/-- The actual fixed-initial variation equation for a control direction. -/
def IsVariation (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, V)) (γ : C(Icc (0 : ℝ) T, E))
    (d : C(Icc (0 : ℝ) T, V)) (v : C(Icc (0 : ℝ) T, E)) : Prop :=
  ∀ t : Icc (0 : ℝ) T, v t = ∫ s in 0..(t : ℝ),
    (D.stateCoefficient u γ (projIcc 0 T hT s)) (v (projIcc 0 T hT s)) +
      (D.controlCoefficient u γ (projIcc 0 T hT s)) (d (projIcc 0 T hT s))

omit [CompleteSpace E] [CompleteSpace V] in
private def prodProfile (T : ℝ) (hT : 0 ≤ T) :
    (C(Icc (0 : ℝ) T, V) × C(Icc (0 : ℝ) T, E)) →L[ℝ] C(Icc (0 : ℝ) T, V × E) := by
  let LP : (C(Icc (0 : ℝ) T, V) × C(Icc (0 : ℝ) T, E)) →ₗ[ℝ] C(Icc (0 : ℝ) T, V × E) :=
    { toFun := fun p ↦ ⟨fun t ↦ (p.1 t, p.2 t), p.1.continuous.prodMk p.2.continuous⟩
      map_add' := fun p q ↦ by ext t <;> rfl
      map_smul' := fun r p ↦ by ext t <;> rfl }
  have : Nonempty (Icc (0 : ℝ) T) := (nonempty_Icc.mpr hT).to_subtype
  refine LP.mkContinuous 1 fun p ↦ ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le_of_nonempty (LP p)).2
  intro t
  change ‖(p.1 t, p.2 t)‖ ≤ ‖p‖
  exact max_le_max (ContinuousMap.norm_coe_le_norm p.1 t) (ContinuousMap.norm_coe_le_norm p.2 t)

omit [CompleteSpace E] [CompleteSpace V] in
private theorem prodProfile_apply (hT : 0 ≤ T)
    (p : C(Icc (0 : ℝ) T, V) × C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    prodProfile T hT p t = (p.1 t, p.2 t) := rfl

omit [CompleteSpace V] in
private def pathIntegral (hT : 0 ≤ T) : C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (linearizedVolterra hT (fun _ : ℝ ↦ ContinuousLinearMap.snd ℝ E E)
    (continuous_const.intervalIntegrable _ _)).comp (ContinuousLinearMap.inr ℝ E _)

omit [CompleteSpace E] [CompleteSpace V] in
private theorem pathIntegral_apply (hT : 0 ≤ T) (v : C(Icc (0 : ℝ) T, E))
    (t : Icc (0 : ℝ) T) : pathIntegral hT v t = ∫ s in 0..(t : ℝ), v (projIcc 0 T hT s) := by
  simp [pathIntegral, evalParameterPath_apply]

/-- Nearby continuous controls have actual trajectories. The solution map is
strictly differentiable in the supremum norm, and its derivative satisfies the
linearized integral dynamics. -/
theorem exists_solution_firstVariation (hT : 0 ≤ T) (x₀ : E)
    (u : C(Icc (0 : ℝ) T, V)) (γ : C(Icc (0 : ℝ) T, E)) (hγ : D.IsTrajectory hT x₀ u γ) :
    ∃ (solve : C(Icc (0 : ℝ) T, V) → C(Icc (0 : ℝ) T, E))
      (variation : C(Icc (0 : ℝ) T, V) →L[ℝ] C(Icc (0 : ℝ) T, E)),
      solve u = γ ∧ HasStrictFDerivAt solve variation u ∧
      (∀ᶠ z in 𝓝 u, D.IsTrajectory hT x₀ z (solve z)) ∧
      ∀ d, D.IsVariation hT u γ d (variation d) := by
  let U := C(Icc (0 : ℝ) T, V)
  let X := C(Icc (0 : ℝ) T, E)
  let idTime : C(Icc (0 : ℝ) T, Icc (0 : ℝ) T) := ContinuousMap.id _
  let K := pathIntegral (E := E) hT
  let R := pathReadout idTime D.field D.field_continuous
  let J := pathReadoutDerivative idTime D.derivative D.derivative_continuous
    (prodProfile T hT (u, γ))
  let vol : U × X → X := K ∘ R ∘ prodProfile T hT
  let vol' : U × X →L[ℝ] X := K.comp (J.comp (prodProfile T hT))
  have hRD : HasStrictFDerivAt R J (prodProfile T hT (u, γ)) :=
    hasStrictFDerivAt_pathReadout idTime D.field D.derivative D.field_continuous
      D.derivative_continuous D.hasFDerivAt_field _
  have hp : HasStrictFDerivAt (prodProfile (E := E) (V := V) T hT)
      (prodProfile T hT) (u, γ) := (prodProfile (E := E) (V := V) T hT).hasStrictFDerivAt
  have hvol : HasStrictFDerivAt vol vol' (u, γ) :=
    K.hasStrictFDerivAt.comp (u, γ) (hRD.comp (u, γ) hp)
  have vol_apply (p : U × X) (t : Icc (0 : ℝ) T) :
      vol p t = ∫ s in 0..(t : ℝ), D.field (projIcc 0 T hT s, p.1 (projIcc 0 T hT s),
        p.2 (projIcc 0 T hT s)) := by
    change K (R (prodProfile T hT p)) t = _
    simp [K, pathIntegral_apply, R, pathReadout_apply, idTime, prodProfile_apply]
  let A (t : ℝ) := D.stateCoefficient u γ (projIcc 0 T hT t)
  let B (t : ℝ) := D.controlCoefficient u γ (projIcc 0 T hT t)
  have vol'_apply (p : U × X) (t : Icc (0 : ℝ) T) :
      vol' p t = ∫ s in 0..(t : ℝ),
        A s (p.2 (projIcc 0 T hT s)) + B s (p.1 (projIcc 0 T hT s)) := by
    change K (J (prodProfile T hT p)) t = _
    rw [pathIntegral_apply]
    congr 1
    funext s
    simp only [J, pathReadoutDerivative_apply, idTime, ContinuousMap.id_apply, prodProfile_apply]
    rw [show (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s)) =
      (0, p.2 (projIcc 0 T hT s)) + (p.1 (projIcc 0 T hT s), 0) by simp, map_add]
    rfl
  let L : (U × X) →L[ℝ] X := ContinuousLinearMap.snd ℝ U X - vol'
  let F (p : U × X) : X := p.2 - (ContinuousMap.const _ x₀) - vol p
  have hF : HasStrictFDerivAt F L (u, γ) :=
    (hasStrictFDerivAt_snd.sub (hasStrictFDerivAt_const _ _)).sub hvol |>.congr_fderiv (by simp [L])
  let Dstate (t : ℝ) := (A t).comp (ContinuousLinearMap.snd ℝ E E)
  have hDstate : Continuous Dstate :=
    ((D.stateCoefficient u γ).continuous.comp continuous_projIcc).clm_comp continuous_const
  let Lstate := linearizedVolterra hT Dstate (hDstate.intervalIntegrable _ _)
  have hL : L.comp (ContinuousLinearMap.inr ℝ U X) =
      (ContinuousLinearMap.id ℝ X - Lstate.comp (ContinuousLinearMap.inr ℝ E X)) := by
    apply ContinuousLinearMap.ext
    intro v
    ext t
    change v t - vol' (0, v) t = v t - Lstate (0, v) t
    rw [sub_right_inj, vol'_apply]
    change (∫ s in 0..(t : ℝ), A s (v (projIcc 0 T hT s)) + B s ((0 : U) (projIcc 0 T hT s))) =
      (linearizedVolterra hT Dstate (hDstate.intervalIntegrable _ _) (0, v)) t
    rw [linearizedVolterra_apply]
    simp only [evalParameterPath_apply, Dstate, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd']
    congr 1
    funext s
    rw [ContinuousMap.zero_apply, map_zero, add_zero]
  have hinv := hL ▸
    isInvertible_id_sub_linearizedVolterra hT Dstate (hDstate.intervalIntegrable _ _)
  let S := hF.implicitFunctionOfProdDomain hinv
  let η := -((L.comp (ContinuousLinearMap.inr ℝ U X)).inverse.comp
    (L.comp (ContinuousLinearMap.inl ℝ U X)))
  have hEq (q : U × X) : F q = 0 ↔ D.IsTrajectory hT x₀ q.1 q.2 := by
    constructor
    · intro hz t ht
      have he := congrArg (fun y : X ↦ y ⟨t, ht⟩) hz
      change q.2 ⟨t, ht⟩ - x₀ - vol q ⟨t, ht⟩ = (0 : X) ⟨t, ht⟩ at he
      rw [ContinuousMap.zero_apply] at he
      rw [vol_apply, sub_eq_zero] at he
      change q.2 (projIcc 0 T hT t) = x₀ + ∫ s in 0..t,
        D.field (projIcc 0 T hT s, q.1 (projIcc 0 T hT s), q.2 (projIcc 0 T hT s))
      rw [projIcc_of_mem hT ht]
      exact sub_eq_iff_eq_add'.mp he
    · intro h
      ext t
      change q.2 t - x₀ - vol q t = (0 : X) t
      rw [ContinuousMap.zero_apply, vol_apply, sub_eq_zero]
      have he := h t t.property
      change q.2 (projIcc 0 T hT t) = x₀ + ∫ s in 0..(t : ℝ),
        D.field (projIcc 0 T hT s, q.1 (projIcc 0 T hT s), q.2 (projIcc 0 T hT s)) at he
      rw [projIcc_of_mem hT t.property] at he
      exact sub_eq_iff_eq_add'.mpr he
  have hzero : F (u, γ) = 0 := (hEq _).2 hγ
  refine ⟨S, η, (hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl,
    hF.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv, ?_, ?_⟩
  · filter_upwards [hF.eventually_apply_implicitFunctionOfProdDomain hinv] with z hz
    exact (hEq _).1 (hz.trans hzero)
  · intro d t
    have hkin : (L.comp (ContinuousLinearMap.inr ℝ U X)) (η d) =
        -(L.comp (ContinuousLinearMap.inl ℝ U X)) d := by
      change (L.comp (ContinuousLinearMap.inr ℝ U X))
        (-((L.comp (ContinuousLinearMap.inr ℝ U X)).inverse
          ((L.comp (ContinuousLinearMap.inl ℝ U X)) d))) = _
      rw [map_neg, hinv.self_apply_inverse]
    have hz : L (d, η d) = 0 := by
      rw [show (d, η d) = (d, 0) + (0, η d) by simp, map_add]
      change (L.comp (ContinuousLinearMap.inl ℝ U X)) d +
        (L.comp (ContinuousLinearMap.inr ℝ U X)) (η d) = 0
      rw [hkin, add_neg_cancel]
    have he := congrArg (fun x : X ↦ x t) hz
    change η d t - vol' (d, η d) t = 0 at he
    rw [sub_eq_zero, vol'_apply] at he
    exact he

end SmoothControlDynamics

end OptimalControl

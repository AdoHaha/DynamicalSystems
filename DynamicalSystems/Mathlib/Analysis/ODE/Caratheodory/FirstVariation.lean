/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory.WeightedPicard
public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory.IntegralDifferentiation
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# First variations of Carathéodory integral equations

The linearized Volterra equation is solvable for every continuous forcing.
The product implicit-function theorem then produces actual nearby arcs and
identifies their derivative with the linearized initial-value equation.
-/

public section

open Set Filter MeasureTheory Function
open scoped Interval Topology ContDiff

namespace DynamicalSystems

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {a b : ℝ}

omit [CompleteSpace Z] in
/-- Identity minus the state part of a Volterra integral with an integrable
coefficient is invertible on the entire continuous-path space. -/
theorem isInvertible_id_sub_linearizedVolterra (hab : a ≤ b)
    (A : ℝ → (Z × E) →L[ℝ] E) (hA : IntervalIntegrable A volume a b) :
    (ContinuousLinearMap.id ℝ C(Icc a b, E) -
      (linearizedVolterra hab A hA).comp
        (ContinuousLinearMap.inr ℝ Z C(Icc a b, E))).IsInvertible := by
  let X := C(Icc a b, E)
  let proj := projIcc a b hab
  let B := linearizedVolterra hab A hA
  let D : X →L[ℝ] X := .id ℝ X - B.comp (.inr ℝ Z X)
  have hBij : Function.Bijective D := by
    refine (Function.bijective_iff_existsUnique D).2 fun v ↦ ?_
    let F (s : ℝ) (x : E) := A s ((0 : Z), x + v (proj s))
    have hi (γ : X) :
        IntervalIntegrable (fun s ↦ F s (γ (proj s))) volume a b := by
      have hc : Continuous (fun s ↦ γ (proj s) + v (proj s)) :=
        (γ.continuous.comp continuous_projIcc).add (v.continuous.comp continuous_projIcc)
      have hcv : Continuous (fun s ↦ ((0 : Z), γ (proj s) + v (proj s))) :=
        continuous_const.prodMk hc
      have hb : IntervalIntegrable (fun s ↦ ‖A s‖ * ‖((0 : Z), γ (proj s) + v (proj s))‖)
          volume a b := hA.norm.mul_continuousOn hcv.norm.continuousOn
      exact hb.mono_fun'
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := E)).continuous.comp_aestronglyMeasurable₂
          hA.def'.aestronglyMeasurable hcv.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ (A s).le_opNorm _)
    have hLip : ∀ s x y, ‖F s x - F s y‖ ≤ ‖A s‖ * ‖x - y‖ := by
      intro s x y
      simp only [F, ← map_sub, Prod.mk_sub_mk, zero_sub, add_sub_add_right_eq_sub]
      exact ((A s).le_opNorm _).trans_eq (by simp [Prod.norm_def])
    obtain ⟨γ, hγ, huniq⟩ := exists_unique_caratheodory_solution_on_Icc
      F (fun s ↦ ‖A s‖) hab 0 hi hA.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hLip)
    have hcancel (x y v : E) : x + v - y = v ↔ x = y := by
      rw [show x + v - y = x - y + v by abel, add_eq_right, sub_eq_zero]
    have hiff (x : X) : IsCaratheodorySolutionOn (fun s ↦ x (proj s)) F a 0 (Icc a b) ↔
        D (x + v) = v := by
      constructor
      · intro hx
        ext t
        have h := hx t t.property
        change x (proj t) = 0 + ∫ s in a..(t : ℝ), F s (x (proj s)) at h
        rw [show proj t = t from projIcc_of_mem hab t.property, zero_add] at h
        change x t + v t - B ((0 : Z), x + v) t = v t
        rw [hcancel, linearizedVolterra_apply]
        exact h
      · intro hx t ht
        have h := congrArg (fun y : X ↦ y ⟨t, ht⟩) hx
        change x ⟨t, ht⟩ + v ⟨t, ht⟩ - B ((0 : Z), x + v) ⟨t, ht⟩ = v ⟨t, ht⟩ at h
        rw [hcancel, linearizedVolterra_apply] at h
        change x (proj t) = 0 + ∫ s in a..t, F s (x (proj s))
        rw [show proj t = ⟨t, ht⟩ from projIcc_of_mem hab ht, zero_add]
        exact h
    refine ⟨γ + v, (hiff γ).1 hγ, fun y hy ↦ ?_⟩
    have hs : D ((y - v) + v) = v := by simpa only [sub_add_cancel] using hy
    have he := huniq (y - v) ((hiff _).2 hs)
    simpa only [sub_add_cancel] using congrArg (fun y : X ↦ y + v) he
  refine ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hBij.1)
    (LinearMap.range_eq_top.mpr hBij.2), ?_⟩
  exact ContinuousLinearEquiv.coe_ofBijective _ _ _

private noncomputable def constArcCLM (a b : ℝ) : E →L[ℝ] C(Icc a b, E) :=
  ({ toFun := ContinuousMap.const (Icc a b)
     map_add' := fun _ _ ↦ by ext; rfl
     map_smul' := fun _ _ ↦ by ext; rfl } : E →ₗ[ℝ] C(Icc a b, E)).mkContinuous 1
    (fun x ↦ by
      simp only [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ ↦ le_rfl)

omit [CompleteSpace E] in
private theorem constArcCLM_apply (x : E) (t : Icc a b) : constArcCLM a b x t = x := rfl

/-- A strictly differentiable Volterra map induces an actual local solution
family. Its derivative solves the linearized equation with the derivative
of the initial state as initial datum. If the Volterra map and the initial
state are C¹ near the reference, so is the solution family. -/
theorem exists_caratheodorySolution_firstVariation (hab : a ≤ b)
    (f : ℝ → Z × E → E)
    (hi : ∀ q : Z × C(Icc a b, E),
      IntervalIntegrable (fun s ↦ f s (evalParameterPath hab s q)) volume a b)
    (z₀ : Z) (γ₀ : C(Icc a b, E)) (A : ℝ → (Z × E) →L[ℝ] E)
    (hA : IntervalIntegrable A volume a b)
    (initial : Z → E) (initial' : Z →L[ℝ] E)
    (hinit : HasStrictFDerivAt initial initial' z₀)
    (hVolterra : HasStrictFDerivAt (nonlinearVolterra hab f hi)
      (linearizedVolterra hab A hA) (z₀, γ₀))
    (href : IsCaratheodorySolutionOn (fun t ↦ γ₀ (projIcc a b hab t))
      (fun t x ↦ f t (z₀, x)) a (initial z₀) (Icc a b)) :
    ∃ (solve : Z → C(Icc a b, E)) (variation : Z →L[ℝ] C(Icc a b, E)),
      solve z₀ = γ₀ ∧ HasStrictFDerivAt solve variation z₀ ∧
        (ContDiffAt ℝ 1 initial z₀ → ContDiffAt ℝ 1 (nonlinearVolterra hab f hi) (z₀, γ₀) →
          ContDiffAt ℝ 1 solve z₀) ∧
        (∀ᶠ z in 𝓝 z₀, IsCaratheodorySolutionOn (fun t ↦ solve z (projIcc a b hab t))
          (fun t x ↦ f t (z, x)) a (initial z) (Icc a b)) ∧
        ∀ v (t : Icc a b), variation v t = initial' v +
          ∫ s in a..(t : ℝ), A s (v, variation v (projIcc a b hab s)) := by
  let X := C(Icc a b, E)
  let G := nonlinearVolterra hab f hi
  let B := linearizedVolterra hab A hA
  let C₀ : E →L[ℝ] X := constArcCLM a b
  let F (q : Z × X) : X := q.2 - C₀ (initial q.1) - G q
  let J : (Z × X) →L[ℝ] X :=
    .snd ℝ Z X - C₀.comp (initial'.comp (.fst ℝ Z X)) - B
  have hF : HasStrictFDerivAt F J (z₀, γ₀) := by
    exact (hasStrictFDerivAt_snd.sub
      (C₀.hasStrictFDerivAt.comp _ (hinit.comp _ hasStrictFDerivAt_fst))).sub hVolterra
  have hright : J.comp (.inr ℝ Z X) = .id ℝ X - B.comp (.inr ℝ Z X) := by
    ext x t
    simp [J]
  have hinv : (J.comp (.inr ℝ Z X)).IsInvertible :=
    hright ▸ isInvertible_id_sub_linearizedVolterra hab A hA
  let solve := hF.implicitFunctionOfProdDomain hinv
  let V : Z →L[ℝ] X := -(J.comp (.inr ℝ Z X)).inverse.comp (J.comp (.inl ℝ Z X))
  have hFzero (q : Z × X) :
      F q = 0 ↔ IsCaratheodorySolutionOn (fun t ↦ q.2 (projIcc a b hab t))
        (fun t x ↦ f t (q.1, x)) a (initial q.1) (Icc a b) := by
    have hval (t : Icc a b) : F q t = q.2 t - initial q.1 - G q t := by
      change ((q.2 : C(Icc a b, E)) - constArcCLM a b (initial q.1) - G q) t = _
      rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, constArcCLM_apply]
    have hg (t : Icc a b) : G q t =
        ∫ s in a..(t : ℝ), f s (q.1, q.2 (projIcc a b hab s)) := by
      simp only [G, nonlinearVolterra_apply, evalParameterPath_apply]
    constructor
    · intro h t ht
      have he := congrArg (fun y : X ↦ y ⟨t, ht⟩) h
      rw [hval, hg, ContinuousMap.zero_apply, sub_eq_zero] at he
      change q.2 (projIcc a b hab t) = initial q.1 + ∫ s in a..t,
        f s (q.1, q.2 (projIcc a b hab s))
      rw [projIcc_of_mem hab ht]
      exact sub_eq_iff_eq_add'.mp he
    · intro h
      ext t
      have he := h t t.property
      change q.2 (projIcc a b hab t) = initial q.1 + ∫ s in a..(t : ℝ),
        f s (q.1, q.2 (projIcc a b hab s)) at he
      rw [projIcc_of_mem hab t.property] at he
      rw [hval, hg, ContinuousMap.zero_apply, sub_eq_zero]
      exact sub_eq_iff_eq_add'.2 he
  have hrefzero : F (z₀, γ₀) = 0 := (hFzero _).2 href
  have hsolve0 : solve z₀ = γ₀ :=
    (hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  refine ⟨solve, V, hsolve0, hF.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv,
    ?_, ?_, ?_⟩
  · intro hInitCD hGCD
    have hFCD : ContDiffAt ℝ 1 F (z₀, γ₀) :=
      (contDiffAt_snd.sub (C₀.contDiff.contDiffAt.comp _
        (hInitCD.comp _ contDiffAt_fst))).sub hGCD
    have hJ : fderiv ℝ F (z₀, γ₀) = J := hF.hasFDerivAt.fderiv
    have hinv' : (fderiv ℝ F (z₀, γ₀) ∘L .inr ℝ Z X).IsInvertible := hJ ▸ hinv
    have he : hFCD.implicitFunction one_ne_zero hinv' = solve := by
      have hAux {J' : (Z × X) →L[ℝ] X} (hJJ : J' = J)
          (hD : HasStrictFDerivAt F J' (z₀, γ₀))
          (hIv : (J'.comp (.inr ℝ Z X)).IsInvertible) :
          hD.implicitFunctionOfProdDomain hIv = solve := by
        subst J'
        rfl
      rw [ContDiffAt.implicitFunction_def]
      exact hAux hJ (hFCD.hasStrictFDerivAt one_ne_zero) hinv'
    rw [← he]
    exact hFCD.contDiffAt_implicitFunction one_ne_zero hinv'
  · filter_upwards [hF.eventually_apply_implicitFunctionOfProdDomain hinv] with z hz
    exact (hFzero _).1 (hz.trans hrefzero)
  · intro v t
    have hkin : (J.comp (.inr ℝ Z X)) (V v) = -(J.comp (.inl ℝ Z X)) v := by
      change (J.comp (.inr ℝ Z X)) (-(J.comp (.inr ℝ Z X)).inverse
        ((J.comp (.inl ℝ Z X)) v)) = _
      rw [map_neg, hinv.self_apply_inverse]
    have hJ : J (v, V v) = 0 := by
      rw [show (v, V v) = (v, 0) + (0, V v) by simp, map_add]
      change (J.comp (.inl ℝ Z X)) v + (J.comp (.inr ℝ Z X)) (V v) = 0
      rw [hkin, add_neg_cancel]
    have he := congrArg (fun x : X ↦ x t) hJ
    change V v t - initial' v - B (v, V v) t = 0 at he
    rw [sub_eq_zero, linearizedVolterra_apply] at he
    simp only [evalParameterPath_apply] at he
    exact sub_eq_iff_eq_add'.1 he

end DynamicalSystems

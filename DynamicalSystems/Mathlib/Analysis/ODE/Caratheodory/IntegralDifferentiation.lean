/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory.Picard
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strict differentiation of Carathéodory integral maps

Differentiating a primitive with a varying continuous path needs a remainder
bound in uniform norm. Domination by an integrable time envelope gives that
bound from pointwise strict derivatives of the spatial and parameter fields.
-/

public section

open Set Filter MeasureTheory Asymptotics
open scoped Interval Topology

namespace DynamicalSystems

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {a b : ℝ}

private noncomputable def integralArc (hab : a ≤ b) (f : ℝ → E)
    (hf : IntervalIntegrable f volume a b) : C(Icc a b, E) :=
  caratheodoryPicardCM (fun s _ ↦ f s) a b hab a (left_mem_Icc.mpr hab) 0 (fun _ ↦ hf) 0

@[simp] private theorem integralArc_apply (hab : a ≤ b) (f : ℝ → E)
    (hf : IntervalIntegrable f volume a b) (t : Icc a b) :
    integralArc hab f hf t = ∫ s in a..(t : ℝ), f s := by
  simp [integralArc]

/-- Joint evaluation of a parameter and a continuous path at a clamped time. -/
@[expose] noncomputable def evalParameterPath (hab : a ≤ b) (s : ℝ) :
    (Z × C(Icc a b, E)) →L[ℝ] (Z × E) :=
  (ContinuousLinearMap.fst ℝ Z _).prod
    ((ContinuousMap.evalCLM ℝ (projIcc a b hab s)).comp (ContinuousLinearMap.snd ℝ Z _))

@[simp] theorem evalParameterPath_apply (hab : a ≤ b) (s : ℝ)
    (q : Z × C(Icc a b, E)) : evalParameterPath hab s q =
      (q.1, q.2 (projIcc a b hab s)) := rfl

theorem norm_evalParameterPath_le (hab : a ≤ b) (s : ℝ)
    (q : Z × C(Icc a b, E)) : ‖evalParameterPath hab s q‖ ≤ ‖q‖ := by
  simp only [evalParameterPath_apply, Prod.norm_def]
  exact max_le_max le_rfl (ContinuousMap.norm_coe_le_norm q.2 _)

private theorem intervalIntegrable_apply_evalParameterPath (hab : a ≤ b)
    {A : ℝ → (Z × E) →L[ℝ] E} (hA : IntervalIntegrable A volume a b)
    (q : Z × C(Icc a b, E)) :
    IntervalIntegrable (fun s ↦ A s (evalParameterPath hab s q)) volume a b := by
  have hc : Continuous fun s ↦ evalParameterPath hab s q :=
    continuous_const.prodMk (q.2.continuous.comp continuous_projIcc)
  refine (hA.norm.mul_const ‖q‖).mono_fun' ?_
    (Eventually.of_forall fun s ↦ ((A s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_evalParameterPath_le hab s q) (norm_nonneg _)))
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (F := E)).continuous.comp_aestronglyMeasurable₂
    hA.def'.aestronglyMeasurable hc.aestronglyMeasurable

variable [CompleteSpace E]

/-- Linearized Volterra integral on a parameter and a perturbation arc. -/
noncomputable def linearizedVolterra (hab : a ≤ b)
    (A : ℝ → (Z × E) →L[ℝ] E) (hA : IntervalIntegrable A volume a b) :
    (Z × C(Icc a b, E)) →L[ℝ] C(Icc a b, E) := by
  let field (q : Z × C(Icc a b, E)) (s : ℝ) := A s (evalParameterPath hab s q)
  have hi (q : Z × C(Icc a b, E)) := intervalIntegrable_apply_evalParameterPath hab hA q
  let linear : (Z × C(Icc a b, E)) →ₗ[ℝ] C(Icc a b, E) :=
    { toFun := fun q ↦ integralArc hab (field q) (hi q)
      map_add' := fun p q ↦ by
        ext t
        have ha : a ∈ uIcc a b := left_mem_uIcc
        have ht : (t : ℝ) ∈ uIcc a b := by simpa only [uIcc_of_le hab] using t.property
        simp only [integralArc_apply, ContinuousMap.add_apply, field, map_add]
        exact intervalIntegral.integral_add ((hi p).subinterval ha ht) ((hi q).subinterval ha ht)
      map_smul' := fun c q ↦ by
        ext t
        simp only [integralArc_apply, ContinuousMap.smul_apply, field, map_smul, RingHom.id_apply]
        exact intervalIntegral.integral_smul c _ }
  refine linear.mkContinuous (∫ s in a..b, ‖A s‖) fun q ↦ ?_
  have hnonempty : Nonempty (Icc a b) := (nonempty_Icc.mpr hab).to_subtype
  apply (ContinuousMap.norm_le_of_nonempty _).2
  intro t
  change ‖integralArc hab (field q) (hi q) t‖ ≤ _
  rw [integralArc_apply]
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have ht : (t : ℝ) ∈ uIcc a b := by simpa only [uIcc_of_le hab] using t.property
  refine (intervalIntegral.norm_integral_le_of_norm_le t.property.1
    (Eventually.of_forall fun s _ ↦ ((A s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_evalParameterPath_le hab s q) (norm_nonneg _)))
    ((hA.norm.mul_const ‖q‖).subinterval ha ht)).trans ?_
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_interval le_rfl
    t.property.1 t.property.2 (Eventually.of_forall fun _ ↦ norm_nonneg _) hA.norm) (norm_nonneg _)

omit [CompleteSpace E] in
@[simp] theorem linearizedVolterra_apply (hab : a ≤ b)
    (A : ℝ → (Z × E) →L[ℝ] E) (hA : IntervalIntegrable A volume a b)
    (q : Z × C(Icc a b, E)) (t : Icc a b) :
    linearizedVolterra hab A hA q t = ∫ s in a..(t : ℝ), A s (evalParameterPath hab s q) :=
  integralArc_apply hab _ (intervalIntegrable_apply_evalParameterPath hab hA q) t

/-- The non-linear Volterra integral in continuous-path form. -/
noncomputable def nonlinearVolterra (hab : a ≤ b) (f : ℝ → Z × E → E)
    (hi : ∀ q : Z × C(Icc a b, E),
      IntervalIntegrable (fun s ↦ f s (evalParameterPath hab s q)) volume a b)
    (q : Z × C(Icc a b, E)) : C(Icc a b, E) :=
  integralArc hab (fun s ↦ f s (evalParameterPath hab s q)) (hi q)

omit [CompleteSpace E] in
@[simp] theorem nonlinearVolterra_apply (hab : a ≤ b) (f : ℝ → Z × E → E)
    (hi : ∀ q : Z × C(Icc a b, E),
      IntervalIntegrable (fun s ↦ f s (evalParameterPath hab s q)) volume a b)
    (q : Z × C(Icc a b, E)) (t : Icc a b) :
    nonlinearVolterra hab f hi q t = ∫ s in a..(t : ℝ), f s (evalParameterPath hab s q) :=
  integralArc_apply hab _ _ t


omit [CompleteSpace E] in
/-- The primitive of a Carathéodory field is strictly differentiable in the
parameter and the entire continuous path. Pointwise strict derivatives and an
integrable Lipschitz bound on a neighborhood of the reference arc suffice. -/
theorem hasStrictFDerivAt_nonlinearVolterra (hab : a ≤ b) (f : ℝ → Z × E → E)
    (hi : ∀ q : Z × C(Icc a b, E),
      IntervalIntegrable (fun s ↦ f s (evalParameterPath hab s q)) volume a b)
    (q₀ : Z × C(Icc a b, E)) (A : ℝ → (Z × E) →L[ℝ] E)
    (hA : IntervalIntegrable A volume a b)
    (hder : ∀ᵐ s ∂volume.restrict (Ioc a b),
      HasStrictFDerivAt (f s) (A s) (evalParameterPath hab s q₀))
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume a b)
    (hL0 : 0 ≤ᵐ[volume.restrict (Ioc a b)] L)
    {r : ℝ} (hr : 0 < r)
    (hlip : ∀ᵐ s ∂volume.restrict (Ioc a b),
      ∀ p ∈ Metric.ball (evalParameterPath hab s q₀) r,
      ∀ q ∈ Metric.ball (evalParameterPath hab s q₀) r,
        ‖f s p - f s q‖ ≤ L s * ‖p - q‖) :
    HasStrictFDerivAt (nonlinearVolterra hab f hi) (linearizedVolterra hab A hA) q₀ := by
  let Q := Z × C(Icc a b, E)
  let μ := volume.restrict (Ioc a b)
  let ev (s : ℝ) : Q →L[ℝ] (Z × E) := evalParameterPath hab s
  let R (p : Q × Q) (s : ℝ) :=
    f s (ev s p.1) - f s (ev s p.2) - A s (ev s (p.1 - p.2))
  let D (p : Q × Q) := ‖p.1 - p.2‖
  let R' (p : Q × Q) (s : ℝ) := ‖R p s‖ / D p
  let G := nonlinearVolterra hab f hi
  let B := linearizedVolterra hab A hA
  have hRi (p : Q × Q) : IntervalIntegrable (R p) volume a b :=
    ((hi p.1).sub (hi p.2)).sub (intervalIntegrable_apply_evalParameterPath hab hA (p.1 - p.2))
  have hev (s : ℝ) (p q : Q) : dist (ev s p) (ev s q) ≤ dist p q := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_evalParameterPath_le hab s _
  have hdom : Tendsto (fun p ↦ ∫ s, R' p s ∂μ) (𝓝 (q₀, q₀)) (𝓝 0) := by
    have hzero : (∫ _ : ℝ, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ L s + ‖A s‖)
      (Eventually.of_forall fun p ↦
        ((hRi p).1.norm.mul_const (D p)⁻¹).aestronglyMeasurable.congr
          (Eventually.of_forall fun s ↦ (div_eq_mul_inv _ _).symm)) ?_ (hL.1.add hA.1.norm) ?_
    · have hp : ∀ᶠ p : Q × Q in 𝓝 (q₀, q₀),
          p.1 ∈ Metric.ball q₀ r ∧ p.2 ∈ Metric.ball q₀ r :=
        ((continuous_fst.tendsto (q₀, q₀)).eventually (Metric.ball_mem_nhds q₀ hr)).and
          ((continuous_snd.tendsto (q₀, q₀)).eventually (Metric.ball_mem_nhds q₀ hr))
      filter_upwards [hp] with p hp
      filter_upwards [hL0, hlip] with s hL0s hLs
      have hp₁ : ev s p.1 ∈ Metric.ball (ev s q₀) r :=
        (hev s p.1 q₀).trans_lt hp.1
      have hp₂ : ev s p.2 ∈ Metric.ball (ev s q₀) r :=
        (hev s p.2 q₀).trans_lt hp.2
      have hR : ‖R p s‖ ≤ (L s + ‖A s‖) * D p := by
        calc
          ‖R p s‖ ≤ ‖f s (ev s p.1) - f s (ev s p.2)‖ + ‖A s (ev s (p.1 - p.2))‖ :=
            norm_sub_le _ _
          _ ≤ L s * ‖ev s (p.1 - p.2)‖ + ‖A s‖ * ‖ev s (p.1 - p.2)‖ := by
            exact add_le_add (by simpa only [map_sub] using hLs _ hp₁ _ hp₂)
              ((A s).le_opNorm _)
          _ ≤ _ := by
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_left (norm_evalParameterPath_le hab s _)
              (add_nonneg hL0s (norm_nonneg _))
      change ‖‖R p s‖ / D p‖ ≤ _
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact div_le_of_le_mul₀ (norm_nonneg _) (add_nonneg hL0s (norm_nonneg _)) hR
    · filter_upwards [hder] with s hs
      have htev : Tendsto (fun p : Q × Q ↦ (ev s p.1, ev s p.2))
          (𝓝 (q₀, q₀)) (𝓝 (ev s q₀, ev s q₀)) :=
        (((ev s).continuous.comp continuous_fst).prodMk
          ((ev s).continuous.comp continuous_snd)).tendsto (q₀, q₀)
      have hO : (fun p : Q × Q ↦ ev s p.1 - ev s p.2) =O[𝓝 (q₀, q₀)]
          (fun p ↦ p.1 - p.2) :=
        isBigO_of_le _ fun p ↦ by
          rw [← map_sub]
          exact norm_evalParameterPath_le hab s _
      have hsmall : (fun p ↦ R p s) =o[𝓝 (q₀, q₀)] (fun p ↦ p.1 - p.2) := by
        simpa only [R, Function.comp_def, map_sub] using
          (hs.isLittleO.comp_tendsto htev).trans_isBigO hO
      exact hsmall.norm_norm.tendsto_div_nhds_zero
  have hnorm (p : Q × Q) : ‖G p.1 - G p.2 - B (p.1 - p.2)‖ ≤ ∫ s, ‖R p s‖ ∂μ := by
    have hnonempty : Nonempty (Icc a b) := (nonempty_Icc.mpr hab).to_subtype
    apply (ContinuousMap.norm_le_of_nonempty _).2
    intro t
    have ha : a ∈ uIcc a b := left_mem_uIcc
    have ht : (t : ℝ) ∈ uIcc a b := by simpa only [uIcc_of_le hab] using t.property
    have hi₁ := (hi p.1).subinterval ha ht
    have hi₂ := (hi p.2).subinterval ha ht
    have hi₃ := (intervalIntegrable_apply_evalParameterPath hab hA (p.1 - p.2)).subinterval ha ht
    simp only [ContinuousMap.sub_apply, G, B, nonlinearVolterra_apply, linearizedVolterra_apply]
    rw [← intervalIntegral.integral_sub hi₁ hi₂, ← intervalIntegral.integral_sub (hi₁.sub hi₂) hi₃]
    refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hRi p).norm
  rw [hasStrictFDerivAt_iff_isLittleO, ← isLittleO_norm_norm]
  refine (isLittleO_iff_tendsto fun p hp ↦ ?_).2 ?_
  · have heq : p.1 = p.2 := sub_eq_zero.mp (norm_eq_zero.mp hp)
    simp [heq]
  · change Tendsto (fun p : Q × Q ↦ ‖G p.1 - G p.2 - B (p.1 - p.2)‖ / D p)
      (𝓝 (q₀, q₀)) (𝓝 0)
    refine squeeze_zero (fun p ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun p ↦ ?_) hdom
    simp only [R', integral_div]
    exact div_le_div_of_nonneg_right (hnorm p) (norm_nonneg _)

omit [CompleteSpace E] in
/-- Pointwise Fréchet derivatives along the reference arc and an integrable
local Lipschitz bound give a Fréchet derivative in the uniform path norm. -/
theorem hasFDerivAt_nonlinearVolterra (hab : a ≤ b) (f : ℝ → Z × E → E)
    (hi : ∀ q : Z × C(Icc a b, E),
      IntervalIntegrable (fun s ↦ f s (evalParameterPath hab s q)) volume a b)
    (q₀ : Z × C(Icc a b, E)) (A : ℝ → (Z × E) →L[ℝ] E)
    (hA : IntervalIntegrable A volume a b)
    (hder : ∀ᵐ s ∂volume.restrict (Ioc a b),
      HasFDerivAt (f s) (A s) (evalParameterPath hab s q₀))
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume a b)
    (hL0 : 0 ≤ᵐ[volume.restrict (Ioc a b)] L)
    {r : ℝ} (hr : 0 < r)
    (hlip : ∀ᵐ s ∂volume.restrict (Ioc a b),
      ∀ p ∈ Metric.ball (evalParameterPath hab s q₀) r,
        ‖f s p - f s (evalParameterPath hab s q₀)‖ ≤ L s * ‖p - evalParameterPath hab s q₀‖) :
    HasFDerivAt (nonlinearVolterra hab f hi) (linearizedVolterra hab A hA) q₀ := by
  let Q := Z × C(Icc a b, E)
  let μ := volume.restrict (Ioc a b)
  let ev (s : ℝ) : Q →L[ℝ] (Z × E) := evalParameterPath hab s
  let R (p : Q) (s : ℝ) := f s (ev s p) - f s (ev s q₀) - A s (ev s (p - q₀))
  let D (p : Q) := ‖p - q₀‖
  let R' (p : Q) (s : ℝ) := ‖R p s‖ / D p
  let G := nonlinearVolterra hab f hi
  let B := linearizedVolterra hab A hA
  have hRi (p : Q) : IntervalIntegrable (R p) volume a b :=
    ((hi p).sub (hi q₀)).sub (intervalIntegrable_apply_evalParameterPath hab hA (p - q₀))
  have hdom : Tendsto (fun p ↦ ∫ s, R' p s ∂μ) (𝓝 q₀) (𝓝 0) := by
    have hzero : (∫ _ : ℝ, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ L s + ‖A s‖)
      (Eventually.of_forall fun p ↦
        ((hRi p).1.norm.mul_const (D p)⁻¹).aestronglyMeasurable.congr
          (Eventually.of_forall fun s ↦ (div_eq_mul_inv _ _).symm)) ?_
      (hL.1.add hA.1.norm) ?_
    · filter_upwards [Metric.ball_mem_nhds q₀ hr] with p hp
      filter_upwards [hL0, hlip] with s hL0s hLs
      have hp' : ev s p ∈ Metric.ball (ev s q₀) r := by
        apply Metric.mem_ball.mpr
        rw [dist_eq_norm, ← map_sub]
        exact (norm_evalParameterPath_le hab s _).trans_lt
          (dist_eq_norm p q₀ ▸ Metric.mem_ball.mp hp)
      have hR : ‖R p s‖ ≤ (L s + ‖A s‖) * D p := by
        calc
          ‖R p s‖ ≤ ‖f s (ev s p) - f s (ev s q₀)‖ + ‖A s (ev s (p - q₀))‖ :=
            norm_sub_le _ _
          _ ≤ L s * ‖ev s (p - q₀)‖ + ‖A s‖ * ‖ev s (p - q₀)‖ :=
            add_le_add (by simpa only [map_sub] using hLs _ hp') ((A s).le_opNorm _)
          _ ≤ _ := by
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_left (norm_evalParameterPath_le hab s _)
              (add_nonneg hL0s (norm_nonneg _))
      change ‖‖R p s‖ / D p‖ ≤ _
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact div_le_of_le_mul₀ (norm_nonneg _) (add_nonneg hL0s (norm_nonneg _)) hR
    · filter_upwards [hder] with s hs
      have hO : (fun p : Q ↦ ev s p - ev s q₀) =O[𝓝 q₀] (fun p ↦ p - q₀) :=
        isBigO_of_le _ fun p ↦ by
          rw [← map_sub]
          exact norm_evalParameterPath_le hab s _
      have hsmall : (fun p ↦ R p s) =o[𝓝 q₀] (fun p ↦ p - q₀) := by
        simpa only [R, Function.comp_def, map_sub] using
          (hs.isLittleO.comp_tendsto ((ev s).continuous.tendsto q₀)).trans_isBigO hO
      exact hsmall.norm_norm.tendsto_div_nhds_zero
  have hnorm (p : Q) : ‖G p - G q₀ - B (p - q₀)‖ ≤ ∫ s, ‖R p s‖ ∂μ := by
    have hnonempty : Nonempty (Icc a b) := (nonempty_Icc.mpr hab).to_subtype
    apply (ContinuousMap.norm_le_of_nonempty _).2
    intro t
    have ha : a ∈ uIcc a b := left_mem_uIcc
    have ht : (t : ℝ) ∈ uIcc a b := by simpa only [uIcc_of_le hab] using t.property
    have hi₁ := (hi p).subinterval ha ht
    have hi₂ := (hi q₀).subinterval ha ht
    have hi₃ := (intervalIntegrable_apply_evalParameterPath hab hA (p - q₀)).subinterval ha ht
    simp only [ContinuousMap.sub_apply, G, B, nonlinearVolterra_apply, linearizedVolterra_apply]
    rw [← intervalIntegral.integral_sub hi₁ hi₂, ← intervalIntegral.integral_sub (hi₁.sub hi₂) hi₃]
    refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hRi p).norm
  rw [hasFDerivAt_iff_isLittleO, ← isLittleO_norm_norm]
  refine (isLittleO_iff_tendsto fun p hp ↦ ?_).2 ?_
  · have heq : p = q₀ := sub_eq_zero.mp (norm_eq_zero.mp hp)
    simp [heq]
  · change Tendsto (fun p : Q ↦ ‖G p - G q₀ - B (p - q₀)‖ / D p) (𝓝 q₀) (𝓝 0)
    refine squeeze_zero (fun p ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun p ↦ ?_) hdom
    simp only [R', integral_div]
    exact div_le_div_of_nonneg_right (hnorm p) (norm_nonneg _)

end DynamicalSystems

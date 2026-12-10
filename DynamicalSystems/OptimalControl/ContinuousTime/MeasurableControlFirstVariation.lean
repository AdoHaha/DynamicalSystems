/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.ContinuousControlFirstVariation
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# First variations for nonlinear dynamics with bounded measurable controls

The controls form a Banach space under the uniform norm. Field readout is
strictly differentiable in this norm by uniform bounds on a compact set of
reference state and control values. Integrating a measurable readout gives a
continuous primitive, so the Volterra inverse yields actual nearby solutions.
-/

@[expose] public noncomputable section

open DynamicalSystems Set Filter MeasureTheory Asymptotics
open scoped ENNReal Interval Topology

namespace OptimalControl

/-- The closed submodule of bounded, strongly measurable profiles. -/
def measurableControlSubmodule (T : ℝ) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Submodule ℝ (lp (fun _ : Icc (0 : ℝ) T ↦ V) ∞) where
  carrier := {u | StronglyMeasurable (fun t ↦ u t)}
  zero_mem' := stronglyMeasurable_const
  add_mem' hu hv := StronglyMeasurable.add hu hv
  smul_mem' r _u hu := StronglyMeasurable.const_smul hu r

/-- Bounded strongly measurable control profiles, with the pointwise uniform norm. -/
abbrev MeasurableControl (T : ℝ) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ↥(measurableControlSubmodule T V)

namespace MeasurableControl

variable {T : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

instance : CoeFun (MeasurableControl T V) (fun _ ↦ Icc (0 : ℝ) T → V) :=
  ⟨fun u t ↦ u.val t⟩

/-- The pointwise representative of a bounded measurable control is strongly measurable. -/
theorem stronglyMeasurable (u : MeasurableControl T V) :
    StronglyMeasurable (fun t ↦ u t) := u.property

@[simp] theorem zero_apply (t : Icc (0 : ℝ) T) : (0 : MeasurableControl T V) t = 0 := rfl
@[simp] theorem add_apply (u v : MeasurableControl T V) (t : Icc (0 : ℝ) T) :
    (u + v) t = u t + v t := rfl
@[simp] theorem sub_apply (u v : MeasurableControl T V) (t : Icc (0 : ℝ) T) :
    (u - v) t = u t - v t := rfl
@[simp] theorem smul_apply (r : ℝ) (u : MeasurableControl T V) (t : Icc (0 : ℝ) T) :
    (r • u) t = r • u t := rfl

@[ext] theorem ext {u v : MeasurableControl T V} (h : ∀ t, u t = v t) : u = v :=
  Subtype.ext (lp.ext (funext h))

/-- Construct a control from a strongly measurable function with a common norm bound. -/
def ofFunction (u : Icc (0 : ℝ) T → V) (hu : StronglyMeasurable u)
    (hbound : ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C) : MeasurableControl T V :=
  ⟨⟨u, memℓp_infty (by
      obtain ⟨C, hC⟩ := hbound
      exact ⟨C, by rintro _ ⟨t, rfl⟩; exact hC t⟩)⟩, hu⟩

@[simp] theorem ofFunction_apply (u : Icc (0 : ℝ) T → V) (hu : StronglyMeasurable u)
    (hbound : ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C) (t : Icc (0 : ℝ) T) :
    ofFunction u hu hbound t = u t := rfl

theorem norm_apply_le (u : MeasurableControl T V) (t : Icc (0 : ℝ) T) :
    ‖u t‖ ≤ ‖u‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero u.val t

theorem norm_le_of_forall (u : MeasurableControl T V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t, ‖u t‖ ≤ C) : ‖u‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

instance [CompleteSpace V] : CompleteSpace (MeasurableControl T V) := by
  let S := measurableControlSubmodule T V
  have hclosed : IsClosed (S : Set (lp (fun _ : Icc (0 : ℝ) T ↦ V) ∞)) := by
    refine IsSeqClosed.isClosed ?_
    intro u v hu hv
    exact stronglyMeasurable_of_tendsto atTop hu
      (tendsto_pi_nhds.mpr fun t ↦ ((lp.lipschitzWith_one_eval ∞
        (E := fun _ : Icc (0 : ℝ) T ↦ V) t).continuous.tendsto v).comp hv)
  exact IsClosed.completeSpace_coe (hs := hclosed)

end MeasurableControl

namespace SmoothControlDynamics

variable {T : ℝ} {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (D : SmoothControlDynamics T E V)

/-- Actual integral dynamics for a bounded measurable control. -/
def IsMeasurableTrajectory (hT : 0 ≤ T) (x₀ : E) (u : MeasurableControl T V)
    (γ : C(Icc (0 : ℝ) T, E)) : Prop :=
  IsCaratheodorySolutionOn (fun t ↦ γ (projIcc 0 T hT t))
    (fun t x ↦ D.field (projIcc 0 T hT t, u (projIcc 0 T hT t), x)) 0 x₀ (Icc 0 T)

/-- The state Jacobian along a measurable control and continuous trajectory. -/
def measurableStateCoefficient (hT : 0 ≤ T) (u : MeasurableControl T V)
    (γ : C(Icc (0 : ℝ) T, E)) (t : ℝ) : E →L[ℝ] E :=
  let s := projIcc 0 T hT t
  (D.derivative (s, u s, γ s)).comp (ContinuousLinearMap.inr ℝ V E)

/-- The control Jacobian along a measurable control and continuous trajectory. -/
def measurableControlCoefficient (hT : 0 ≤ T) (u : MeasurableControl T V)
    (γ : C(Icc (0 : ℝ) T, E)) (t : ℝ) : V →L[ℝ] E :=
  let s := projIcc 0 T hT t
  (D.derivative (s, u s, γ s)).comp (ContinuousLinearMap.inl ℝ V E)

omit [NormedSpace ℝ E] in
private theorem stronglyMeasurable_controlPath (u : MeasurableControl T V)
    (γ : C(Icc (0 : ℝ) T, E)) :
    StronglyMeasurable (fun t : Icc (0 : ℝ) T ↦ (t, u t, γ t)) :=
  continuous_id.stronglyMeasurable.prodMk
    (u.stronglyMeasurable.prodMk γ.continuous.stronglyMeasurable)

theorem stronglyMeasurable_measurableStateCoefficient (hT : 0 ≤ T) (u : MeasurableControl T V)
    (γ : C(Icc (0 : ℝ) T, E)) : StronglyMeasurable (D.measurableStateCoefficient hT u γ) :=
  ((D.derivative_continuous.clm_comp continuous_const).comp_stronglyMeasurable
    (stronglyMeasurable_controlPath u γ)).comp_measurable continuous_projIcc.measurable

theorem stronglyMeasurable_measurableControlCoefficient (hT : 0 ≤ T) (u : MeasurableControl T V)
    (γ : C(Icc (0 : ℝ) T, E)) : StronglyMeasurable (D.measurableControlCoefficient hT u γ) :=
  ((D.derivative_continuous.clm_comp continuous_const).comp_stronglyMeasurable
    (stronglyMeasurable_controlPath u γ)).comp_measurable continuous_projIcc.measurable

private abbrev Profiles (T : ℝ) (E V : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  MeasurableControl T V × C(Icc (0 : ℝ) T, E)

private theorem norm_profile_apply_le (q : Profiles T E V) (t : Icc (0 : ℝ) T) :
    ‖(q.1 t, q.2 t)‖ ≤ ‖q‖ := max_le_max (q.1.norm_apply_le t) (q.2.norm_coe_le_norm t)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

private def boundedReadout {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Icc (0 : ℝ) T × (V × E) → W) (hF : Continuous F)
    (q : Profiles T E V) : MeasurableControl T W := by
  let eval (t : Icc (0 : ℝ) T) := (t, q.1 t, q.2 t)
  let K := (univ : Set (Icc (0 : ℝ) T)) ×ˢ Metric.closedBall (0 : V × E) ‖q‖
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  have heval (t : Icc (0 : ℝ) T) : eval t ∈ K :=
    ⟨mem_univ t, by simpa only [Metric.mem_closedBall, dist_zero_right]
      using norm_profile_apply_le q t⟩
  refine MeasurableControl.ofFunction (fun t ↦ F (eval t))
    (hF.comp_stronglyMeasurable (stronglyMeasurable_controlPath q.1 q.2)) ?_
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨M, fun t ↦ hM _ (heval t)⟩

private theorem boundedReadout_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Icc (0 : ℝ) T × (V × E) → W) (hF : Continuous F)
    (q : Profiles T E V) (t : Icc (0 : ℝ) T) :
    boundedReadout F hF q t = F (t, q.1 t, q.2 t) := rfl

private def fieldReadoutDerivative (D : SmoothControlDynamics T E V)
    (q₀ : Profiles T E V) : Profiles T E V →L[ℝ] MeasurableControl T E := by
  let A := boundedReadout D.derivative D.derivative_continuous q₀
  let B (q : Profiles T E V) (t : Icc (0 : ℝ) T) := A t (q.1 t, q.2 t)
  have hB (q : Profiles T E V) (t : Icc (0 : ℝ) T) : ‖B q t‖ ≤ ‖A‖ * ‖q‖ :=
    ((A t).le_opNorm _).trans (mul_le_mul (A.norm_apply_le t)
      (norm_profile_apply_le q t) (norm_nonneg _) (norm_nonneg _))
  let L : Profiles T E V →ₗ[ℝ] MeasurableControl T E :=
    { toFun := fun q ↦ MeasurableControl.ofFunction (B q)
        ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
          (A.stronglyMeasurable.prodMk (q.1.stronglyMeasurable.prodMk
            q.2.continuous.stronglyMeasurable))) ⟨_, hB q⟩
      map_add' := fun p q ↦ MeasurableControl.ext fun t ↦ by
        change B (p + q) t = B p t + B q t
        exact (A t).map_add (p.1 t, p.2 t) (q.1 t, q.2 t)
      map_smul' := fun c q ↦ MeasurableControl.ext fun t ↦ by
        change B (c • q) t = c • B q t
        exact (A t).map_smul c (q.1 t, q.2 t) }
  exact L.mkContinuous ‖A‖ fun q ↦ MeasurableControl.norm_le_of_forall (L q)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hB q)

private theorem fieldReadoutDerivative_apply (q₀ q : Profiles T E V) (t : Icc (0 : ℝ) T) :
    fieldReadoutDerivative D q₀ q t = D.derivative (t, q₀.1 t, q₀.2 t) (q.1 t, q.2 t) := rfl

/-- Uniform compactness of the reference values makes the pointwise field derivative
a strict Fréchet derivative in the combined control and state uniform norm. -/
private theorem hasStrictFDerivAt_fieldReadout (q₀ : Profiles T E V) :
    HasStrictFDerivAt (boundedReadout D.field D.field_continuous)
      (fieldReadoutDerivative D q₀) q₀ := by
  rw [hasStrictFDerivAt_iff_isLittleO]
  apply isLittleO_iff.2
  intro ε hε
  let K := (univ : Set (Icc (0 : ℝ) T)) ×ˢ Metric.closedBall (0 : V × E) ‖q₀‖
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  let H (z : (V × E) × (Icc (0 : ℝ) T × (V × E))) :=
    ‖D.derivative (z.2.1, z.2.2 + z.1) - D.derivative z.2‖
  have hH : Continuous H :=
    ((D.derivative_continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).add continuous_fst))).sub
      (D.derivative_continuous.comp continuous_snd)).norm
  have hloc : ∀ w ∈ K, ∀ᶠ z in 𝓝 ((0 : V × E), w), H z < ε := by
    intro w _
    have hz : H (0, w) = 0 := by simp [H]
    exact hH.continuousAt.eventually_lt continuousAt_const (by rw [hz]; exact hε)
  have huni : ∀ᶠ v : V × E in 𝓝 0, ∀ w ∈ K, H (v, w) < ε :=
    hK.eventually_forall_of_forall_eventually hloc
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 huni
  have hnear (t : Icc (0 : ℝ) T) (x : V × E)
      (hx : x ∈ Metric.ball (q₀.1 t, q₀.2 t) δ) :
      ‖D.derivative (t, x) - D.derivative (t, q₀.1 t, q₀.2 t)‖ ≤ ε := by
    have hu : (t, q₀.1 t, q₀.2 t) ∈ K := ⟨mem_univ t, by
      simpa only [Metric.mem_closedBall, dist_zero_right] using norm_profile_apply_le q₀ t⟩
    have hh : x - (q₀.1 t, q₀.2 t) ∈ Metric.ball (0 : V × E) δ := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hx
    simpa [H, add_sub_cancel] using (hδb hh _ hu).le
  have hboth : ∀ᶠ p : Profiles T E V × Profiles T E V in 𝓝 (q₀, q₀),
      p.1 ∈ Metric.ball q₀ δ ∧ p.2 ∈ Metric.ball q₀ δ :=
    ((continuous_fst.tendsto (q₀, q₀)).eventually (Metric.ball_mem_nhds q₀ hδ)).and
      ((continuous_snd.tendsto (q₀, q₀)).eventually (Metric.ball_mem_nhds q₀ hδ))
  filter_upwards [hboth] with p hp
  apply MeasurableControl.norm_le_of_forall _ (mul_nonneg hε.le (norm_nonneg _))
  intro t
  let A := D.derivative (t, q₀.1 t, q₀.2 t)
  have hb (q : Profiles T E V) (hq : q ∈ Metric.ball q₀ δ) :
      (q.1 t, q.2 t) ∈ Metric.ball (q₀.1 t, q₀.2 t) δ := by
    have h := norm_profile_apply_le (q - q₀) t
    rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
    exact h.trans_lt hq
  have hr := (convex_ball (q₀.1 t, q₀.2 t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun x ↦ D.field (t, x)) (f' := fun x ↦ D.derivative (t, x)) (φ := A)
    (fun x _ ↦ (D.hasFDerivAt_field t x).hasFDerivWithinAt) (hnear t) (hb _ hp.2) (hb _ hp.1)
  simp only [MeasurableControl.sub_apply, boundedReadout_apply, fieldReadoutDerivative_apply]
  exact hr.trans (mul_le_mul_of_nonneg_left (norm_profile_apply_le (p.1 - p.2) t) hε.le)


omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem intervalIntegrable_of_uniformBound {W : Type*} [NormedAddCommGroup W]
    (hT : 0 ≤ T) {g : ℝ → W} (hg : StronglyMeasurable g)
    {C : ℝ} (hC : ∀ t, ‖g t‖ ≤ C) : IntervalIntegrable g volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (integrable_const C).mono' hg.aestronglyMeasurable (Eventually.of_forall hC)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem intervalIntegrable_controlProfile (hT : 0 ≤ T) (v : MeasurableControl T E) :
    IntervalIntegrable (fun s ↦ v (projIcc 0 T hT s)) volume 0 T :=
  intervalIntegrable_of_uniformBound hT
    (v.stronglyMeasurable.comp_measurable continuous_projIcc.measurable)
    (fun s ↦ v.norm_apply_le (projIcc 0 T hT s))

variable [CompleteSpace E] [CompleteSpace V]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompleteSpace V] in
private def measurablePrimitive (hT : 0 ≤ T) :
    MeasurableControl T E →L[ℝ] C(Icc (0 : ℝ) T, E) := by
  let G (v : MeasurableControl T E) : C(Icc (0 : ℝ) T, E) :=
    caratheodoryPicardCM (fun s (_ : E) ↦ v (projIcc 0 T hT s)) 0 T hT 0
      (left_mem_Icc.mpr hT) 0 (fun _ ↦ intervalIntegrable_controlProfile hT v) 0
  have hG (v : MeasurableControl T E) (t : Icc (0 : ℝ) T) :
      G v t = ∫ s in 0..(t : ℝ), v (projIcc 0 T hT s) := by
    simp [G]
  let L : MeasurableControl T E →ₗ[ℝ] C(Icc (0 : ℝ) T, E) :=
    { toFun := G
      map_add' := fun u v ↦ by
        ext t
        have ht : (t : ℝ) ∈ uIcc (0 : ℝ) T := by simpa only [uIcc_of_le hT] using t.property
        simp only [hG, ContinuousMap.add_apply, MeasurableControl.add_apply]
        exact intervalIntegral.integral_add
          ((intervalIntegrable_controlProfile hT u).subinterval left_mem_uIcc ht)
          ((intervalIntegrable_controlProfile hT v).subinterval left_mem_uIcc ht)
      map_smul' := fun c u ↦ by
        ext t
        simp only [hG, ContinuousMap.smul_apply, MeasurableControl.smul_apply, RingHom.id_apply]
        exact intervalIntegral.integral_smul c _ }
  refine L.mkContinuous T fun v ↦ (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg _))).2 ?_
  intro t
  change ‖G v t‖ ≤ T * ‖v‖
  rw [hG]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s _ ↦ v.norm_apply_le (projIcc 0 T hT s))).trans ?_
  have hdist : |(t : ℝ) - 0| ≤ T := by rw [sub_zero, abs_of_nonneg t.property.1]; exact t.property.2
  rw [mul_comm ‖v‖]
  exact mul_le_mul_of_nonneg_right hdist (norm_nonneg _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompleteSpace E] [CompleteSpace V] in
private theorem measurablePrimitive_apply (hT : 0 ≤ T) (v : MeasurableControl T E)
    (t : Icc (0 : ℝ) T) :
    measurablePrimitive hT v t = ∫ s in 0..(t : ℝ), v (projIcc 0 T hT s) := by
  simp [measurablePrimitive]

/-- Nearby bounded measurable controls have actual trajectories. The solution map
is strictly differentiable in the uniform norm and satisfies the linearized
Volterra equation with the measurable state and control Jacobians. -/
theorem exists_measurableSolution_firstVariation (hT : 0 ≤ T) (x₀ : E)
    (u : MeasurableControl T V) (γ : C(Icc (0 : ℝ) T, E))
    (hγ : D.IsMeasurableTrajectory hT x₀ u γ) :
    ∃ (solve : MeasurableControl T V → C(Icc (0 : ℝ) T, E))
      (variation : MeasurableControl T V →L[ℝ] C(Icc (0 : ℝ) T, E)),
      solve u = γ ∧ HasStrictFDerivAt solve variation u ∧
      (∀ᶠ z in 𝓝 u, D.IsMeasurableTrajectory hT x₀ z (solve z)) ∧
      ∀ d (t : Icc (0 : ℝ) T), variation d t = ∫ s in 0..(t : ℝ),
        (D.measurableStateCoefficient hT u γ s) (variation d (projIcc 0 T hT s)) +
          (D.measurableControlCoefficient hT u γ s) (d (projIcc 0 T hT s)) := by
  let U := MeasurableControl T V
  let X := C(Icc (0 : ℝ) T, E)
  let K := measurablePrimitive (E := E) hT
  let R := boundedReadout D.field D.field_continuous
  let J := fieldReadoutDerivative D (u, γ)
  let vol : U × X → X := K ∘ R
  let vol' : U × X →L[ℝ] X := K.comp J
  have hvol : HasStrictFDerivAt vol vol' (u, γ) :=
    K.hasStrictFDerivAt.comp (u, γ) (hasStrictFDerivAt_fieldReadout D (u, γ))
  have vol_apply (p : U × X) (t : Icc 0 T) :
      vol p t = ∫ s in 0..(t : ℝ), D.field (projIcc 0 T hT s, p.1 (projIcc 0 T hT s),
        p.2 (projIcc 0 T hT s)) := by
    change K (R p) t = _
    simp only [K, R, measurablePrimitive_apply, boundedReadout_apply]
  let A := D.measurableStateCoefficient hT u γ
  let B := D.measurableControlCoefficient hT u γ
  have vol'_apply (p : U × X) (t : Icc 0 T) :
      vol' p t = ∫ s in 0..(t : ℝ),
        A s (p.2 (projIcc 0 T hT s)) + B s (p.1 (projIcc 0 T hT s)) := by
    change K (J p) t = _
    rw [measurablePrimitive_apply]
    congr 1
    funext s
    let r := projIcc 0 T hT s
    change fieldReadoutDerivative D (u, γ) p r = _
    rw [fieldReadoutDerivative_apply, show (p.1 r, p.2 r) =
      (0, p.2 r) + (p.1 r, 0) by simp, map_add]
    rfl
  let L : (U × X) →L[ℝ] X := ContinuousLinearMap.snd ℝ U X - vol'
  let F (p : U × X) : X := p.2 - (ContinuousMap.const _ x₀) - vol p
  have hF : HasStrictFDerivAt F L (u, γ) :=
    (hasStrictFDerivAt_snd.sub (hasStrictFDerivAt_const _ _)).sub hvol |>.congr_fderiv (by simp [L])
  let Dstate (t : ℝ) := (A t).comp (ContinuousLinearMap.snd ℝ E E)
  have hDstate : StronglyMeasurable Dstate :=
    (continuous_fst.clm_comp continuous_snd).comp_stronglyMeasurable
      ((D.stronglyMeasurable_measurableStateCoefficient hT u γ).prodMk stronglyMeasurable_const)
  let AD := boundedReadout D.derivative D.derivative_continuous (u, γ)
  have hAint : IntervalIntegrable Dstate volume 0 T := by
    apply intervalIntegrable_of_uniformBound hT hDstate
      (C := ‖AD‖ * ‖ContinuousLinearMap.inr ℝ V E‖ * ‖ContinuousLinearMap.snd ℝ E E‖)
    intro s
    apply ((A s).opNorm_comp_le (ContinuousLinearMap.snd ℝ E E)).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change ‖(AD (projIcc 0 T hT s)).comp (ContinuousLinearMap.inr ℝ V E)‖ ≤ _
    exact ((AD _).opNorm_comp_le (ContinuousLinearMap.inr ℝ V E)).trans
      (mul_le_mul_of_nonneg_right (AD.norm_apply_le _) (norm_nonneg _))
  let Lstate := linearizedVolterra hT Dstate hAint
  have hL : L.comp (ContinuousLinearMap.inr ℝ U X) =
      (ContinuousLinearMap.id ℝ X - Lstate.comp (ContinuousLinearMap.inr ℝ E X)) := by
    apply ContinuousLinearMap.ext
    intro v
    ext t
    change v t - vol' (0, v) t = v t - Lstate (0, v) t
    rw [sub_right_inj, vol'_apply, linearizedVolterra_apply]
    simp only [evalParameterPath_apply, Dstate, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', MeasurableControl.zero_apply, map_zero, add_zero]
  have hinv := hL ▸ isInvertible_id_sub_linearizedVolterra hT Dstate hAint
  let S := hF.implicitFunctionOfProdDomain hinv
  let η := -((L.comp (ContinuousLinearMap.inr ℝ U X)).inverse.comp
    (L.comp (ContinuousLinearMap.inl ℝ U X)))
  have hEq (q : U × X) : F q = 0 ↔ D.IsMeasurableTrajectory hT x₀ q.1 q.2 := by
    constructor
    · intro hz t ht
      have he := congrArg (fun y : X ↦ y ⟨t, ht⟩) hz
      change q.2 ⟨t, ht⟩ - x₀ - vol q ⟨t, ht⟩ = (0 : X) ⟨t, ht⟩ at he
      rw [ContinuousMap.zero_apply, vol_apply, sub_eq_zero] at he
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

#print axioms OptimalControl.SmoothControlDynamics.exists_measurableSolution_firstVariation

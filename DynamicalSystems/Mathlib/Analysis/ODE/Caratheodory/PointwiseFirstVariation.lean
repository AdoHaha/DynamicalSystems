/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory.FirstVariation
public import DynamicalSystems.Mathlib.Analysis.Calculus.MeasurablePartialDerivative
import DynamicalSystems.Mathlib.Analysis.ODE.IntegralGronwall
import DynamicalSystems.Mathlib.Analysis.ODE.RadialTruncation

/-!
# First variations under pointwise differentiability
-/

public section

open Set Filter MeasureTheory Function Asymptotics
open scoped Interval Topology

namespace DynamicalSystems

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {a b : ℝ}

private noncomputable def constArcCLM (a b : ℝ) : E →L[ℝ] C(Icc a b, E) :=
  ({ toFun := ContinuousMap.const (Icc a b)
     map_add' := fun _ _ ↦ by ext; rfl
     map_smul' := fun _ _ ↦ by ext; rfl } : E →ₗ[ℝ] C(Icc a b, E)).mkContinuous 1
    (fun x ↦ by
      simp only [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ ↦ le_rfl)

omit [CompleteSpace E] in
private theorem constArcCLM_apply (x : E) (t : Icc a b) : constArcCLM a b x t = x := rfl

omit [CompleteSpace E] [NormedSpace ℝ Z] [CompleteSpace Z] in
private theorem caratheodory_solution_distance (hab : a ≤ b) (f : ℝ → Z × E → E)
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume a b) (hL0 : ∀ s, 0 ≤ L s)
    {z z₀ : Z} {γ γ₀ : C(Icc a b, E)} {x x₀ : E}
    (hi : IntervalIntegrable (fun s ↦ f s (z, γ (projIcc a b hab s))) volume a b)
    (hi₀ : IntervalIntegrable (fun s ↦ f s (z₀, γ₀ (projIcc a b hab s))) volume a b)
    (hγ : IsCaratheodorySolutionOn (fun s ↦ γ (projIcc a b hab s))
      (fun s y ↦ f s (z, y)) a x (Icc a b))
    (hγ₀ : IsCaratheodorySolutionOn (fun s ↦ γ₀ (projIcc a b hab s))
      (fun s y ↦ f s (z₀, y)) a x₀ (Icc a b))
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ y,
      ‖f s (z, y) - f s (z₀, γ₀ (projIcc a b hab s))‖ ≤
        L s * ‖z - z₀‖ + L s * ‖y - γ₀ (projIcc a b hab s)‖) :
    ‖γ - γ₀‖ ≤ (‖x - x₀‖ + (∫ s in a..b, L s) * ‖z - z₀‖) *
      Real.exp (∫ s in a..b, L s) := by
  have : Nonempty (Icc a b) := (nonempty_Icc.mpr hab).to_subtype
  let π := projIcc a b hab
  let d (s : ℝ) := ‖γ (π s) - γ₀ (π s)‖
  let C := ‖x - x₀‖ + (∫ s in a..b, L s) * ‖z - z₀‖
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (mul_nonneg
    (intervalIntegral.integral_nonneg hab fun s _ ↦ hL0 s) (norm_nonneg _))
  have hd : IntervalIntegrable (fun s ↦ L s * d s) volume a b :=
    hL.mul_continuousOn (((γ.continuous.comp continuous_projIcc).sub
      (γ₀.continuous.comp continuous_projIcc)).norm.continuousOn)
  have hIntBound (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ s in a..t, ‖f s (z, γ (π s)) - f s (z₀, γ₀ (π s))‖) ≤
        (∫ s in a..b, L s) * ‖z - z₀‖ + ∫ s in a..t, L s * d s := by
    have ht' : t ∈ uIcc a b := uIcc_of_le hab ▸ ht
    have hL' := hL.subinterval left_mem_uIcc ht'
    have hd' := hd.subinterval left_mem_uIcc ht'
    have hDiff := ((hi.sub hi₀).norm).subinterval left_mem_uIcc ht'
    have hbound' : ∀ᵐ s ∂volume.restrict (Ioc a t), ∀ y,
        ‖f s (z, y) - f s (z₀, γ₀ (π s))‖ ≤ L s * ‖z - z₀‖ + L s * ‖y - γ₀ (π s)‖ :=
      ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc le_rfl ht.2)) hbound
    have hMono : (∫ s in a..t, ‖f s (z, γ (π s)) - f s (z₀, γ₀ (π s))‖) ≤
        ∫ s in a..t, L s * ‖z - z₀‖ + L s * d s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_mono_ae_restrict hDiff.1 ((hL'.mul_const _).add hd').1
        (hbound'.mono (fun s hs ↦ hs (γ (π s))))
    rw [intervalIntegral.integral_add (hL'.mul_const _) hd',
      intervalIntegral.integral_mul_const] at hMono
    refine hMono.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) le_rfl)
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall hL0) hL
  have hineq (t : ℝ) (ht : t ∈ Icc a b) : d t ≤ C + ∫ s in a..t, L s * d s := by
    have ht' : t ∈ uIcc a b := uIcc_of_le hab ▸ ht
    have hval : γ (π t) = x + ∫ s in a..t, f s (z, γ (π s)) := hγ t ht
    have hval₀ : γ₀ (π t) = x₀ + ∫ s in a..t, f s (z₀, γ₀ (π s)) := hγ₀ t ht
    change ‖γ (π t) - γ₀ (π t)‖ ≤ _
    rw [hval, hval₀, add_sub_add_comm, ← intervalIntegral.integral_sub
      (hi.subinterval left_mem_uIcc ht') (hi₀.subinterval left_mem_uIcc ht')]
    exact (norm_add_le _ _).trans ((add_le_add le_rfl
      ((intervalIntegral.norm_integral_le_integral_norm ht.1).trans (hIntBound t ht))).trans_eq
        (add_assoc _ _ _).symm)
  refine (ContinuousMap.norm_le_of_nonempty _).2 fun t ↦ ?_
  change ‖γ t - γ₀ t‖ ≤ _
  rw [← show π (t : ℝ) = t from projIcc_of_mem hab t.property]
  refine (le_mul_exp_of_le_add_intervalIntegral hab hL
    (fun s _ ↦ hL0 s) hd hineq t t.property).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
      (Eventually.of_forall hL0) hL)) hC

omit [CompleteSpace Z] in
/-- The actual solution family has a first variation at the nominal parameter
when the field is differentiable there along the nominal arc. A global state
Lipschitz envelope yields solutions and their stability. Relative to the
nominal arc, the same integrable envelope bounds the local parameter changes. -/
theorem exists_caratheodorySolution_pointwiseFirstVariation (hab : a ≤ b)
    (f : ℝ → Z × E → E)
    (hi : ∀ q : Z × C(Icc a b, E),
      IntervalIntegrable (fun s ↦ f s (evalParameterPath hab s q)) volume a b)
    (z₀ : Z) (γ₀ : C(Icc a b, E)) (A : ℝ → (Z × E) →L[ℝ] E)
    (hA : IntervalIntegrable A volume a b)
    (initial : Z → E) (initial' : Z →L[ℝ] E)
    (hinit : HasFDerivAt initial initial' z₀)
    (href : IsCaratheodorySolutionOn (fun s ↦ γ₀ (projIcc a b hab s))
      (fun s x ↦ f s (z₀, x)) a (initial z₀) (Icc a b))
    (hder : ∀ᵐ s ∂volume.restrict (Ioc a b),
      HasFDerivAt (f s) (A s) (z₀, γ₀ (projIcc a b hab s)))
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume a b) (hL0 : ∀ s, 0 ≤ L s)
    (hstate : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ z x y,
      ‖f s (z, x) - f s (z, y)‖ ≤ L s * ‖x - y‖)
    {r : ℝ} (hr : 0 < r)
    (hparameter : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ z ∈ Metric.ball z₀ r,
      ‖f s (z, γ₀ (projIcc a b hab s)) - f s (z₀, γ₀ (projIcc a b hab s))‖ ≤
        L s * ‖z - z₀‖) :
    ∃ (solve : Z → C(Icc a b, E)) (variation : Z →L[ℝ] C(Icc a b, E)),
      solve z₀ = γ₀ ∧ HasFDerivAt solve variation z₀ ∧
      (∀ z, IsCaratheodorySolutionOn (fun s ↦ solve z (projIcc a b hab s))
        (fun s x ↦ f s (z, x)) a (initial z) (Icc a b)) ∧
      ∀ v (t : Icc a b), variation v t = initial' v +
        ∫ s in a..(t : ℝ), A s (v, variation v (projIcc a b hab s)) := by
  let X := C(Icc a b, E)
  let π := projIcc a b hab
  have hsol (z : Z) : ∃! γ : X, IsCaratheodorySolutionOn (fun s ↦ γ (π s))
      (fun s x ↦ f s (z, x)) a (initial z) (Icc a b) :=
    exists_unique_caratheodory_solution_on_Icc (fun s x ↦ f s (z, x)) L hab (initial z)
      (fun γ ↦ hi (z, γ)) hL (Eventually.of_forall hL0) (hstate.mono fun _ hs ↦ hs z)
  let solve (z : Z) := (hsol z).exists.choose
  have hsolve (z : Z) : IsCaratheodorySolutionOn (fun s ↦ solve z (π s))
      (fun s x ↦ f s (z, x)) a (initial z) (Icc a b) := (hsol z).exists.choose_spec
  have hsolve₀ : solve z₀ = γ₀ := (hsol z₀).unique (hsolve z₀) href
  have hbound : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ z ∈ Metric.ball z₀ r, ∀ x,
      ‖f s (z, x) - f s (z₀, γ₀ (π s))‖ ≤
        L s * ‖z - z₀‖ + L s * ‖x - γ₀ (π s)‖ := by
    filter_upwards [hstate, hparameter] with s hst hpa z hz x
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f s (z, γ₀ (π s))) _).trans
      ((add_le_add (hst z x _) (hpa z hz)).trans_eq (add_comm _ _))
  have hstable : (fun z ↦ solve z - γ₀) =O[𝓝 z₀] (fun z ↦ z - z₀) := by
    obtain ⟨K, _, hK⟩ := hinit.isBigO_sub.exists_nonneg
    let M := ∫ s in a..b, L s
    refine (IsBigOWith.of_bound (c := (K + M) * Real.exp M) ?_).isBigO
    filter_upwards [Metric.ball_mem_nhds z₀ hr, hK.bound] with z hz hinitz
    have hd := caratheodory_solution_distance hab f hL hL0 (hi (z, solve z)) (hi (z₀, γ₀))
      (hsolve z) href (hbound.mono fun _ hs ↦ hs z hz)
    calc
      ‖solve z - γ₀‖ ≤ (‖initial z - initial z₀‖ + M * ‖z - z₀‖) * Real.exp M := hd
      _ ≤ (K * ‖z - z₀‖ + M * ‖z - z₀‖) * Real.exp M :=
        mul_le_mul_of_nonneg_right (add_le_add hinitz le_rfl) (Real.exp_pos _).le
      _ = _ := by ring
  have hderVolterra : HasFDerivAt (nonlinearVolterra hab f hi)
      (linearizedVolterra hab A hA) (z₀, γ₀) := by
    apply hasFDerivAt_nonlinearVolterra hab f hi (z₀, γ₀) A hA hder
      (hL.const_mul 2) (Eventually.of_forall fun s ↦ mul_nonneg (by norm_num) (hL0 s)) hr
    filter_upwards [hbound] with s hs p hp
    simp only [evalParameterPath_apply] at hp ⊢
    have h₁ : ‖p.1 - z₀‖ ≤ ‖p - (z₀, γ₀ (π s))‖ := norm_fst_le (p - (z₀, γ₀ (π s)))
    have h₂ : ‖p.2 - γ₀ (π s)‖ ≤ ‖p - (z₀, γ₀ (π s))‖ := norm_snd_le (p - (z₀, γ₀ (π s)))
    have hp' : p.1 ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact h₁.trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hp)
    have he := add_le_add (mul_le_mul_of_nonneg_left h₁ (hL0 s))
      (mul_le_mul_of_nonneg_left h₂ (hL0 s))
    exact (hs p.1 hp' p.2).trans (he.trans_eq (by ring))
  let G := nonlinearVolterra hab f hi
  let B := linearizedVolterra hab A hA
  let C₀ : E →L[ℝ] X := constArcCLM a b
  let F (q : Z × X) : X := q.2 - C₀ (initial q.1) - G q
  let J : (Z × X) →L[ℝ] X :=
    .snd ℝ Z X - C₀.comp (initial'.comp (.fst ℝ Z X)) - B
  have hF : HasFDerivAt F J (z₀, γ₀) :=
    (hasFDerivAt_snd.sub (C₀.hasFDerivAt.comp _ (hinit.comp _ hasFDerivAt_fst))).sub hderVolterra
  let D := J.comp (.inr ℝ Z X)
  let P := J.comp (.inl ℝ Z X)
  let V : Z →L[ℝ] X := -D.inverse.comp P
  have hD : D = .id ℝ X - B.comp (.inr ℝ Z X) := by
    ext x t
    simp [D, J]
  have hinv : D.IsInvertible := hD ▸ isInvertible_id_sub_linearizedVolterra hab A hA
  have hzero (z : Z) : F (z, solve z) = 0 := by
    ext t
    change (solve z - C₀ (initial z) - G (z, solve z)) t = 0
    rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, constArcCLM_apply,
      sub_eq_zero, sub_eq_iff_eq_add', nonlinearVolterra_apply]
    have hz := hsolve z t t.property
    change solve z (π t) = initial z + ∫ s in a..(t : ℝ), f s (z, solve z (π s)) at hz
    rw [show π (t : ℝ) = t from projIcc_of_mem hab t.property] at hz
    exact hz
  have hprod : Tendsto (fun z ↦ (z, solve z)) (𝓝 z₀) (𝓝 (z₀, γ₀)) := by
    refine tendsto_id.prodMk_nhds (tendsto_sub_nhds_zero_iff.mp ?_)
    apply hstable.trans_tendsto
    have hc : Tendsto (fun _ : Z ↦ z₀) (𝓝 z₀) (𝓝 z₀) := tendsto_const_nhds
    have hid : Tendsto (fun z : Z ↦ z) (𝓝 z₀) (𝓝 z₀) := tendsto_id
    simpa only [sub_self] using hid.sub hc
  have hstablePair : (fun z ↦ (z, solve z) - (z₀, γ₀)) =O[𝓝 z₀] (fun z ↦ z - z₀) :=
    (isBigO_refl (fun z ↦ z - z₀) _).prod_left hstable
  have herror : (fun z ↦ J ((z, solve z) - (z₀, γ₀))) =o[𝓝 z₀] (fun z ↦ z - z₀) := by
    have h := (hF.isLittleO.comp_tendsto hprod).trans_isBigO hstablePair
    have hrefzero : F (z₀, γ₀) = 0 := hsolve₀ ▸ hzero z₀
    exact h.neg_left.congr_left fun z ↦ by
      change -(F (z, solve z) - F (z₀, γ₀) - J ((z, solve z) - (z₀, γ₀))) = _
      rw [hzero, hrefzero, sub_zero, zero_sub, neg_neg]
  have hsplit (z : Z) (x : X) : J (z, x) = P z + D x := by
    rw [show (z, x) = (z, 0) + (0, x) by simp, map_add]
    rfl
  have hvar : HasFDerivAt solve V z₀ := by
    rw [hasFDerivAt_iff_isLittleO, hsolve₀]
    refine ((D.inverse.isBigO_comp _ _).trans_isLittleO herror).congr_left fun z ↦ ?_
    change D.inverse (J (z - z₀, solve z - γ₀)) = solve z - γ₀ - V (z - z₀)
    rw [hsplit, map_add, hinv.inverse_apply_self]
    simp [V]
    abel
  refine ⟨solve, V, hsolve₀, hvar, hsolve, fun v t ↦ ?_⟩
  have hkin : D (V v) = -P v := by
    change D (-(D.inverse (P v))) = _
    rw [map_neg, hinv.self_apply_inverse]
  have hJ : J (v, V v) = 0 := by rw [hsplit, hkin, add_neg_cancel]
  have he := congrArg (fun x : X ↦ x t) hJ
  change V v t - initial' v - B (v, V v) t = 0 at he
  rw [sub_eq_zero, linearizedVolterra_apply] at he
  simp only [evalParameterPath_apply] at he
  exact sub_eq_iff_eq_add'.1 he

omit [CompleteSpace Z] in
/-- Joint measurability and almost-everywhere differentiability along the
nominal solution suffice to produce the interval-integrable linearized
coefficient. The same envelope controls that coefficient and the actual
solution family's first variation. -/
theorem exists_caratheodorySolution_pointwiseFirstVariation_of_measurable
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [BorelSpace Z]
    (hab : a ≤ b) (f : ℝ → Z × E → E)
    (hf : Measurable (fun p : ℝ × (Z × E) ↦ f p.1 p.2))
    (hi : ∀ q : Z × C(Icc a b, E),
      IntervalIntegrable (fun s ↦ f s (evalParameterPath hab s q)) volume a b)
    (z₀ : Z) (γ₀ : C(Icc a b, E)) (initial : Z → E) (initial' : Z →L[ℝ] E)
    (hinit : HasFDerivAt initial initial' z₀)
    (href : IsCaratheodorySolutionOn (fun s ↦ γ₀ (projIcc a b hab s))
      (fun s x ↦ f s (z₀, x)) a (initial z₀) (Icc a b))
    (hder : ∀ᵐ s ∂volume.restrict (Ioc a b),
      DifferentiableAt ℝ (f s) (z₀, γ₀ (projIcc a b hab s)))
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume a b) (hL0 : ∀ s, 0 ≤ L s)
    (hstate : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ z x y,
      ‖f s (z, x) - f s (z, y)‖ ≤ L s * ‖x - y‖)
    {r : ℝ} (hr : 0 < r)
    (hparameter : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ z ∈ Metric.ball z₀ r,
      ‖f s (z, γ₀ (projIcc a b hab s)) - f s (z₀, γ₀ (projIcc a b hab s))‖ ≤
        L s * ‖z - z₀‖) :
    ∃ (A : ℝ → (Z × E) →L[ℝ] E) (solve : Z → C(Icc a b, E))
        (variation : Z →L[ℝ] C(Icc a b, E)),
      IntervalIntegrable A volume a b ∧
      (∀ᵐ s ∂volume.restrict (Ioc a b), HasFDerivAt (f s) (A s) (z₀, γ₀ (projIcc a b hab s))) ∧
      solve z₀ = γ₀ ∧ HasFDerivAt solve variation z₀ ∧
      (∀ z, IsCaratheodorySolutionOn (fun s ↦ solve z (projIcc a b hab s))
        (fun s x ↦ f s (z, x)) a (initial z) (Icc a b)) ∧
      ∀ v (t : Icc a b), variation v t = initial' v +
        ∫ s in a..(t : ℝ), A s (v, variation v (projIcc a b hab s)) := by
  let _ : MeasurableSpace ((Z × E) →L[ℝ] E) := borel _
  let _ : BorelSpace ((Z × E) →L[ℝ] E) := ⟨rfl⟩
  let γ (s : ℝ) := γ₀ (projIcc a b hab s)
  have hγ : Measurable γ := (γ₀.continuous.comp continuous_projIcc).measurable
  obtain ⟨D, hD, hDeq⟩ := exists_measurable_partialFDeriv _ hf
  let A (s : ℝ) := D (s, (z₀, γ s))
  have hAmeas : Measurable A := hD.comp (measurable_id.prodMk (measurable_const.prodMk hγ))
  have hAder : ∀ᵐ s ∂volume.restrict (Ioc a b), HasFDerivAt (f s) (A s) (z₀, γ s) := by
    filter_upwards [hder] with s hs
    have hd := hs.hasFDerivAt
    change HasFDerivAt (f s) (D (s, (z₀, γ s))) (z₀, γ s)
    rw [hDeq s (z₀, γ s) _ hd]
    exact hd
  have hAnorm : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖A s‖ ≤ 2 * L s := by
    filter_upwards [hAder, hstate, hparameter] with s hs hst hpa
    apply hs.le_of_lip' (mul_nonneg (by norm_num) (hL0 s))
    filter_upwards [Metric.ball_mem_nhds (z₀, γ s) hr] with p hp
    have h₁ := norm_fst_le (p - (z₀, γ s))
    have h₂ := norm_snd_le (p - (z₀, γ s))
    have hp' : p.1 ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact h₁.trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hp)
    calc
      ‖f s p - f s (z₀, γ s)‖ ≤
          ‖f s p - f s (p.1, γ s)‖ + ‖f s (p.1, γ s) - f s (z₀, γ s)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L s * ‖p.2 - γ s‖ + L s * ‖p.1 - z₀‖ :=
        add_le_add (hst p.1 p.2 _) (hpa p.1 hp')
      _ ≤ L s * ‖p - (z₀, γ s)‖ + L s * ‖p - (z₀, γ s)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h₂ (hL0 s)) (mul_le_mul_of_nonneg_left h₁ (hL0 s))
      _ = _ := by ring
  have hAi : IntervalIntegrable A volume a b := by
    apply (hL.const_mul 2).mono_fun' hAmeas.stronglyMeasurable.aestronglyMeasurable
    rw [uIoc_of_le hab]
    exact hAnorm
  obtain ⟨solve, variation, hsolve₀, hv, hsolve, hfvar⟩ :=
    exists_caratheodorySolution_pointwiseFirstVariation hab f hi z₀ γ₀ A hAi
      initial initial' hinit href hAder hL hL0 hstate hr hparameter
  exact ⟨A, solve, variation, hAi, hAder, hsolve₀, hv, hsolve, hfvar⟩

omit [CompleteSpace E] [CompleteSpace Z] in
private theorem continuousOn_caratheodory_solution_family (hab : a ≤ b) (f : ℝ → Z × E → E)
    (hi : ∀ q : Z × C(Icc a b, E),
      IntervalIntegrable (fun s ↦ f s (evalParameterPath hab s q)) volume a b)
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume a b) (hL0 : ∀ s, 0 ≤ L s)
    (hLip : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ p q,
      ‖f s p - f s q‖ ≤ L s * ‖p - q‖)
    {S : Set Z} {initial : Z → E} (hinitial : ContinuousOn initial S)
    {solve : Z → C(Icc a b, E)}
    (hsolve : ∀ z, IsCaratheodorySolutionOn (fun s ↦ solve z (projIcc a b hab s))
      (fun s x ↦ f s (z, x)) a (initial z) (Icc a b)) : ContinuousOn solve S := by
  intro z hz
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  let M := ∫ s in a..b, L s
  have hbound (w : Z) : ‖solve w - solve z‖ ≤
      (‖initial w - initial z‖ + M * ‖w - z‖) * Real.exp M := by
    apply caratheodory_solution_distance hab f hL hL0 (hi (w, solve w)) (hi (z, solve z))
      (hsolve w) (hsolve z)
    filter_upwards [hLip] with s hs y
    refine (hs (w, y) (z, solve z (projIcc a b hab s))).trans ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hL0 s)
    change ‖(w - z, y - solve z (projIcc a b hab s))‖ ≤ _
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have hz' : Tendsto (fun w : Z ↦ w) (𝓝[S] z) (𝓝 z) := nhdsWithin_le_nhds
  have hc := (((hinitial z hz).sub_const (initial z)).norm.add
    ((hz'.sub_const z).norm.const_mul M)).mul_const (Real.exp M)
  simpa only [sub_self, norm_zero, mul_zero, add_zero, zero_mul] using hc

omit [CompleteSpace Z] in
/-- Locally Lipschitz fields admit a continuous nearby family of actual
solutions and an ordinary first variation at the nominal parameter. The
integrable Lipschitz bound is imposed only on a common tube around the
nominal solution. The proof retracts to that tube for global Picard iteration. -/
theorem exists_caratheodorySolution_pointwiseFirstVariation_of_localLip (hab : a ≤ b)
    (f : ℝ → Z × E → E)
    (hi : ∀ q : C(Icc a b, Z × E),
      IntervalIntegrable (fun s ↦ f s (q (projIcc a b hab s))) volume a b)
    (z₀ : Z) (γ₀ : C(Icc a b, E)) (A : ℝ → (Z × E) →L[ℝ] E)
    (hA : IntervalIntegrable A volume a b)
    (initial : Z → E) (initial' : Z →L[ℝ] E)
    (hinit : HasFDerivAt initial initial' z₀)
    (hinitc : ∃ ρ > 0, ContinuousOn initial (Metric.ball z₀ ρ))
    (href : IsCaratheodorySolutionOn (fun s ↦ γ₀ (projIcc a b hab s))
      (fun s x ↦ f s (z₀, x)) a (initial z₀) (Icc a b))
    (hder : ∀ᵐ s ∂volume.restrict (Ioc a b),
      HasFDerivAt (f s) (A s) (z₀, γ₀ (projIcc a b hab s)))
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume a b) (hL0 : ∀ s, 0 ≤ L s)
    {r : ℝ} (hr : 0 < r)
    (hLip : ∀ᵐ s ∂volume.restrict (Ioc a b),
      ∀ p ∈ Metric.ball (z₀, γ₀ (projIcc a b hab s)) r,
        ∀ q ∈ Metric.ball (z₀, γ₀ (projIcc a b hab s)) r,
          ‖f s p - f s q‖ ≤ L s * ‖p - q‖) :
    ∃ (solve : Z → C(Icc a b, E)) (variation : Z →L[ℝ] C(Icc a b, E)),
      solve z₀ = γ₀ ∧ HasFDerivAt solve variation z₀ ∧
      (∃ ρ > 0, ContinuousOn solve (Metric.ball z₀ ρ)) ∧
      (∀ᶠ z in 𝓝 z₀, IsCaratheodorySolutionOn (fun s ↦ solve z (projIcc a b hab s))
        (fun s x ↦ f s (z, x)) a (initial z) (Icc a b)) ∧
      ∀ v (t : Icc a b), variation v t = initial' v +
        ∫ s in a..(t : ℝ), A s (v, variation v (projIcc a b hab s)) := by
  let Q := Z × C(Icc a b, E)
  let π := projIcc a b hab
  let c (s : ℝ) : Z × E := (z₀, γ₀ (π s))
  let κ (s : ℝ) (p : Z × E) := c s + radialTrunc (r/2) (p - c s)
  let g (s : ℝ) (p : Z × E) := f s (κ s p)
  have hκ (s : ℝ) (p : Z × E) (hp : ‖p - c s‖ ≤ r/2) : κ s p = p := by
    rw [show κ s p = c s + radialTrunc (r/2) (p - c s) from rfl, radialTrunc_eq_self hp]
    abel
  have hκmem (s : ℝ) (p : Z × E) : κ s p ∈ Metric.ball (c s) r := by
    rw [Metric.mem_ball, dist_eq_norm, show κ s p - c s = radialTrunc (r/2) (p - c s) by
      change c s + _ - c s = _
      exact add_sub_cancel_left _ _]
    exact (norm_radialTrunc_le (half_pos hr).le _).trans_lt (half_lt_self hr)
  have hκdist (s : ℝ) (p q : Z × E) : ‖κ s p - κ s q‖ ≤ 2 * ‖p - q‖ := by
    change ‖(c s + _) - (c s + _)‖ ≤ _
    simpa only [add_sub_add_left_eq_sub, sub_sub_sub_cancel_right] using
      norm_radialTrunc_sub_radialTrunc_le (half_pos hr).le (p - c s) (q - c s)
  have hgi (p : Q) : IntervalIntegrable (fun s ↦ g s (evalParameterPath hab s p)) volume a b := by
    let c' (t : Icc a b) := (z₀, γ₀ t)
    have hc' : Continuous c' := continuous_const.prodMk γ₀.continuous
    let p' (t : Icc a b) := (p.1, p.2 t)
    have hp' : Continuous p' := continuous_const.prodMk p.2.continuous
    let w : C(Icc a b, Z × E) := ⟨fun t ↦ c' t + radialTrunc (r/2) (p' t - c' t),
      hc'.add ((lipschitzWith_radialTrunc (half_pos hr).le).continuous.comp (hp'.sub hc'))⟩
    exact hi w
  have href' : IsCaratheodorySolutionOn (fun s ↦ γ₀ (π s)) (fun s x ↦ g s (z₀, x))
      a (initial z₀) (Icc a b) := by
    intro t ht
    have he (s : ℝ) : κ s (c s) = c s := hκ s (c s) (by simpa using (half_pos hr).le)
    change γ₀ (π t) = initial z₀ + ∫ s in a..t, f s (κ s (c s))
    simpa only [he] using href t ht
  have hgder : ∀ᵐ s ∂volume.restrict (Ioc a b), HasFDerivAt (g s) (A s) (c s) := by
    filter_upwards [hder] with s hs
    apply hs.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (c s) (half_pos hr)] with p hp
    change f s (κ s p) = f s p
    have hp' : ‖p - c s‖ < r/2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hp
    rw [hκ s p hp'.le]
  have hgLip : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ p q,
      ‖g s p - g s q‖ ≤ (2 * L s) * ‖p - q‖ := by
    filter_upwards [hLip] with s hs p q
    exact (hs _ (hκmem s p) _ (hκmem s q)).trans
      ((mul_le_mul_of_nonneg_left (hκdist s p q) (hL0 s)).trans_eq (by ring))
  have hgState : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ z x y,
      ‖g s (z, x) - g s (z, y)‖ ≤ (2 * L s) * ‖x - y‖ := by
    filter_upwards [hgLip] with s hs z x y
    simpa [Prod.norm_def] using hs (z, x) (z, y)
  have hgParameter : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ z ∈ Metric.ball z₀ r,
      ‖g s (z, γ₀ (π s)) - g s (z₀, γ₀ (π s))‖ ≤ (2 * L s) * ‖z - z₀‖ := by
    filter_upwards [hgLip] with s hs z _
    simpa [Prod.norm_def] using hs (z, γ₀ (π s)) (z₀, γ₀ (π s))
  have hL₂ := hL.const_mul 2
  have hL₂₀ (s : ℝ) : 0 ≤ 2 * L s := mul_nonneg (by norm_num) (hL0 s)
  obtain ⟨solve, variation, h0, hvariation, hsolve, hlin⟩ :=
    exists_caratheodorySolution_pointwiseFirstVariation hab g hgi z₀ γ₀ A hA
      initial initial' hinit href' hgder hL₂ hL₂₀ hgState hr hgParameter
  obtain ⟨ρ, hρ, hci⟩ := hinitc
  refine ⟨solve, variation, h0, hvariation, ⟨ρ, hρ,
    continuousOn_caratheodory_solution_family hab g hgi hL₂ hL₂₀ hgLip hci hsolve⟩, ?_, hlin⟩
  have hnear : ∀ᶠ z in 𝓝 z₀, ‖(z, solve z) - (z₀, γ₀)‖ < r/2 := by
    have hcont : Tendsto (fun z ↦ (z, solve z)) (𝓝 z₀) (𝓝 (z₀, γ₀)) :=
      (show Tendsto (fun z : Z ↦ z) (𝓝 z₀) (𝓝 z₀) from tendsto_id).prodMk_nhds
        (h0 ▸ hvariation.continuousAt.tendsto)
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hcont.eventually (Metric.ball_mem_nhds _ (half_pos hr))
  filter_upwards [hnear] with z hz
  have he (s : ℝ) : κ s (z, solve z (π s)) = (z, solve z (π s)) := by
    apply hκ
    have hh := norm_evalParameterPath_le hab s ((z, solve z) - (z₀, γ₀))
    rw [map_sub, evalParameterPath_apply, evalParameterPath_apply] at hh
    exact (hh.trans_lt hz).le
  intro t ht
  have hs := hsolve z t ht
  change solve z (π t) = initial z + ∫ s in a..t, f s (κ s (z, solve z (π s))) at hs
  simpa only [he] using hs

end DynamicalSystems

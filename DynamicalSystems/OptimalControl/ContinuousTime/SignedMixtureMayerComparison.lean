/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.CaratheodoryMayerPMP

/-!
# Signed extensions of finite mixture comparisons

The signed affine extension of a finite control mixture has the spatial
linearization of the reference field at zero weights. Each parameter direction
adds the corresponding difference of vector fields and initial state.
-/

public section

open Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff
open ContinuousLinearMap

namespace OptimalControl

open DynamicalSystems

variable {E M K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [DecidableEq K] {a b : ℝ}

/-- The analytic extension to signed parameters of a mixture of the reference
field and comparisons, given by differences from the reference field. -/
@[expose] noncomputable def signedMixtureDynamics (I : Finset K)
    (F : ℝ → E → E) (V : K → ℝ → E → E)
    (s : ℝ) (p : EuclideanSpace ℝ I × E) : E :=
  F s p.2 + ∑ i : I, EuclideanSpace.proj i p.1 • V i s p.2

/-- State and parameter derivative of the signed mixture field. -/
@[expose] noncomputable def signedMixtureDerivative (I : Finset K)
    (V : K → ℝ → E → E) (DF : ℝ → E → E →L[ℝ] E)
    (DV : K → ℝ → E → E →L[ℝ] E) (s : ℝ)
    (p : EuclideanSpace ℝ I × E) : (EuclideanSpace ℝ I × E) →L[ℝ] E :=
  (DF s p.2).comp (snd ℝ _ _) + ∑ i : I,
    (EuclideanSpace.proj i p.1 • (DV i s p.2).comp (snd ℝ _ _) +
      ((EuclideanSpace.proj i).comp (fst ℝ _ _)).smulRight (V i s p.2))

/-- The state at the left endpoint varies linearly in the mixture parameters. -/
@[expose] noncomputable def signedMixtureInitial (I : Finset K) (x₀ : E) (v : K → E)
    (θ : EuclideanSpace ℝ I) : E :=
  x₀ + ∑ i : I, EuclideanSpace.proj i θ • v i

private theorem proj_single (I : Finset K) (i j : I) :
    EuclideanSpace.proj i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  exact PiLp.single_apply 2 ℝ j 1 i

/-- Vertices of a finite comparison simplex give nonnegative mixture weights
whose sum leaves room for the reference control. -/
theorem EndpointFamily.comparisonSimplex_coordinates (I : Finset K)
    {θ : EuclideanSpace ℝ I} (hθ : θ ∈ EndpointFamily.comparisonSimplex I) :
    (∀ i : I, 0 ≤ EuclideanSpace.proj i θ) ∧ (∑ i : I, EuclideanSpace.proj i θ) ≤ 1 := by
  let total : EuclideanSpace ℝ I →L[ℝ] ℝ := ∑ i : I, EuclideanSpace.proj i
  have htotal (x : EuclideanSpace ℝ I) : total x = ∑ i : I, EuclideanSpace.proj i x := by
    simp only [total, FunLike.coe_sum, Finset.sum_apply]
  have hConv := (convex_iInter fun i : I ↦
    convex_halfSpace_ge (EuclideanSpace.proj i).toLinearMap.isLinear 0).inter
    (convex_halfSpace_le total.toLinearMap.isLinear 1)
  have he := convexHull_min (t := (⋂ i : I, {x | 0 ≤ EuclideanSpace.proj i x}) ∩
    {x | total x ≤ 1}) ?_ hConv hθ
  · exact ⟨mem_iInter.mp he.1, by simpa only [mem_ofPred_eq, htotal] using he.2⟩
  · intro x hx
    rcases hx with hx | hx
    · subst x
      simp [htotal]
    · obtain ⟨i, rfl⟩ := hx
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, htotal, proj_single]
      constructor
      · intro j
        split <;> norm_num
      · simp

/-- Build genuine finite Carathéodory comparison families from measurable-time
(C¹) component fields. Only positive simplex solutions must satisfy the
endpoint comparison. All smoothness and differentiation refer to the signed
extension. -/
noncomputable def signedMixtureMayerComparison
    (hab : a ≤ b) (I : Finset K) (γ : C(Icc a b, E))
    (F : ℝ → E → E) (V : K → ℝ → E → E)
    (DF : ℝ → E → E →L[ℝ] E) (DV : K → ℝ → E → E →L[ℝ] E)
    (Φ : E × E → ℝ) (G : E × E → M) (η : K → ℝ → E)
    (hsol : IsCaratheodorySolutionOn (fun s ↦ γ (projIcc a b hab s)) F a
      (γ ⟨a, left_mem_Icc.mpr hab⟩) (Icc a b))
    (hF : ∀ w : C(Icc a b, E),
      IntervalIntegrable (fun s ↦ F s (w (projIcc a b hab s))) volume a b)
    (hV : ∀ (i : I) (w : C(Icc a b, E)),
      IntervalIntegrable (fun s ↦ V i s (w (projIcc a b hab s))) volume a b)
    (hDF : ∀ w : C(Icc a b, E),
      IntervalIntegrable (fun s ↦ DF s (w (projIcc a b hab s))) volume a b)
    (hDV : ∀ (i : I) (w : C(Icc a b, E)),
      IntervalIntegrable (fun s ↦ DV i s (w (projIcc a b hab s))) volume a b)
    (r : ℝ) (hr : 0 < r) (B : ℝ → ℝ) (hB : IntervalIntegrable B volume a b)
    (hB₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] B)
    (hSmooth : ∀ᵐ s ∂volume.restrict (Ioc a b),
      let W := Metric.ball (γ (projIcc a b hab s)) r
      ContinuousOn (DF s) W ∧
        (∀ x ∈ W, HasFDerivAt (F s) (DF s x) x ∧ ‖DF s x‖ ≤ B s) ∧
        ∀ i : I, ContinuousOn (DV i s) W ∧
          ∀ x ∈ W, HasFDerivAt (V i s) (DV i s x) x ∧ ‖DV i s x‖ ≤ B s ∧ ‖V i s x‖ ≤ B s)
    (hcmp :
      let x₀ := γ ⟨a, left_mem_Icc.mpr hab⟩
      let q := (x₀, γ ⟨b, right_mem_Icc.mpr hab⟩)
      let initial := signedMixtureInitial I x₀ (fun i ↦ η i a)
      ∀ᶠ p : EuclideanSpace ℝ I × C(Icc a b, E) in 𝓝 (0, γ),
        p.1 ∈ EndpointFamily.comparisonSimplex I →
        IsCaratheodorySolutionOn (fun s ↦ p.2 (projIcc a b hab s))
          (fun s x ↦ signedMixtureDynamics I F V s (p.1, x)) a (initial p.1) (Icc a b) →
        G (initial p.1, p.2 ⟨b, right_mem_Icc.mpr hab⟩) = G q →
        Φ q ≤ Φ (initial p.1, p.2 ⟨b, right_mem_Icc.mpr hab⟩)) :
    MayerCaratheodoryComparison (EuclideanSpace ℝ I) hab I
      (fun i ↦ EuclideanSpace.single i 1) (EndpointFamily.comparisonSimplex I)
      (fun s ↦ DF s (γ (projIcc a b hab s)))
      (γ ⟨a, left_mem_Icc.mpr hab⟩, γ ⟨b, right_mem_Icc.mpr hab⟩) Φ G η
      (fun i s ↦ V i s (γ (projIcc a b hab s))) := by
  let Z := EuclideanSpace ℝ I
  let p₁ : Z × E →L[ℝ] Z := fst ℝ Z E
  let p₂ : Z × E →L[ℝ] E := snd ℝ Z E
  let π (i : I) : Z →L[ℝ] ℝ := EuclideanSpace.proj i
  let initialDerivative : Z →L[ℝ] E := ∑ i : I, (π i).smulRight (η i a)
  let c : ℝ := ‖p₂‖ + ∑ i : I, (‖π i‖ * r * ‖p₂‖ + ‖(π i).comp p₁‖)
  have hc : 0 ≤ c := by
    exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦
      add_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hr.le) (norm_nonneg _))
        (norm_nonneg _))
  have hinit (θ : Z) :
      signedMixtureInitial I (γ ⟨a, left_mem_Icc.mpr hab⟩) (fun i ↦ η i a) θ =
        γ ⟨a, left_mem_Icc.mpr hab⟩ + initialDerivative θ := by
    simp only [signedMixtureInitial, initialDerivative, FunLike.coe_sum, Finset.sum_apply,
      smulRight_apply, π]
  refine {
    dynamics := signedMixtureDynamics I F V
    derivative := signedMixtureDerivative I V DF DV
    reference := γ
    initial := signedMixtureInitial I (γ ⟨a, left_mem_Icc.mpr hab⟩) (fun i ↦ η i a)
    initialDerivative := initialDerivative
    initial_smooth := ?_
    initial_derivative := ?_
    base := ?_
    reference_solution := ?_
    integrable_field := ?_
    integrable_derivative := ?_
    radius := r
    radius_pos := hr
    envelope := fun s ↦ c * B s
    envelope_integrable := hB.const_mul c
    envelope_nonneg := hB₀.mono fun s hs ↦ mul_nonneg hc hs
    field_smooth := ?_
    initial_directions := ?_
    field_directions := ?_
    comparison := hcmp }
  · have hh := funext hinit
    rw [hh]
    exact (contDiff_const.add initialDerivative.contDiff).contDiffAt
  · have hh := funext hinit
    rw [hh]
    exact initialDerivative.hasFDerivAt.const_add _
  · simp [hinit]
  · simpa only [signedMixtureDynamics, map_zero, zero_smul, Finset.sum_const_zero,
      add_zero, hinit] using hsol
  · intro p
    have hs (i : I) : IntervalIntegrable
        (fun s ↦ π i p.1 • V i s (p.2 (projIcc a b hab s))) volume a b :=
      (hV i p.2).continuousOn_smul continuousOn_const
    change IntervalIntegrable (fun s ↦ F s (p.2 (projIcc a b hab s)) +
      ∑ i : I, π i p.1 • V i s (p.2 (projIcc a b hab s))) volume a b
    refine (hF p.2).add ?_
    have hsum := IntervalIntegrable.sum Finset.univ (fun (i : I) _ ↦ hs i)
    convert hsum using 1
    ext1 s
    simp only [Finset.sum_apply]
  · intro p
    let comp : (E →L[ℝ] E) →L[ℝ] (Z × E →L[ℝ] E) := (compL ℝ (Z × E) E E).flip p₂
    have hs (i : I) : IntervalIntegrable
        (fun s ↦ π i p.1 • comp (DV i s (p.2 (projIcc a b hab s))) +
          smulRightL ℝ (Z × E) E ((π i).comp p₁) (V i s (p.2 (projIcc a b hab s))))
        volume a b :=
      ((intervalIntegrable_iff.2 (comp.integrable_comp (hDV i p.2).def')).continuousOn_smul
        continuousOn_const).add (intervalIntegrable_iff.2
          ((smulRightL ℝ (Z × E) E ((π i).comp p₁)).integrable_comp (hV i p.2).def'))
    have hsum := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) Finset.univ
      (f := fun (i : I) s ↦ π i p.1 • comp (DV i s (p.2 (projIcc a b hab s))) +
        smulRightL ℝ (Z × E) E ((π i).comp p₁) (V i s (p.2 (projIcc a b hab s))))
      (fun i _ ↦ hs i)
    have hbase := intervalIntegrable_iff.2 (comp.integrable_comp (hDF p.2).def')
    convert hbase.add hsum using 1
    ext1 s
    simp only [signedMixtureDerivative, evalParameterPath_apply, Finset.sum_apply]
    rfl
  · filter_upwards [hSmooth, hB₀] with s hs hB0
    let x₀ := γ (projIcc a b hab s)
    let W := Metric.ball x₀ r
    let N := Metric.ball ((0 : Z), x₀) r
    change ContinuousOn (DF s) W ∧ _ at hs
    have hdist {p : Z × E} (hp : p ∈ N) : max (dist p.1 0) (dist p.2 x₀) < r := by
      change dist p ((0 : Z), x₀) < r at hp
      rwa [Prod.dist_eq] at hp
    have hmem {p : Z × E} (hp : p ∈ N) : p.2 ∈ W := (max_lt_iff.mp (hdist hp)).2
    have hθ {p : Z × E} (hp : p ∈ N) : ‖p.1‖ ≤ r :=
      le_of_lt (by simpa only [dist_zero_right] using (max_lt_iff.mp (hdist hp)).1)
    have hcont : ContinuousOn (signedMixtureDerivative I V DF DV s) N := by
      have hd : ContinuousOn (fun p : Z × E ↦ (DF s p.2).comp p₂) N :=
        (continuous_id.clm_comp continuous_const).continuousOn.comp
          (hs.1.comp continuous_snd.continuousOn (fun _ hp ↦ hmem hp))
          (Set.mapsTo_univ _ _)
      have hi (i : I) : ContinuousOn (fun p : Z × E ↦
          π i p.1 • (DV i s p.2).comp p₂ +
            ((π i).comp p₁).smulRight (V i s p.2)) N := by
        apply ContinuousOn.add
        · exact ((π i).continuous.comp continuous_fst).continuousOn.smul
            ((continuous_id.clm_comp continuous_const).continuousOn.comp
              ((hs.2.2 i).1.comp continuous_snd.continuousOn (fun _ hp ↦ hmem hp))
              (Set.mapsTo_univ _ _))
        · have hv : ContinuousOn (fun p : Z × E ↦ V i s p.2) N := by
            intro p hp
            exact ((((hs.2.2 i).2 p.2 (hmem hp)).1.continuousAt).comp
              continuous_snd.continuousAt).continuousWithinAt
          exact (smulRightL ℝ (Z × E) E ((π i).comp p₁)).continuous.continuousOn.comp
            hv (Set.mapsTo_univ _ _)
      exact hd.add (continuousOn_finsetSum _ (fun i _ ↦ hi i))
    have hderiv (p : Z × E) (hp : p ∈ N) :
        HasFDerivAt (signedMixtureDynamics I F V s) (signedMixtureDerivative I V DF DV s p) p := by
      have hi (i : I) : HasFDerivAt (fun q : Z × E ↦ π i q.1 • V i s q.2)
          (π i p.1 • (DV i s p.2).comp p₂ + ((π i).comp p₁).smulRight (V i s p.2)) p :=
        ((π i).hasFDerivAt.comp p p₁.hasFDerivAt).smul
          (((hs.2.2 i).2 p.2 (hmem hp)).1.comp p p₂.hasFDerivAt)
      exact ((hs.2.1 p.2 (hmem hp)).1.comp p p₂.hasFDerivAt).add
        (HasFDerivAt.fun_sum fun i _ ↦ hi i)
    refine ⟨hcont, fun p hp ↦ ⟨?_, ?_⟩⟩
    · have hN : N ∈ 𝓝 p := Metric.isOpen_ball.mem_nhds hp
      exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
        ((show ∀ᶠ q in 𝓝 p, q ∈ N from hN).mono fun q hq ↦ hderiv q hq) (hcont.continuousAt hN)
    · have hmain : ‖(DF s p.2).comp p₂‖ ≤ ‖p₂‖ * B s := by
        calc
          _ ≤ ‖DF s p.2‖ * ‖p₂‖ := opNorm_comp_le _ _
          _ ≤ B s * ‖p₂‖ := mul_le_mul_of_nonneg_right (hs.2.1 p.2 (hmem hp)).2 (norm_nonneg _)
          _ = _ := mul_comm _ _
      have hterm (i : I) : ‖π i p.1 • (DV i s p.2).comp p₂ +
          ((π i).comp p₁).smulRight (V i s p.2)‖ ≤
          (‖π i‖ * r * ‖p₂‖ + ‖(π i).comp p₁‖) * B s := by
        have hπ := (π i).le_opNorm p.1
        have hp' := (hs.2.2 i).2 p.2 (hmem hp)
        have h₁ : ‖π i p.1‖ ≤ ‖π i‖ * r :=
          hπ.trans (mul_le_mul_of_nonneg_left (hθ hp) (norm_nonneg _))
        have h₂ : ‖(DV i s p.2).comp p₂‖ ≤ B s * ‖p₂‖ :=
          (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hp'.2.1 (norm_nonneg _))
        calc
          _ ≤ ‖π i p.1 • (DV i s p.2).comp p₂‖ +
                ‖((π i).comp p₁).smulRight (V i s p.2)‖ := norm_add_le _ _
          _ = ‖π i p.1‖ * ‖(DV i s p.2).comp p₂‖ +
                ‖(π i).comp p₁‖ * ‖V i s p.2‖ := by rw [norm_smul, norm_smulRight_apply]
          _ ≤ (‖π i‖ * r) * (B s * ‖p₂‖) + ‖(π i).comp p₁‖ * B s :=
            add_le_add (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hr.le))
              (mul_le_mul_of_nonneg_left hp'.2.2 (norm_nonneg _))
          _ = _ := by ring
      change ‖(DF s p.2).comp p₂ + ∑ i : I, _‖ ≤ c * B s
      calc
        _ ≤ ‖(DF s p.2).comp p₂‖ + ∑ i : I, _ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
        _ ≤ ‖p₂‖ * B s + ∑ i : I, (‖π i‖ * r * ‖p₂‖ + ‖(π i).comp p₁‖) * B s :=
          add_le_add hmain (Finset.sum_le_sum fun i _ ↦ hterm i)
        _ = _ := by dsimp only [c]; rw [add_mul, Finset.sum_mul]
  · intro i
    simp only [initialDerivative, π, FunLike.coe_sum, Finset.sum_apply, smulRight_apply,
      proj_single,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · filter_upwards with s
    intro i y
    simp only [signedMixtureDerivative, evalParameterPath_apply, add_apply, FunLike.coe_sum,
      Finset.sum_apply, comp_apply, map_zero, zero_smul, zero_add, smulRight_apply]
    change _ + (∑ j : I, EuclideanSpace.proj j (EuclideanSpace.single i 1) • _) = _
    simp [ite_smul]


set_option maxHeartbeats 650000 in
-- Elaborating the comparison data and its Volterra derivative uses more than the default.
omit [DecidableEq K] in
/-- A signed finite mixture with affine initial-state variation has an actual
strictly differentiable solution map and a linear Volterra derivative. -/
theorem exists_signedMixture_initialFirstVariation (hab : a ≤ b) (I : Finset K)
    (J : EuclideanSpace ℝ I →L[ℝ] E)
    (γ : C(Icc a b, E)) (F : ℝ → E → E) (V : K → ℝ → E → E)
    (DF : ℝ → E → E →L[ℝ] E) (DV : K → ℝ → E → E →L[ℝ] E)
    (hsol : IsCaratheodorySolutionOn (fun s ↦ γ (projIcc a b hab s)) F a
      (γ ⟨a, left_mem_Icc.mpr hab⟩) (Icc a b))
    (hF : ∀ w : C(Icc a b, E),
      IntervalIntegrable (fun s ↦ F s (w (projIcc a b hab s))) volume a b)
    (hV : ∀ (i : I) (w : C(Icc a b, E)),
      IntervalIntegrable (fun s ↦ V i s (w (projIcc a b hab s))) volume a b)
    (hDF : ∀ w : C(Icc a b, E),
      IntervalIntegrable (fun s ↦ DF s (w (projIcc a b hab s))) volume a b)
    (hDV : ∀ (i : I) (w : C(Icc a b, E)),
      IntervalIntegrable (fun s ↦ DV i s (w (projIcc a b hab s))) volume a b)
    (r : ℝ) (hr : 0 < r) (B : ℝ → ℝ) (hB : IntervalIntegrable B volume a b)
    (hB₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] B)
    (hSmooth : ∀ᵐ s ∂volume.restrict (Ioc a b),
      let W := Metric.ball (γ (projIcc a b hab s)) r
      ContinuousOn (DF s) W ∧
        (∀ x ∈ W, HasFDerivAt (F s) (DF s x) x ∧ ‖DF s x‖ ≤ B s) ∧
        ∀ i : I, ContinuousOn (DV i s) W ∧
          ∀ x ∈ W, HasFDerivAt (V i s) (DV i s x) x ∧ ‖DV i s x‖ ≤ B s ∧ ‖V i s x‖ ≤ B s) :
    let x₀ := γ ⟨a, left_mem_Icc.mpr hab⟩
    ∃ (solve : EuclideanSpace ℝ I → C(Icc a b, E))
      (Dsolve : EuclideanSpace ℝ I →L[ℝ] C(Icc a b, E)),
      solve 0 = γ ∧ HasStrictFDerivAt solve Dsolve 0 ∧
      (∀ᶠ θ in 𝓝 0, IsCaratheodorySolutionOn (fun t ↦ solve θ (projIcc a b hab t))
        (fun s x ↦ signedMixtureDynamics I F V s (θ, x)) a (x₀ + J θ) (Icc a b)) ∧
      ∀ (η : EuclideanSpace ℝ I) (t : Icc a b),
        Dsolve η t = J η + ∫ s in a..(t : ℝ), DF s (γ (projIcc a b hab s))
          (Dsolve η (projIcc a b hab s)) +
          ∑ i : I, EuclideanSpace.proj i η • V i s (γ (projIcc a b hab s)) := by
  classical
  intro x₀
  let proj := projIcc a b hab
  let C := signedMixtureMayerComparison hab I γ F V DF DV
    (fun _ ↦ 0) (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) hsol hF hV hDF hDV r hr B hB hB₀
    hSmooth (Eventually.of_forall fun _ _ _ _ ↦ le_rfl)
  let D₀ s := C.derivative s (evalParameterPath hab s (0, C.reference))
  have hD₀ : IntervalIntegrable D₀ volume a b := C.integrable_derivative _
  have hStrict : HasStrictFDerivAt (nonlinearVolterra hab C.dynamics C.integrable_field)
      (linearizedVolterra hab D₀ hD₀) (0, C.reference) := by
    refine hasStrictFDerivAt_nonlinearVolterra hab C.dynamics C.integrable_field _ D₀ hD₀
      ?_ C.envelope_integrable C.envelope_nonneg C.radius_pos ?_
    · exact C.field_smooth.mono fun s hs ↦ (hs.2 _ (Metric.mem_ball_self C.radius_pos)).1
    · filter_upwards [C.field_smooth, C.envelope_nonneg] with s hs h0
      have hLip : LipschitzOnWith (Real.nnabs (C.envelope s)) (C.dynamics s)
          (Metric.ball (evalParameterPath hab s (0, C.reference)) C.radius) := by
        apply (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
          (fun x hx ↦ (hs.2 x hx).1.hasFDerivAt.hasFDerivWithinAt)
        intro x hx
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs, abs_of_nonneg h0]
        exact (hs.2 x hx).2
      intro p hp z hz
      simpa only [dist_eq_norm, Real.coe_nnabs, abs_of_nonneg h0] using hLip.dist_le_mul p hp z hz
  have hcInit (θ : EuclideanSpace ℝ I) : C.initial θ = x₀ := by
    change signedMixtureInitial I x₀ (fun _ ↦ 0) θ = x₀
    simp [signedMixtureInitial]
  have hRef : IsCaratheodorySolutionOn (fun t ↦ C.reference (proj t))
      (fun s x ↦ C.dynamics s (0, x)) a x₀ (Icc a b) :=
    hcInit 0 ▸ C.reference_solution
  let initial (θ : EuclideanSpace ℝ I) := x₀ + J θ
  have hinitial : HasStrictFDerivAt initial J 0 := J.hasStrictFDerivAt.const_add x₀
  have hRef' : IsCaratheodorySolutionOn (fun t ↦ C.reference (proj t))
      (fun s x ↦ C.dynamics s (0, x)) a (initial 0) (Icc a b) := by
    simpa only [initial, map_zero, add_zero] using hRef
  obtain ⟨solve, Dsolve, hsolve, hDsolve, -, hactual, hlin⟩ :=
    exists_caratheodorySolution_firstVariation hab C.dynamics C.integrable_field
      0 C.reference D₀ hD₀ initial J hinitial hStrict hRef'
  refine ⟨solve, Dsolve, hsolve, hDsolve, hactual, fun η t ↦ ?_⟩
  rw [hlin η t]
  congr 1
  congr 1
  funext s
  change signedMixtureDerivative I V DF DV s (0, γ (proj s)) (η, Dsolve η (proj s)) = _
  simp [signedMixtureDerivative, proj]

omit [DecidableEq K] in
/-- The actual local solution map for a signed finite mixture with fixed initial state.
The derivative in any mixture direction is the corresponding linear Volterra response. -/
theorem exists_signedMixture_firstVariation (hab : a ≤ b) (I : Finset K)
    (γ : C(Icc a b, E)) (F : ℝ → E → E) (V : K → ℝ → E → E)
    (DF : ℝ → E → E →L[ℝ] E) (DV : K → ℝ → E → E →L[ℝ] E)
    (hsol : IsCaratheodorySolutionOn (fun s ↦ γ (projIcc a b hab s)) F a
      (γ ⟨a, left_mem_Icc.mpr hab⟩) (Icc a b))
    (hF : ∀ w : C(Icc a b, E),
      IntervalIntegrable (fun s ↦ F s (w (projIcc a b hab s))) volume a b)
    (hV : ∀ (i : I) (w : C(Icc a b, E)),
      IntervalIntegrable (fun s ↦ V i s (w (projIcc a b hab s))) volume a b)
    (hDF : ∀ w : C(Icc a b, E),
      IntervalIntegrable (fun s ↦ DF s (w (projIcc a b hab s))) volume a b)
    (hDV : ∀ (i : I) (w : C(Icc a b, E)),
      IntervalIntegrable (fun s ↦ DV i s (w (projIcc a b hab s))) volume a b)
    (r : ℝ) (hr : 0 < r) (B : ℝ → ℝ) (hB : IntervalIntegrable B volume a b)
    (hB₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] B)
    (hSmooth : ∀ᵐ s ∂volume.restrict (Ioc a b),
      let W := Metric.ball (γ (projIcc a b hab s)) r
      ContinuousOn (DF s) W ∧
        (∀ x ∈ W, HasFDerivAt (F s) (DF s x) x ∧ ‖DF s x‖ ≤ B s) ∧
        ∀ i : I, ContinuousOn (DV i s) W ∧
          ∀ x ∈ W, HasFDerivAt (V i s) (DV i s x) x ∧ ‖DV i s x‖ ≤ B s ∧ ‖V i s x‖ ≤ B s) :
    let x₀ := γ ⟨a, left_mem_Icc.mpr hab⟩
    ∃ (solve : EuclideanSpace ℝ I → C(Icc a b, E))
      (Dsolve : EuclideanSpace ℝ I →L[ℝ] C(Icc a b, E)),
      solve 0 = γ ∧ HasStrictFDerivAt solve Dsolve 0 ∧
      (∀ᶠ θ in 𝓝 0, IsCaratheodorySolutionOn (fun t ↦ solve θ (projIcc a b hab t))
        (fun s x ↦ signedMixtureDynamics I F V s (θ, x)) a x₀ (Icc a b)) ∧
      ∀ (η : EuclideanSpace ℝ I) (t : Icc a b),
        Dsolve η t = ∫ s in a..(t : ℝ), DF s (γ (projIcc a b hab s))
          (Dsolve η (projIcc a b hab s)) +
          ∑ i : I, EuclideanSpace.proj i η • V i s (γ (projIcc a b hab s)) := by
  simpa only [zero_apply, zero_add, add_zero] using
    exists_signedMixture_initialFirstVariation hab I (0 : EuclideanSpace ℝ I →L[ℝ] E) γ
      F V DF DV hsol hF hV hDF hDV r hr B hB hB₀ hSmooth

end OptimalControl

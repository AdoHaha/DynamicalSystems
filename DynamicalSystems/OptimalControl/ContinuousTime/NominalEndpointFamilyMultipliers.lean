/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.EndpointFamilyMultipliers
import DynamicalSystems.OptimalControl.ContinuousTime.ConvexEqualityMultiplier
import FixedPointTheorems.brouwer
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Endpoint multipliers from nominal derivatives

A continuous endpoint map with a first-order covering yields exact nearby
feasible comparisons via Brouwer's fixed-point theorem. Convex separation
then gives a common multiplier using only the two nominal derivatives.
-/

public section

open Set Filter Asymptotics ContinuousLinearMap
open scoped Topology

namespace EndpointFamily

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A ball of first-order endpoint corrections through uniformly decreasing
first-order cost directions yields a truly feasible point of smaller cost.
The endpoint map need only be continuous on the admissible set and differentiable
at the nominal parameter. The fixed-point assumption is the closed-ball form
of Brouwer's theorem. -/
private theorem exists_eq_and_lt_of_continuous_nominal
    {S : Set V} {v₀ d : V} {J : V → ℝ} {C : V → E}
    {DJ : V →L[ℝ] ℝ} {DC : V →L[ℝ] E}
    (hJ : HasFDerivAt J DJ v₀) (hC : HasFDerivAt C DC v₀) (hCont : ContinuousOn C S)
    (R : E →L[ℝ] V) (hd : DC d = 0) (hR : DC.comp R = .id ℝ E)
    {δ k r : ℝ} (hδ : 0 < δ) (hk : 0 < k) (hr : 0 < r)
    (hdec : ∀ y ∈ Metric.closedBall (0 : E) δ, DJ (d + R y) ≤ -k)
    (hS : ∀ t ∈ Ioo (0 : ℝ) r, ∀ y ∈ Metric.closedBall (0 : E) δ, v₀ + t • (d + R y) ∈ S)
    (hfix : ∀ f : C(Metric.closedBall (0 : E) δ, Metric.closedBall (0 : E) δ), ∃ x, f x = x) :
    ∃ v ∈ S, C v = C v₀ ∧ J v < J v₀ := by
  let M := ‖d‖ + ‖R‖ * δ
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hδ.le)
  let ε := min δ k / (2 * (M + 1))
  have heps : 0 < ε := div_pos (lt_min hδ hk) (by positivity)
  have heps_mul : ε * M < min δ k := by
    change min δ k / (2 * (M + 1)) * M < min δ k
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (M + 1))]
    exact mul_lt_mul_of_pos_left (by linarith) (lt_min hδ hk)
  obtain ⟨ρ, hρ, hρbound⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hJ.isLittleO.bound heps).and (hC.isLittleO.bound heps))
  let t := min r (ρ / (M + 1)) / 2
  have ht : 0 < t := half_pos (lt_min hr (div_pos hρ (by positivity)))
  have htr : t < r :=
    (half_lt_self (lt_min hr (div_pos hρ (by positivity)))).trans_le (min_le_left _ _)
  have htρ : t * M < ρ := by
    have hb : t < ρ / (M + 1) :=
      (half_lt_self (lt_min hr (div_pos hρ (by positivity)))).trans_le (min_le_right _ _)
    have hb' := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp hb
    linarith [mul_nonneg ht.le (show 0 ≤ (1 : ℝ) by norm_num)]
  let U := Metric.closedBall (0 : E) δ
  let v (y : E) := v₀ + t • (d + R y)
  have hvc : Continuous v := continuous_const.add (continuous_const.smul
    (continuous_const.add R.continuous))
  have hvS : MapsTo v U S := fun y hy ↦ hS t ⟨ht, htr⟩ y hy
  have hvnorm (y : E) (hy : y ∈ U) : ‖v y - v₀‖ ≤ t * M := by
    have hy' : ‖y‖ ≤ δ := mem_closedBall_zero_iff.mp hy
    rw [show v y - v₀ = t • (d + R y) from add_sub_cancel_left _ _, norm_smul,
      Real.norm_of_nonneg ht.le]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((R.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))))
  have hresidual (y : E) (hy : y ∈ U) := hρbound (v y) (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hvnorm y hy).trans_lt htρ)
  have hDC (y : E) : DC (v y - v₀) = t • y := by
    rw [show v y - v₀ = t • (d + R y) from add_sub_cancel_left _ _, map_smul,
      map_add, hd, zero_add]
    exact congrArg (fun e : E ↦ t • e) (DFunLike.congr_fun hR y)
  let T (y : E) := y - t⁻¹ • (C (v y) - C v₀)
  have hT (y : E) (hy : y ∈ U) : T y ∈ U := by
    have hCres := (hresidual y hy).2
    rw [hDC] at hCres
    apply mem_closedBall_zero_iff.mpr
    change ‖y - t⁻¹ • (C (v y) - C v₀)‖ ≤ δ
    rw [show y - t⁻¹ • (C (v y) - C v₀) = -(t⁻¹ • (C (v y) - C v₀ - t • y)) by
      rw [smul_sub t⁻¹ (C (v y) - C v₀) (t • y), smul_smul,
        inv_mul_cancel₀ ht.ne', one_smul, neg_sub], norm_neg,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have hbound := mul_le_mul_of_nonneg_left (hCres.trans
      (mul_le_mul_of_nonneg_left (hvnorm y hy) heps.le)) (inv_nonneg.mpr ht.le)
    have heq : t⁻¹ * (ε * (t * M)) = ε * M := by
      field_simp
    exact hbound.trans ((heq ▸ heps_mul.le).trans (min_le_left _ _))
  have hTc : ContinuousOn T U := continuous_id.continuousOn.sub
    (continuousOn_const.smul ((hCont.comp hvc.continuousOn hvS).sub continuousOn_const))
  let T' : C(U, U) := ⟨fun y ↦ ⟨T y, hT y y.property⟩,
    (hTc.domRestrict).subtype_mk _⟩
  obtain ⟨y, hy⟩ := hfix T'
  have hy' : T (y : E) = y := congrArg Subtype.val hy
  have hyEq : C (v y) = C v₀ := by
    have hzero : t⁻¹ • (C (v y) - C v₀) = 0 := by
      change (y : E) - t⁻¹ • (C (v y) - C v₀) = y at hy'
      simpa only [sub_sub_cancel, sub_self] using congrArg (fun z : E ↦ (y : E) - z) hy'
    rcases smul_eq_zero.mp hzero with hbad | hdone
    · exact (inv_ne_zero ht.ne' hbad).elim
    · exact sub_eq_zero.mp hdone
  refine ⟨v y, hvS y.property, hyEq, ?_⟩
  have hJres := (hresidual y y.property).1
  have hJdir : DJ (v y - v₀) ≤ -(t * k) := by
    rw [show v y - v₀ = t • (d + R y) from add_sub_cancel_left _ _,
      map_smul, smul_eq_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (hdec y y.property) ht.le
  have hJupper : J (v y) - J v₀ - DJ (v y - v₀) ≤ ε * (t * M) :=
    (le_abs_self _).trans (hJres.trans (mul_le_mul_of_nonneg_left (hvnorm y y.property) heps.le))
  have hstrict : ε * (t * M) < t * k := by
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left (heps_mul.trans_le (min_le_right _ _)) ht
  linarith

private theorem exists_mem_interior_of_mem_interior_linear_image
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set V} (hS : Convex ℝ S) (hi : (interior S).Nonempty)
    (L : V →L[ℝ] W) {w : W} (hw : w ∈ interior (L '' S)) :
    ∃ x ∈ interior S, L x = w := by
  obtain ⟨x, hx⟩ := hi
  let g (t : ℝ) := w + t • (w - L x)
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hge : ∀ᶠ t : ℝ in 𝓝 0, g t ∈ L '' S := by
    have he : L '' S ∈ 𝓝 (g 0) := by
      simpa only [g, zero_smul, add_zero] using mem_interior_iff_mem_nhds.mp hw
    exact hg.continuousAt.eventually he
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp hge
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have htb : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.le]
    exact half_lt_self hε
  obtain ⟨y, hy, hly⟩ := hb t htb
  let z := (t / (t + 1)) • x + (1 / (t + 1)) • y
  have hz : z ∈ openSegment ℝ x y := mem_openSegment_iff_div.mpr ⟨t, 1, ht, zero_lt_one, rfl⟩
  refine ⟨z, hS.openSegment_interior_self_subset_interior hx hy hz, ?_⟩
  simp only [z, map_add, map_smul, hly, g, smul_add, smul_sub, smul_smul]
  have htone : 0 < t + 1 := by positivity
  rw [show 1 / (t + 1) * t = t / (t + 1) by field_simp]
  rw [show (t / (t + 1)) • L x + ((1 / (t + 1)) • w +
      ((t / (t + 1)) • w - (t / (t + 1)) • L x)) =
      ((1 / (t + 1)) + (t / (t + 1))) • w by rw [add_smul]; abel]
  rw [← add_div, add_comm 1 t, div_self htone.ne', one_smul]

/-- The linearized endpoint and objective admit a support covector at an
actual constrained minimum. Differentiability is at the reference alone.
The endpoint map is continuous on the admissible convex domain. -/
theorem exists_linear_multiplier_of_continuous_nominal
    [FiniteDimensional ℝ E] {S : Set V} {J : V → ℝ} {C : V → E}
    {DJ : V →L[ℝ] ℝ} {DC : V →L[ℝ] E}
    (hS : Convex ℝ S) (hSnonempty : (interior S).Nonempty) (h0 : (0 : V) ∈ S)
    (hJ : HasFDerivAt J DJ 0) (hC : HasFDerivAt C DC 0) (hCont : ContinuousOn C S)
    (hopt : ∀ v ∈ S, C v = C 0 → J 0 ≤ J v) :
    ∃ (c : ℝ) (b : E →L[ℝ] ℝ), 0 ≤ c ∧ ¬ (c = 0 ∧ b = 0) ∧
      ∀ v ∈ S, 0 ≤ c * DJ v + b (DC v) := by
  let X := V × ℝ
  let K : Set X := S ×ˢ Ici 0
  let DJ₁ : X →L[ℝ] ℝ := DJ.comp (.fst ℝ V ℝ) + .snd ℝ V ℝ
  let DC₁ : X →L[ℝ] E := DC.comp (.fst ℝ V ℝ)
  let L : X →L[ℝ] (E × ℝ) := DC₁.prod DJ₁
  have hLapply (v : V) (s : ℝ) : L (v, s) = (DC v, DJ v + s) := rfl
  let T := L '' K
  have hK : Convex ℝ K := hS.prod (convex_Ici 0)
  have hK0 : (0 : X) ∈ K := ⟨h0, show (0 : ℝ) ≤ 0 from le_rfl⟩
  have hKi : (interior K).Nonempty := by
    rw [show K = S ×ˢ Ici 0 from rfl, interior_prod_eq, interior_Ici]
    exact hSnonempty.prod ⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩
  have hT : Convex ℝ T := hK.linear_image L.toLinearMap
  have hT0 : (0 : E × ℝ) ∈ T := ⟨0, hK0, map_zero L⟩
  have hnot : (0 : E × ℝ) ∉ interior T := by
    intro hTinterior
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hTinterior)
    have he : (0, -(ε/2)) ∈ Metric.ball (0 : E × ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      simp only [norm_zero, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ ε/2)]
      exact ⟨hε, half_lt_self hε⟩
    obtain ⟨d, hdK, hdL⟩ := exists_mem_interior_of_mem_interior_linear_image
      hK hKi L (hb he)
    have hdC : DC₁ d = 0 := congrArg Prod.fst hdL
    have hdJ : DJ₁ d = -(ε/2) := congrArg Prod.snd hdL
    have hLsurj : Function.Surjective L := by
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_nonempty_interior'
      exact ⟨0, interior_mono (image_subset_range _ _) hTinterior⟩
    have hDCsurj : Function.Surjective DC₁ := by
      intro y
      obtain ⟨z, hz⟩ := hLsurj (y,0)
      exact ⟨z, congrArg Prod.fst hz⟩
    obtain ⟨R, hR⟩ := DC₁.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hDCsurj)
    have hpath : Continuous (fun y : E ↦ d + R y) := continuous_const.add R.continuous
    have hdomain : ∀ᶠ y : E in 𝓝 0, d + R y ∈ K := by
      have hd' : K ∈ 𝓝 (d + R (0 : E)) := by
        simpa only [map_zero, add_zero] using mem_interior_iff_mem_nhds.mp hdK
      exact hpath.continuousAt.eventually hd'
    have hdesc : ∀ᶠ y : E in 𝓝 0, DJ₁ (d + R y) ≤ -(ε/4) := by
      have hd' : DJ₁ (d + R (0 : E)) < -(ε/4) := by rw [map_zero, add_zero, hdJ]; linarith
      exact ((DJ₁.continuous.comp hpath).continuousAt.eventually (Iio_mem_nhds hd')).mono
        fun _ h ↦ le_of_lt h
    obtain ⟨ρ, hρ, hρbound⟩ := Metric.eventually_nhds_iff_ball.mp (hdomain.and hdesc)
    let δ := ρ / 2
    have hδ : 0 < δ := half_pos hρ
    have hδsub : Metric.closedBall (0 : E) δ ⊆ Metric.ball 0 ρ :=
      Metric.closedBall_subset_ball (half_lt_self hρ)
    let J₁ (v : X) := J v.1 + v.2
    let C₁ (v : X) := C v.1
    have hJ₁ : HasFDerivAt J₁ DJ₁ (0 : X) :=
      (hJ.comp (0 : X) hasFDerivAt_fst).add hasFDerivAt_snd
    have hC₁ : HasFDerivAt C₁ DC₁ (0 : X) := hC.comp (0 : X) hasFDerivAt_fst
    have hC₁c : ContinuousOn C₁ K := hCont.comp continuous_fst.continuousOn (fun _ hw ↦ hw.1)
    have hδdesc (y : E) (hy : y ∈ Metric.closedBall (0 : E) δ) :
        DJ₁ (d + R y) ≤ -(ε/4) := (hρbound y (hδsub hy)).2
    have hδdomain (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (y : E)
        (hy : y ∈ Metric.closedBall (0 : E) δ) : (0 : X) + t • (d + R y) ∈ K := by
      have hdRy : d + R y ∈ K := (hρbound y (hδsub hy)).1
      refine hK.segment_subset hK0 hdRy ?_
      rw [segment_eq_image]
      exact ⟨t, ⟨ht.1.le, ht.2.le⟩, by simp⟩
    have hfix := brouwer_fixed_point (Metric.closedBall (0 : E) δ) (convex_closedBall 0 δ)
      (isCompact_closedBall _ _) ⟨0, Metric.mem_closedBall_self hδ.le⟩
    obtain ⟨v, hvK, hvC, hvJ⟩ := exists_eq_and_lt_of_continuous_nominal hJ₁ hC₁ hC₁c R
      hdC hR hδ (by positivity : 0 < ε/4) zero_lt_one hδdesc hδdomain hfix
    have hmin := hopt v.1 hvK.1 hvC
    change J v.1 + v.2 < J 0 + 0 at hvJ
    have hv2 : 0 ≤ v.2 := hvK.2
    linarith
  obtain ⟨q, hq, hsep⟩ := OptimalControl.exists_support_at_zero_of_notMem_interior hT hT0 hnot
  let c := q (0,1)
  let b := q.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have heval (w : E) (r : ℝ) : q (w,r) = b w + c * r := by
    have hsplit : (w,r) = (w,0) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
    nth_rw 1 [hsplit]
    simp only [map_add, map_smul, smul_eq_mul, b, c]
    change q (w,0) + r * q (0,1) = q (w,0) + q (0,1) * r
    rw [mul_comm r]
  have hc : 0 ≤ c := hsep (0,1) ⟨(0,1), ⟨h0, by simp⟩, by simp [hLapply]⟩
  refine ⟨c,b,hc, ?_, ?_⟩
  · rintro ⟨hc₀,hb₀⟩
    apply hq
    apply ContinuousLinearMap.ext
    intro x
    change q x = 0
    rw [← Prod.eta x, heval]
    simp [hc₀, hb₀]
  · intro v hv
    have h : (DC v, DJ v) ∈ T := ⟨(v,0), ⟨hv, by simp⟩, by simp [hLapply]⟩
    have hn := hsep _ h
    rw [heval] at hn
    linarith

section FiniteFamilies

open scoped RealInnerProductSpace

variable {ι W : Type*} [DecidableEq ι]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private theorem comparisonSimplex_interior_nonempty (I : Finset ι) :
    (interior (comparisonSimplex I)).Nonempty := by
  have hconv : Convex ℝ (comparisonSimplex I) := convex_convexHull ℝ _
  apply hconv.interior_nonempty_iff_affineSpan_eq_top.mpr
  rw [comparisonSimplex, affineSpan_convexHull]
  apply SetLike.coe_injective
  rw [affineSpan_insert_zero]
  have he : range (fun i : I ↦ EuclideanSpace.single i (1 : ℝ)) =
      range (EuclideanSpace.basisFun I ℝ).toBasis := by
    congr 1
    funext i
    exact (EuclideanSpace.basisFun_apply I ℝ i).symm
  rw [he, (EuclideanSpace.basisFun I ℝ).toBasis.span_eq]
  rfl

/-- A common multiplier over finite comparison families whose endpoint map is
continuous near zero and whose cost and endpoint maps are differentiable at
zero. Brouwer's theorem supplies exact nonlinear endpoint corrections. -/
theorem exists_common_normalized_multiplier_of_continuous_nominal
    (costVariation : ι → ℝ) (endpointVariation : ι → W)
    (families : ∀ I : Finset ι, ∃
      (J : EuclideanSpace ℝ I → ℝ) (C : EuclideanSpace ℝ I → W)
      (DJ : EuclideanSpace ℝ I →L[ℝ] ℝ) (DC : EuclideanSpace ℝ I →L[ℝ] W),
      (∀ᶠ v in 𝓝 0, v ∈ comparisonSimplex I → C v = C 0 → J 0 ≤ J v) ∧
      (∃ r > 0, ContinuousOn C (Metric.ball 0 r)) ∧
      HasFDerivAt J DJ 0 ∧ HasFDerivAt C DC 0 ∧
      (∀ i : I, DJ (EuclideanSpace.single i 1) = costVariation i) ∧
      (∀ i : I, DC (EuclideanSpace.single i 1) = endpointVariation i)) :
    ∃ w : ℝ × W, ‖w‖ = 1 ∧ 0 ≤ w.1 ∧
      ∀ i, 0 ≤ w.1 * costVariation i + ⟪w.2, endpointVariation i⟫ := by
  let S := Metric.sphere (0 : ℝ × W) 1 ∩ {w : ℝ × W | 0 ≤ w.1}
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const continuous_fst)
  let H (i : ι) := {w : ℝ × W | 0 ≤ w.1 * costVariation i + ⟪w.2, endpointVariation i⟫}
  have hH (i : ι) : IsClosed (H i) := isClosed_le continuous_const
    ((continuous_fst.mul continuous_const).add (continuous_snd.inner continuous_const))
  obtain ⟨w, hwS, hwH⟩ := hS.inter_iInter_nonempty H hH fun I ↦ by
    obtain ⟨J, C, DJ, DC, hopt, ⟨rc, hrc, hc⟩, hDJ, hDC, hj, he⟩ := families I
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hopt
    let δ := min (min r rc / 2) 1
    have hδ : 0 < δ := lt_min (half_pos (lt_min hr hrc)) zero_lt_one
    have hδ₁ : δ ≤ 1 := min_le_right _ _
    have hδr : δ < r := ((min_le_left _ _).trans_lt (half_lt_self (lt_min hr hrc))).trans_le
      (min_le_left _ _)
    have hδc : δ < rc := ((min_le_left _ _).trans_lt (half_lt_self (lt_min hr hrc))).trans_le
      (min_le_right _ _)
    let K := comparisonSimplex I ∩ Metric.closedBall 0 δ
    have hconv : Convex ℝ (comparisonSimplex I) := convex_convexHull ℝ _
    have hconvK : Convex ℝ K := hconv.inter (convex_closedBall _ _)
    have h0 : (0 : EuclideanSpace ℝ I) ∈ comparisonSimplex I :=
      subset_convexHull ℝ _ (mem_insert _ _)
    have hzero : (0 : EuclideanSpace ℝ I) ∈ K := ⟨h0, Metric.mem_closedBall_self hδ.le⟩
    have hKi : (interior K).Nonempty := by
      obtain ⟨x, hx⟩ := comparisonSimplex_interior_nonempty I
      let t := δ / (2 * (‖x‖ + 1))
      have ht : 0 < t := div_pos hδ (by positivity)
      have ht₁ : t < 1 := by
        apply (div_lt_iff₀ (by positivity : 0 < 2 * (‖x‖ + 1))).mpr
        linarith [norm_nonneg x]
      have hxt : t • x ∈ openSegment ℝ (0 : EuclideanSpace ℝ I) x := by
        rw [openSegment_eq_image]
        exact ⟨t, ⟨ht, ht₁⟩, by simp⟩
      have hxball : t • x ∈ Metric.ball (0 : EuclideanSpace ℝ I) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
        change δ / (2 * (‖x‖ + 1)) * ‖x‖ < δ
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖x‖ + 1))]
        exact mul_lt_mul_of_pos_left (by linarith [norm_nonneg x]) hδ
      refine ⟨t • x, ?_⟩
      rw [show K = comparisonSimplex I ∩ Metric.closedBall 0 δ from rfl, interior_inter]
      exact ⟨hconv.openSegment_self_interior_subset_interior h0 hx hxt,
        interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hxball⟩
    obtain ⟨c, b, hc₀, hcb, hineq⟩ := exists_linear_multiplier_of_continuous_nominal
      hconvK hKi hzero hDJ hDC (hc.mono fun _ hv ↦ Metric.closedBall_subset_ball hδc hv.2)
      (fun v hv ↦ hball v (Metric.closedBall_subset_ball hδr hv.2) hv.1)
    let z : ℝ × W := (c, (InnerProductSpace.toDual ℝ W).symm b)
    have hz : z ≠ 0 := by
      intro h
      apply hcb
      refine ⟨congrArg Prod.fst h, ?_⟩
      have hb : (InnerProductSpace.toDual ℝ W).symm b = 0 := congrArg Prod.snd h
      exact (InnerProductSpace.toDual ℝ W).symm.injective (by simpa only [map_zero] using hb)
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : ℝ × W := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    refine ⟨u, ⟨mem_sphere_zero_iff_norm.mpr hu, mul_nonneg (inv_nonneg.mpr hn.le) hc₀⟩, ?_⟩
    simp only [mem_iInter]
    intro i hi
    let e := EuclideanSpace.single (⟨i, hi⟩ : I) (1 : ℝ)
    have hs : e ∈ comparisonSimplex I :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self (⟨i, hi⟩ : I)))
    have hseg : δ • e ∈ segment ℝ (0 : EuclideanSpace ℝ I) e := by
      rw [segment_eq_image]
      exact ⟨δ, ⟨hδ.le, hδ₁⟩, by simp⟩
    have hnorm : ‖δ • e‖ ≤ δ := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      simp [e]
    have hk : δ • e ∈ K := ⟨hconv.segment_subset h0 hs hseg, mem_closedBall_zero_iff.mpr hnorm⟩
    have hle := hineq (δ • e) hk
    simp only [map_smul, smul_eq_mul] at hle
    rw [hj ⟨i, hi⟩, he ⟨i, hi⟩] at hle
    have hp : 0 ≤ c * costVariation i + b (endpointVariation i) := by
      apply nonneg_of_mul_nonneg_right _ hδ
      linarith only [hle, show δ * (c * costVariation i + b (endpointVariation i)) =
        c * (δ * costVariation i) + δ * b (endpointVariation i) by ring]
    have hu' : 0 ≤ ‖z‖⁻¹ * (c * costVariation i + b (endpointVariation i)) :=
      mul_nonneg (inv_nonneg.mpr hn.le) hp
    change 0 ≤ (‖z‖⁻¹ * c) * costVariation i +
      ⟪‖z‖⁻¹ • (InnerProductSpace.toDual ℝ W).symm b, endpointVariation i⟫
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    nlinarith only [hu', show (‖z‖⁻¹ * c) * costVariation i +
      ‖z‖⁻¹ * b (endpointVariation i) = ‖z‖⁻¹ *
        (c * costVariation i + b (endpointVariation i)) by ring]
  exact ⟨w, mem_sphere_zero_iff_norm.mp hwS.1, hwS.2, fun i ↦ mem_iInter.mp hwH i⟩

end FiniteFamilies

end EndpointFamily

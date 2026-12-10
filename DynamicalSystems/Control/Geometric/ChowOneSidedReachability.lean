/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Control.Geometric.ChowBoundedReachability
public import DynamicalSystems.Control.Geometric.MultiFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Small-time steering by positive generator flows

A positively spanning finite family of generator velocities allows local steering with positive
unit-axis controls. The construction centers a flow composition at small strictly positive times
whose first-order displacement vanishes. A quantitative inverse theorem supplies a neighborhood
of exact endpoints while keeping every duration nonnegative.
-/

@[expose] public section

open Set Filter
open scoped Topology BigOperators NNReal

namespace ChowOrbit

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}

/-- The available controls are zero and the positive unit coordinate axes. -/
def forwardAxisControls (m : ℕ) : Set (Fin m → ℝ) :=
  {u | u = 0 ∨ ∃ i, u = Pi.single i 1}

/-- The linearization of the endpoint map in the individual flow durations. -/
noncomputable def generatorFrameMap (f : Fin m → X → X) (x : X) : (Fin m → ℝ) →L[ℝ] X :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (f i x)

@[simp] theorem generatorFrameMap_apply (f : Fin m → X → X) (x : X) (p : Fin m → ℝ) :
    generatorFrameMap f x p = ∑ i, p i • f i x := by
  simp [generatorFrameMap]

/-- At the given state, nonnegative combinations of the available velocities fill the space. -/
def PositivelySpansAt (f : Fin m → X → X) (x : X) : Prop :=
  ∀ v : X, ∃ a : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ generatorFrameMap f x a = v

theorem PositivelySpansAt.surjective {f : Fin m → X → X} {x : X}
    (h : PositivelySpansAt f x) : Function.Surjective (generatorFrameMap f x) := by
  intro v
  obtain ⟨a, _, ha⟩ := h v
  exact ⟨a, ha⟩

/-- Positive spanning supplies strictly positive times with zero first-order displacement. -/
theorem PositivelySpansAt.exists_positive_balance {f : Fin m → X → X} {x : X}
    (h : PositivelySpansAt f x) :
    ∃ a : Fin m → ℝ, (∀ i, 0 < a i) ∧ generatorFrameMap f x a = 0 := by
  let e : Fin m → ℝ := fun _ ↦ 1
  obtain ⟨b, hb, hbal⟩ := h (-generatorFrameMap f x e)
  refine ⟨e + b, fun i ↦ ?_, ?_⟩
  · change 0 < 1 + b i
    linarith [hb i]
  · rw [map_add, hbal, add_neg_cancel]

/-- A linear functional that is nondecreasing along every admissible velocity is
nondecreasing along each finite controlled path. -/
theorem ControlledPath.le_linearFunctional {f : Fin m → X → X} {U : Set (Fin m → ℝ)}
    {T : ℝ} {x y : X} (h : ControlledPath f U T x y) (ℓ : X →L[ℝ] ℝ)
    (hℓ : ∀ u ∈ U, ∀ z, 0 ≤ ℓ (controlledField f u z)) : ℓ x ≤ ℓ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hseg ih =>
    obtain ⟨hS, u, γ, hu, hγ₀, hγS, hγ⟩ := hseg
    have hder t (ht : t ∈ Icc 0 _) :
        HasDerivAt (ℓ ∘ γ) (ℓ (controlledField f u (γ t))) t :=
      ℓ.hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have hcont : ContinuousOn (ℓ ∘ γ) (Icc 0 _) :=
      fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 _) hcont
      (fun t ht ↦ (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hder t (interior_subset ht)).deriv]; exact hℓ u hu (γ t))
    have hh := hmono (left_mem_Icc.mpr hS) (right_mem_Icc.mpr hS) hS
    exact ih.trans (by simpa only [Function.comp_apply, hγ₀, hγS] using hh)

variable [CompleteSpace X]

private theorem eventually_forwardFlow_segment {f : Fin m → X → X} {x : X} (i : Fin m)
    (hi : ContDiffAt ℝ 1 (f i) x) :
    ∀ᶠ p : ℝ × X in 𝓝 ((0 : ℝ), x), 0 ≤ p.1 →
      ControlledSegment f (forwardAxisControls m) p.1 p.2 (localFlow hi p.1 p.2) := by
  let d := getLocalFlowData hi
  have ht : Ioo (-d.ε) d.ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith [d.hε]) d.hε
  have hx : Metric.ball x d.r ∈ 𝓝 x := Metric.ball_mem_nhds x d.hr
  filter_upwards [prod_mem_nhds ht hx] with p hp hnonneg
  have hnear : p.2 ∈ Metric.closedBall x d.r := Metric.ball_subset_closedBall hp.2
  refine ⟨hnonneg, Pi.single i 1, fun t ↦ localFlow hi t p.2,
    Or.inr ⟨i, rfl⟩, d.ϕ_zero p.2 hnear, rfl, ?_⟩
  intro t h
  have ht' : t ∈ Ioo (-d.ε) d.ε :=
    ⟨by linarith [h.1, d.hε], h.2.trans_lt hp.1.2⟩
  rw [controlledField_single, one_smul]
  exact d.ϕ_hasDerivAt t ht' p.2 hnear

private theorem eventually_forwardComposition_path {f : Fin m → X → X} {x : X}
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) x) (l : List (Fin m)) :
    ∀ᶠ p : (Fin m → ℝ) × X in 𝓝 0, (∀ i, 0 ≤ p.1 i) →
      ControlledPath f (forwardAxisControls m) (l.map p.1).sum
        (x + p.2) (localFlowCompose hf (ContinuousLinearMap.id ℝ X) l p) := by
  let E := localFlowCompose hf (ContinuousLinearMap.id ℝ X)
  induction l with
  | nil =>
    exact Eventually.of_forall fun p _ ↦ by
      simpa only [List.map_nil, List.sum_nil, localFlowCompose, ContinuousLinearMap.id_apply] using
        (ControlledPath.refl (f := f) (U := forwardAxisControls m) (x + p.2))
  | cons i l hl =>
    let W : ((Fin m → ℝ) × X) → ℝ × X := fun p ↦ (p.1 i, E l p)
    have hW : Tendsto W (𝓝 0) (𝓝 ((0 : ℝ), x)) := by
      have hw : ContinuousAt W 0 :=
        ((flowTimeCoordinate (Y := X) i).continuous.continuousAt).prodMk
          (localFlowCompose_hasStrictFDerivAt hf (ContinuousLinearMap.id ℝ X) l).continuousAt
      have hw₀ : W 0 = (0, x) := by simp [W, E]
      simpa only [hw₀] using hw.tendsto
    filter_upwards [hl, hW.eventually (eventually_forwardFlow_segment i (hf i))] with p hp hs hpos
    have hstep := (hp hpos).tail (hs (hpos i))
    simpa only [E, localFlowCompose, List.map_cons, List.sum_cons, add_comm] using hstep

private theorem scaled_closedBall_mem {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {a t : A} {r h : ℝ} (hh : 0 < h) (ht : t ∈ Metric.closedBall (h • a) (h * r)) :
    h⁻¹ • t ∈ Metric.closedBall a r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at ht ⊢
  have he : h⁻¹ • t - a = h⁻¹ • (t - h • a) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  calc
    _ ≤ h⁻¹ * (h * r) := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hh.le)
    _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]

/-- A positively spanning family steers every pair of states in a neighborhood in any prescribed
positive time. Each pulse uses a positive unit axis, and zero control fills the remaining time. -/
theorem locally_controllable_in_time_of_positivelySpansAt (f : Fin m → X → X) (x : X)
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) x) (hpos : PositivelySpansAt f x)
    {T : ℝ} (hT : 0 < T) {U : Set (Fin m → ℝ)} (hU : forwardAxisControls m ⊆ U) :
    ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s, ControlledPath f U T y z := by
  classical
  let A := Fin m → ℝ
  let P := A × X
  let l := List.finRange m
  let ι := ContinuousLinearMap.id ℝ X
  let E := localFlowCompose hf ι l
  let D := localFlowComposeLinear (fun i ↦ f i x) ι l
  let L := generatorFrameMap f x
  have hD (v : A) : D (v, 0) = L v := by
    simp only [D, localFlowComposeLinear_apply, l, ← List.ofFn_eq_map, List.sum_ofFn, ι,
      ContinuousLinearMap.id_apply, add_zero, L, generatorFrameMap_apply]
  have hEs : HasStrictFDerivAt E D 0 := localFlowCompose_hasStrictFDerivAt hf ι l
  have hE₀ : E 0 = x := localFlowCompose_zero hf ι l
  have hSurj : L.range = ⊤ := LinearMap.range_eq_top.mpr hpos.surjective
  let L' := L.nonlinearRightInverseOfSurjective hSurj
  have hL' : 0 < L'.nnnorm := L.nonlinearRightInverseOfSurjective_nnnorm_pos hSurj
  let c : ℝ≥0 := L'.nnnorm⁻¹ / 2
  have hc : 0 < c := by simp [c, inv_pos, hL']
  let C := (L'.nnnorm : ℝ)⁻¹ - (c : ℝ)
  have hC : 0 < C := by
    have hh : 0 < ((L'.nnnorm : ℝ)⁻¹) := inv_pos.mpr (by exact_mod_cast hL')
    dsimp [C, c]
    linarith
  obtain ⟨S, hS, hApprox⟩ := hEs.approximates_deriv_on_nhds (Or.inr hc)
  have hTime : ∀ᶠ p : P in 𝓝 0, (l.map p.1).sum < T := by
    have hcont : Continuous (fun p : P ↦ (l.map p.1).sum) := by
      simp only [l, ← List.ofFn_eq_map, List.sum_ofFn]
      exact continuous_finsetSum _ fun i _ ↦ (flowTimeCoordinate (Y := X) i).continuous
    have hzero : (l.map (0 : A)).sum = 0 := by
      simp [l, ← List.ofFn_eq_map, List.sum_ofFn, A]
    exact hcont.continuousAt.eventually
      (Iio_mem_nhds (by simpa only [Prod.fst_zero, hzero] using hT))
  have hReach : ∀ᶠ p : P in 𝓝 0, (∀ i, 0 ≤ p.1 i) →
      ControlledPath f (forwardAxisControls m) T (x + p.2) (E p) := by
    filter_upwards [eventually_forwardComposition_path hf l, hTime] with p hp ht hnonneg
    exact (hp hnonneg).extend (Or.inl rfl) ht.le
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hS hReach)
  obtain ⟨a, ha, habal⟩ := hpos.exists_positive_balance
  have hpa : ∀ᶠ p : A in 𝓝 a, ∀ i, 0 < p i := by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds (ha i))
  obtain ⟨r₀, hr₀, hposBall⟩ := Metric.mem_nhds_iff.mp hpa
  let r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  let J : ℝ →L[ℝ] P := ((ContinuousLinearMap.id ℝ ℝ).smulRight a).prod 0
  have hJ (h : ℝ) : J h = (h • a, 0) := rfl
  have hDJ : D.comp J = 0 := by
    apply ContinuousLinearMap.ext
    intro h
    change D (J h) = 0
    rw [hJ, hD, map_smul, habal, smul_zero]
  have hcenter : HasFDerivAt (fun h : ℝ ↦ E (h • a, 0)) (0 : ℝ →L[ℝ] X) 0 := by
    have hD₀ : HasFDerivAt E D (J (0 : ℝ)) := by
      rw [map_zero]
      exact hEs.hasFDerivAt
    have hd := hD₀.comp 0 J.hasFDerivAt
    change HasFDerivAt (E ∘ J) 0 0
    rw [← hDJ]
    exact hd
  have hcenterSmall : ∀ᶠ h : ℝ in 𝓝 0, ‖E (h • a, 0) - x‖ ≤ (C * r / 4) * ‖h‖ := by
    have hd := hcenter.isLittleO.def (show 0 < C * r / 4 by positivity)
    have hh₀ : E ((0 : ℝ) • a, 0) = x := by
      rw [zero_smul]
      exact hE₀
    simpa only [sub_zero, zero_apply, hh₀] using hd
  have hn : ∀ᶠ h : ℝ in 𝓝 0, ‖h‖ * (‖a‖ + r) < δ := by
    have hcont : Continuous (fun h : ℝ ↦ ‖h‖ * (‖a‖ + r)) := continuous_norm.mul_const _
    exact hcont.continuousAt.eventually (Iio_mem_nhds (by simpa using hδ))
  have hhgt : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hh, hn, hcenterSmall⟩ := (hhgt.and
    ((hn.and hcenterSmall).filter_mono nhdsWithin_le_nhds)).exists
  let b := h • a
  let ρ := h * r
  let R := C * ρ
  have hρ : 0 < ρ := mul_pos hh hr
  have hR : 0 < R := mul_pos hC hρ
  have hbound (v : A) (hv : v ∈ Metric.closedBall b ρ) : ‖v‖ < δ := by
    have hv' : ‖v - b‖ ≤ ρ := by
      rw [← dist_eq_norm]
      exact hv
    calc
      ‖v‖ = ‖(v - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - b‖ + ‖b‖ := norm_add_le _ _
      _ ≤ ρ + ‖b‖ := add_le_add_left hv' _
      _ = ‖h‖ * (‖a‖ + r) := by
        simp only [ρ, b, norm_smul, Real.norm_of_nonneg hh.le]
        ring
      _ < δ := hn
  have hnonneg (v : A) (hv : v ∈ Metric.closedBall b ρ) (i : Fin m) : 0 ≤ v i := by
    have hs := scaled_closedBall_mem hh hv
    have hi := hposBall (Metric.closedBall_subset_ball (half_lt_self hr₀) hs) i
    exact le_of_lt (by
      have hh' : 0 < h⁻¹ := inv_pos.mpr hh
      exact pos_of_mul_pos_right hi hh'.le)
  have hprod (v : A) (hv : v ∈ Metric.closedBall b ρ) (y : X) (hy : ‖y‖ < δ) :
      (v, y) ∈ Metric.ball (0 : P) δ := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨hbound v hv, hy⟩
  have hbb : b ∈ Metric.closedBall b ρ := Metric.mem_closedBall_self hρ.le
  have hcont : ContinuousAt (fun y : X ↦ E (b, y)) 0 := by
    have hmem : (b, (0 : X)) ∈ Metric.ball (0 : P) δ :=
      hprod b hbb 0 (by simpa using hδ)
    have hSS : S ∈ 𝓝 (b, (0 : X)) :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) (fun _ hp ↦ (hball hp).1)
    have hcb : ContinuousAt E (b, 0) :=
      (continuousWithinAt_iff_continuousAt hSS).mp
        (hApprox.continuousOn _ (mem_of_mem_nhds hSS))
    exact hcb.comp (continuousAt_const.prodMk continuousAt_id)
  have hcenterR : dist (E (b, 0)) x ≤ R / 4 := by
    rw [dist_eq_norm]
    calc
      ‖E (b, 0) - x‖ ≤ (C * r / 4) * ‖h‖ := hcenterSmall
      _ = R / 4 := by
        rw [Real.norm_of_nonneg hh.le]
        dsimp [R, ρ]
        ring
  let s := {y : X | ‖y - x‖ < δ ∧
    dist (E (b, y - x)) (E (b, 0)) < R / 4 ∧ dist y x < R / 4}
  have hs : s ∈ 𝓝 x := by
    have hrR : 0 < R / 4 := by positivity
    have hstart : ∀ᶠ y : X in 𝓝 x, ‖y - x‖ < δ := by
      have hb : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x δ := Metric.ball_mem_nhds x hδ
      exact hb.mono fun y hy ↦ by
        rw [← dist_eq_norm]
        exact hy
    have hc' : ContinuousAt (fun y : X ↦ E (b, y - x)) x := by
      apply hcont.comp_of_eq (continuousAt_id.sub continuousAt_const)
      simp
    have hperturb : ∀ᶠ y : X in 𝓝 x, dist (E (b, y - x)) (E (b, 0)) < R / 4 := by
      have hb₀ : E (b, x - x) = E (b, 0) := by rw [sub_self]
      have hb : ∀ᶠ z in 𝓝 (E (b, x - x)), z ∈ Metric.ball (E (b, 0)) (R / 4) := by
        rw [hb₀]
        exact Metric.ball_mem_nhds _ hrR
      exact hc'.eventually hb
    exact hstart.and (hperturb.and (Metric.ball_mem_nhds x hrR))
  refine ⟨s, hs, fun y hy z hz ↦ ?_⟩
  let E' : A → X := fun v ↦ E (v, y - x)
  have hE' : ApproximatesLinearOn E' L (Metric.closedBall b ρ) c := by
    intro v hv u hu
    have hh' := hApprox (v, y - x) (hball (hprod v hv _ hy.1)).1
      (u, y - x) (hball (hprod u hu _ hy.1)).1
    simpa only [Prod.mk_sub_mk, sub_self, hD, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _), E'] using hh'
  have hz' : z ∈ Metric.closedBall (E' b) R := by
    rw [Metric.mem_closedBall]
    have h1 := dist_triangle z x (E (b, 0))
    have h2 := dist_triangle z (E (b, 0)) (E' b)
    have h3 := hy.2.1
    change dist (E' b) (E (b, 0)) < R / 4 at h3
    rw [dist_comm (E' b)] at h3
    rw [dist_comm x] at h1
    linarith [hz.2.2, hcenterR, hR]
  obtain ⟨v, hv, heq⟩ := hE'.surjOn_closedBall_of_nonlinearRightInverse L' hρ.le Subset.rfl hz'
  have hres := (hball (hprod v hv _ hy.1)).2 (hnonneg v hv)
  have hp : x + (v, y - x).2 = y := by change x + (y - x) = y; abel
  rw [hp, show E (v, y - x) = z from heq] at hres
  exact hres.mono hU

omit [CompleteSpace X] in
private theorem ControlledPath.map_forwardAxes {n : ℕ} {f : Fin m → X → X}
    {U : Set (Fin m → ℝ)} (u : Fin n → Fin m → ℝ) (h0 : 0 ∈ U) (hu : ∀ i, u i ∈ U)
    {T : ℝ} {x y : X}
    (h : ControlledPath (fun i ↦ controlledField f (u i)) (forwardAxisControls n) T x y) :
    ControlledPath f U T x y := by
  induction h with
  | refl x => exact .refl x
  | tail _ hseg ih =>
    obtain ⟨hS, v, γ, hv, hγ₀, hγS, hder⟩ := hseg
    rcases hv with rfl | ⟨i, rfl⟩
    · exact ih.tail ⟨hS, 0, γ, h0, hγ₀, hγS, fun t ht ↦ by
        simpa only [controlledField_zero] using hder t ht⟩
    · exact ih.tail ⟨hS, u i, γ, hu i, hγ₀, hγS, fun t ht ↦ by
        simpa only [controlledField_single, one_smul] using hder t ht⟩

/-- An arbitrary restricted set with a zero control admits local timed steering if some finite
list of allowed control values gives positively spanning velocities at the reference state. -/
theorem locally_controllable_in_time_of_positivelySpanningControls {n : ℕ}
    (f : Fin m → X → X) (x : X) (hf : ∀ i, ContDiffAt ℝ 1 (f i) x)
    {U : Set (Fin m → ℝ)} (h0 : 0 ∈ U) (u : Fin n → Fin m → ℝ) (hu : ∀ i, u i ∈ U)
    (hpos : PositivelySpansAt (fun i ↦ controlledField f (u i)) x) {T : ℝ} (hT : 0 < T) :
    ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s, ControlledPath f U T y z := by
  have hc : ∀ i, ContDiffAt ℝ 1 (controlledField f (u i)) x := by
    intro i
    exact ContDiffAt.sum fun j _ ↦ ContDiffAt.const_smul (u i j) (hf j)
  obtain ⟨s, hs, hpath⟩ :=
    locally_controllable_in_time_of_positivelySpansAt _ x hc hpos hT Subset.rfl
  exact ⟨s, hs, fun y hy z hz ↦ (hpath y hy z hz).map_forwardAxes u h0 hu⟩

end ChowOrbit

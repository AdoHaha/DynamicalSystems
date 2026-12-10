/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Control.Geometric.Chow
public import DynamicalSystems.Control.Geometric.FlowRegularity
public import DynamicalSystems.Control.Geometric.FlowTransport
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import DynamicalSystems.Control.Geometric.VariationalEquation
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Signed local flow orbits and their tangent directions

Signed integral-curve segments generate the reachable relation. Local endpoint
families have a linear space of velocities at each state. Conjugating these
families by a generator flow transports these velocities, so differentiation
of the pullback produces Lie-bracket directions in the reachable tangent space.
-/

@[expose] public section

open Set Filter Function Relation
open scoped Topology ContDiff

namespace ChowOrbit

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}

/-- A signed integral-curve segment of one generating field. -/
def Segment (f : Fin m → X → X) (x y : X) : Prop :=
  ∃ (i : Fin m) (T : ℝ) (γ : ℝ → X),
    γ 0 = x ∧ γ T = y ∧ ∀ t ∈ Set.uIcc 0 T, HasDerivAt γ (f i (γ t)) t

private theorem segment_symm {f : Fin m → X → X} {x y : X} (h : Segment f x y) :
    Segment f y x := by
  obtain ⟨i, T, γ, h₀, hT, hd⟩ := h
  refine ⟨i, -T, fun t ↦ γ (t + T), by simpa, by simpa, ?_⟩
  intro t ht
  have ht' : t + T ∈ Set.uIcc 0 T := by
    rw [Set.mem_uIcc] at ht ⊢
    obtain (h | h) := ht <;> first | left; constructor <;> linarith [h.1, h.2] |
      right; constructor <;> linarith [h.1, h.2]
  simpa only [one_smul, Function.comp_def, id_eq] using
    (hd (t + T) ht').scomp t ((hasDerivAt_id t).add_const T)

/-- A finite chain of signed segments is equivalent to the indexed trajectory description. -/
theorem reachable_iff_reflTransGen {f : Fin m → X → X} {x y : X} :
    y ∈ reachableByPiecewiseConstant f x ↔ ReflTransGen (Segment f) x y := by
  constructor
  · rintro ⟨n, pts, idx, h₀, hlast, hs⟩
    rw [← h₀, ← hlast]
    clear h₀ hlast
    induction n with
    | zero =>
      have he : (0 : Fin 1) = Fin.last 0 := Subsingleton.elim _ _
      rw [← he]
    | succ n ih =>
      apply ReflTransGen.tail
        (b := pts (Fin.last n).castSucc)
      · exact ih (fun i ↦ pts i.castSucc) (fun i ↦ idx i.castSucc) fun i ↦ by
          simpa only [Fin.succ_castSucc] using hs i.castSucc
      · obtain ⟨T, γ, h⟩ := hs (Fin.last n)
        exact ⟨idx (Fin.last n), T, γ, by simpa only [Fin.succ_last] using h⟩
  · intro h
    induction h with
    | refl => exact self_mem_reachableByPiecewiseConstant f x
    | @tail y z _ hs h =>
      obtain ⟨n, pts, idx, h₀, hlast, hpts⟩ := h
      obtain ⟨j, T, γ, hy, hz, hd⟩ := hs
      refine ⟨n + 1, Fin.snoc pts z, Fin.snoc idx j, by simpa, by simp, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · exact ⟨T, γ, by simpa only [Fin.snoc_castSucc, hlast] using hy,
          by simpa only [Fin.succ_last, Fin.snoc_last] using hz, by simpa using hd⟩
      · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hpts k

/-- Concatenation of signed trajectories preserves reachability. -/
theorem reachable_trans {f : Fin m → X → X} {x y z : X}
    (hxy : y ∈ reachableByPiecewiseConstant f x) (hyz : z ∈ reachableByPiecewiseConstant f y) :
    z ∈ reachableByPiecewiseConstant f x :=
  reachable_iff_reflTransGen.mpr
    ((reachable_iff_reflTransGen.mp hxy).trans (reachable_iff_reflTransGen.mp hyz))

/-- The signed-time orbit relation is symmetric. -/
theorem reachable_symm {f : Fin m → X → X} {x y : X}
    (hxy : y ∈ reachableByPiecewiseConstant f x) : x ∈ reachableByPiecewiseConstant f y := by
  apply reachable_iff_reflTransGen.mpr
  have hc := reachable_iff_reflTransGen.mp hxy
  clear hxy
  induction hc with
  | refl => exact ReflTransGen.refl
  | tail _ hs h => exact (ReflTransGen.single (segment_symm hs)).trans h

/-- The derivative of a variation with time velocity `v` and identity spatial derivative. -/
noncomputable def variationDerivative (v : X) : ℝ × X →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ ℝ X).smulRight v + ContinuousLinearMap.snd ℝ ℝ X

@[simp]
theorem variationDerivative_apply (v : X) (p : ℝ × X) :
    variationDerivative v p = p.1 • v + p.2 := by
  simp [variationDerivative]

/-- A local family based at `x` that maps every nearby starting state to its signed orbit. -/
def IsVariation (f : Fin m → X → X) (x v : X) (F : ℝ × X → X) : Prop :=
  F (0, x) = x ∧ HasStrictFDerivAt F (variationDerivative v) (0, x) ∧
    ∀ᶠ p in 𝓝 (0, x), F p ∈ reachableByPiecewiseConstant f p.2

/-- The velocities at `x` of local endpoint families of signed trajectories form a subspace. -/
def tangentSubmodule (f : Fin m → X → X) (x : X) : Submodule ℝ X where
  carrier := {v | ∃ F, IsVariation f x v F}
  zero_mem' := by
    refine ⟨Prod.snd, rfl, ?_, Eventually.of_forall fun p ↦
      self_mem_reachableByPiecewiseConstant f p.2⟩
    apply (ContinuousLinearMap.snd ℝ ℝ X).hasStrictFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro p
    simp
  add_mem' := by
    rintro u v ⟨F, hF₀, hDF, hRF⟩ ⟨G, hG₀, hDG, hRG⟩
    let H : ℝ × X → ℝ × X := fun p ↦ (p.1, G p)
    have hH₀ : H (0, x) = (0, x) := Prod.ext rfl hG₀
    have hDH : HasStrictFDerivAt H
        ((ContinuousLinearMap.fst ℝ ℝ X).prod (variationDerivative v)) (0, x) :=
      (ContinuousLinearMap.fst ℝ ℝ X).hasStrictFDerivAt.prodMk hDG
    refine ⟨F ∘ H, by simp only [Function.comp_apply, hH₀, hF₀], ?_, ?_⟩
    · have hDF' : HasStrictFDerivAt F (variationDerivative u) (H (0, x)) := by
        simpa only [hH₀] using hDF
      have hd := hDF'.comp ((0 : ℝ), x) hDH
      apply hd.congr_fderiv
      apply ContinuousLinearMap.ext
      intro p
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', variationDerivative_apply, smul_add]
      abel
    · have ht : Tendsto H (𝓝 (0, x)) (𝓝 (0, x)) := by
        simpa only [hH₀] using hDH.continuousAt.tendsto
      filter_upwards [hRG, ht.eventually hRF] with p hp hq
      exact reachable_trans hp hq
  smul_mem' := by
    rintro c u ⟨F, hF₀, hDF, hRF⟩
    let A : ℝ × X →L[ℝ] ℝ × X :=
      (c • ContinuousLinearMap.fst ℝ ℝ X).prod (ContinuousLinearMap.snd ℝ ℝ X)
    have hA₀ : A (0, x) = (0, x) := by simp [A]
    refine ⟨F ∘ A, by simp only [Function.comp_apply, hA₀, hF₀], ?_, ?_⟩
    · have hDF' : HasStrictFDerivAt F (variationDerivative u) (A (0, x)) := by
        simpa only [hA₀] using hDF
      have hd := hDF'.comp ((0 : ℝ), x) A.hasStrictFDerivAt
      apply hd.congr_fderiv
      apply ContinuousLinearMap.ext
      intro p
      simp [A, smul_smul, mul_comm]
    · have ht : Tendsto A (𝓝 (0, x)) (𝓝 (0, x)) := by
        simpa only [hA₀] using (A.continuous.continuousAt (x := ((0 : ℝ), x))).tendsto
      exact ht.eventually hRF

variable [CompleteSpace X]

/-- Small generator flows are actual signed trajectories for every nearby starting state. -/
theorem eventually_localFlow_reachable {f : Fin m → X → X} {x : X} (i : Fin m)
    (hi : ContDiffAt ℝ 1 (f i) x) :
    ∀ᶠ p : ℝ × X in 𝓝 (0, x), localFlow hi p.1 p.2 ∈ reachableByPiecewiseConstant f p.2 := by
  let d := getLocalFlowData hi
  have ht : Ioo (-d.ε) d.ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith [d.hε]) d.hε
  have hx : Metric.ball x d.r ∈ 𝓝 x := Metric.ball_mem_nhds x d.hr
  filter_upwards [prod_mem_nhds ht hx] with p hp
  rcases hp with ⟨hp₁, hp₂⟩
  have hp₂' : p.2 ∈ Metric.closedBall x d.r := Metric.ball_subset_closedBall hp₂
  apply reachable_iff_reflTransGen.mpr
  apply ReflTransGen.single
  refine ⟨i, p.1, fun t ↦ localFlow hi t p.2, d.ϕ_zero p.2 hp₂', rfl, ?_⟩
  intro t ht
  have ht' : t ∈ Ioo (-d.ε) d.ε := by
    rw [Set.mem_uIcc] at ht
    obtain (h | h) := ht <;> constructor <;> linarith [h.1, h.2, hp₁.1, hp₁.2, d.hε]
  exact d.ϕ_hasDerivAt t ht' p.2 hp₂'

/-- Each generator itself provides a velocity of a reachable family. -/
theorem generator_mem_tangentSubmodule {f : Fin m → X → X} {x : X} (i : Fin m)
    (hi : ContDiffAt ℝ 1 (f i) x) : f i x ∈ tangentSubmodule f x := by
  refine ⟨fun p ↦ localFlow hi p.1 p.2, localFlow_zero_apply _ _ hi, ?_,
    eventually_localFlow_reachable i hi⟩
  simpa only [variationDerivative, add_comm] using flowStrictFDerivAt hi

/-- Conjugating a local endpoint variation computes its pulled-back derivative and
transports neighborhood properties of the three legs of the construction. -/
theorem conjugate_variation {x : X} {F : X → X} {A : X ≃L[ℝ] X}
    (hDF : HasStrictFDerivAt F A.toContinuousLinearMap x)
    {v : X} {G : ℝ × X → X} (hG₀ : G (0, F x) = F x)
    (hDG : HasStrictFDerivAt G (variationDerivative v) (0, F x)) :
    let J := hDF.localInverse F A x
    let B : ℝ × X → ℝ × X := fun p ↦ (p.1, F p.2)
    (J ∘ G ∘ B) (0, x) = x ∧
      HasStrictFDerivAt (J ∘ G ∘ B) (variationDerivative (A.symm v)) (0, x) ∧
      Tendsto B (𝓝 (0, x)) (𝓝 (0, F x)) ∧
      Tendsto (G ∘ B) (𝓝 (0, x)) (𝓝 (F x)) := by
  let J := hDF.localInverse F A x
  let B : ℝ × X → ℝ × X := fun p ↦ (p.1, F p.2)
  have hB₀ : B (0, x) = (0, F x) := rfl
  have hJB : J (F x) = x := hDF.localInverse_apply_image
  have hH₀ : (G ∘ B) (0, x) = F x := by simp only [Function.comp_apply, hB₀, hG₀]
  have hFsp := hDF.comp ((0 : ℝ), x) (ContinuousLinearMap.snd ℝ ℝ X).hasStrictFDerivAt
  have hDB : HasStrictFDerivAt B
      ((ContinuousLinearMap.fst ℝ ℝ X).prod
        (A.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ X))) (0, x) :=
    (ContinuousLinearMap.fst ℝ ℝ X).hasStrictFDerivAt.prodMk hFsp
  have hDG' : HasStrictFDerivAt G (variationDerivative v) (B (0, x)) := hDG
  have hDH := hDG'.comp ((0 : ℝ), x) hDB
  have hDJ : HasStrictFDerivAt J A.symm.toContinuousLinearMap ((G ∘ B) (0, x)) := by
    simpa only [hH₀] using hDF.to_localInverse
  refine ⟨?_, ?_, ?_⟩
  · change J ((G ∘ B) (0, x)) = x
    rw [hH₀, hJB]
  · apply (hDJ.comp ((0 : ℝ), x) hDH).congr_fderiv
    apply ContinuousLinearMap.ext
    intro p
    simp
  · have hTB : Tendsto B (𝓝 (0, x)) (𝓝 (0, F x)) := hDB.continuousAt.tendsto
    have hTH : Tendsto (G ∘ B) (𝓝 (0, x)) (𝓝 (F x)) := by
      rw [← hH₀]
      exact hDH.continuousAt.tendsto
    exact ⟨hTB, hTH⟩

/-- A locally invertible map within the signed orbits pulls a reachable velocity back. -/
theorem inverse_apply_mem_tangentSubmodule {f : Fin m → X → X} {x : X} {F : X → X}
    {A : X ≃L[ℝ] X} (hDF : HasStrictFDerivAt F A.toContinuousLinearMap x)
    (hRF : ∀ᶠ y in 𝓝 x, F y ∈ reachableByPiecewiseConstant f y)
    {v : X} (hv : v ∈ tangentSubmodule f (F x)) :
    A.symm v ∈ tangentSubmodule f x := by
  obtain ⟨G, hG₀, hDG, hRG⟩ := hv
  obtain ⟨h₀, hD, hTB, hTH⟩ := conjugate_variation hDF hG₀ hDG
  let J := hDF.localInverse F A x
  let B : ℝ × X → ℝ × X := fun p ↦ (p.1, F p.2)
  refine ⟨J ∘ G ∘ B, h₀, hD, ?_⟩
  have hRJ : ∀ᶠ y in 𝓝 (F x), J y ∈ reachableByPiecewiseConstant f y := by
    filter_upwards [hDF.localInverse_tendsto.eventually hRF, hDF.eventually_right_inverse]
      with y hy hJy
    apply reachable_symm
    change F (J y) ∈ reachableByPiecewiseConstant f (J y) at hy
    change F (J y) = y at hJy
    rwa [hJy] at hy
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually hRF,
    hTB.eventually hRG, hTH.eventually hRJ] with p hp hq hr
  exact reachable_trans hp (reachable_trans hq hr)
variable [FiniteDimensional ℝ X]

/-- Pullbacks by the small local flow of a generator belong to the reachable tangent space. -/
theorem eventually_pullback_mem_tangentSubmodule {f : Fin m → X → X} {x : X} (i : Fin m)
    (hi : ContDiffAt ℝ 1 (f i) x) (g : X → X)
    (hg : ∀ y, g y ∈ tangentSubmodule f y) :
    ∀ᶠ t : ℝ in 𝓝 0,
      VectorField.pullback ℝ (localFlow hi t) g x ∈ tangentSubmodule f x := by
  have hdiff : ∀ᶠ t : ℝ in 𝓝 0,
      ContDiffAt ℝ 1 (localFlow hi t) x := by
    have ht : Tendsto (fun t : ℝ ↦ (t, x)) (𝓝 0) (𝓝 (0, x)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually (eventually_contDiffAt_localFlow_joint hi)] with t h
    exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hreach : ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ y in 𝓝 x,
      localFlow hi t y ∈ reachableByPiecewiseConstant f y := by
    have he := eventually_localFlow_reachable i hi
    rw [nhds_prod_eq] at he
    exact he.curry
  filter_upwards [hdiff, hreach, eventually_isInvertible_fderiv_localFlow hi] with t hd hr hinv
  obtain ⟨A, hA⟩ := hinv
  have hD : HasStrictFDerivAt (localFlow hi t) A.toContinuousLinearMap x := by
    rw [hA]
    exact hd.hasStrictFDerivAt one_ne_zero
  have he := inverse_apply_mem_tangentSubmodule hD hr (hg (localFlow hi t x))
  rw [VectorField.pullback, ← hA, ContinuousLinearMap.inverse_equiv]
  exact he

/-- Differentiating generator pullbacks yields their Lie-bracket directions. -/
theorem lieBracket_mem_tangentSubmodule {f : Fin m → X → X} {x : X} (i : Fin m)
    (hi : ContDiffAt ℝ 1 (f i) x) {g : X → X} (hgd : ContDiffAt ℝ 1 g x)
    (hg : ∀ y, g y ∈ tangentSubmodule f y) :
    lieBracket (f i) g x ∈ tangentSubmodule f x := by
  have h := eventually_pullback_mem_tangentSubmodule i hi g hg
  have hd := lieDerivative_along_flow_of_contDiffAt (f i) g x hi hgd
  have h₀ := h.self_of_nhds
  apply (tangentSubmodule f x).closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp hd)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
  rw [slope_def_module]
  exact (tangentSubmodule f x).smul_mem _ ((tangentSubmodule f x).sub_mem hs h₀)

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
/-- The accessibility distribution is contained in any family of subspaces that contains
the generators and is closed under bracketing smooth sections with the generators. -/
theorem accessibilityDistribution_le_of_generator_closure (f : Fin m → X → X)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (S : X → Submodule ℝ X)
    (hgen : ∀ i x, f i x ∈ S x)
    (hbracket : ∀ i (W : X → X), ContDiff ℝ ∞ W → (∀ x, W x ∈ S x) →
      ∀ x, lieBracket (f i) W x ∈ S x) (x : X) :
    accessibilityDistribution (range f) x ≤ S x := by
  let Good (V : X → X) : Prop := ContDiff ℝ ∞ V ∧ ∀ x, V x ∈ S x
  have goodAdd {V W : X → X} (hV : Good V) (hW : Good W) : Good (V + W) :=
    ⟨hV.1.add hW.1, fun x ↦ (S x).add_mem (hV.2 x) (hW.2 x)⟩
  have goodSmul (c : ℝ) {V : X → X} (hV : Good V) : Good (c • V) :=
    ⟨hV.1.const_smul c, fun x ↦ (S x).smul_mem c (hV.2 x)⟩
  have goodZero : Good 0 := ⟨contDiff_const, fun x ↦ (S x).zero_mem⟩
  have goodLie {V : X → X} (hV : InLieAlgebra (range f) V) :
      Good V ∧ ∀ W, Good W → Good (lieBracket V W) := by
    induction hV with
    | of_mem hV =>
      obtain ⟨i, rfl⟩ := hV
      exact ⟨⟨hf i, hgen i⟩, fun W hW ↦
        ⟨contDiff_infty_lieBracket (hf i) hW.1, hbracket i W hW.1 hW.2⟩⟩
    | zero =>
      exact ⟨goodZero, fun W _ ↦ by
        simpa only [lieBracket, VectorField.lieBracket_zero_left] using goodZero⟩
    | @add V W _ _ hV hW =>
      refine ⟨goodAdd hV.1 hW.1, fun U hU ↦ ?_⟩
      have he : lieBracket (V + W) U = lieBracket V U + lieBracket W U := by
        funext x
        exact lieBracket_add_left
          (hV.1.1.differentiable (by simp) x) (hW.1.1.differentiable (by simp) x)
      rw [he]
      exact goodAdd (hV.2 U hU) (hW.2 U hU)
    | @smul V c _ hV =>
      refine ⟨goodSmul c hV.1, fun U hU ↦ ?_⟩
      have he : lieBracket (c • V) U = c • lieBracket V U := by
        funext x
        exact lieBracket_smul_left (hV.1.1.differentiable (by simp) x)
      rw [he]
      exact goodSmul c (hV.2 U hU)
    | @bracket V W _ _ hV hW =>
      refine ⟨hV.2 W hW.1, fun U hU ↦ ⟨
        contDiff_infty_lieBracket (contDiff_infty_lieBracket hV.1.1 hW.1.1) hU.1,
        fun x ↦ ?_⟩⟩
      have h := VectorField.leibniz_identity_lieBracket
        (by simp : minSmoothness ℝ 2 ≤ ∞) (x := x)
        hV.1.1.contDiffAt hW.1.1.contDiffAt hU.1.contDiffAt
      change lieBracket V (lieBracket W U) x =
        lieBracket (lieBracket V W) U x + lieBracket W (lieBracket V U) x at h
      rw [eq_sub_of_add_eq h.symm]
      exact (S x).sub_mem
        ((hV.2 _ (hW.2 U hU)).2 x) ((hW.2 _ (hV.2 U hU)).2 x)
  apply Submodule.span_le.mpr
  rintro _ ⟨V, hV, rfl⟩
  exact (goodLie hV).1.2 x

/-- For smooth generators the reachable tangent space contains the complete Lie algebra
distribution. The Jacobi identity extends closure under bracketing with a generator to
closure under bracketing with every generated field. -/
theorem accessibilityDistribution_le_tangentSubmodule (f : Fin m → X → X)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : X) :
    accessibilityDistribution (range f) x ≤ tangentSubmodule f x := by
  refine accessibilityDistribution_le_of_generator_closure f hf (tangentSubmodule f)
    (fun i y ↦ generator_mem_tangentSubmodule i ((hf i).of_le (by simp)).contDiffAt) ?_ x
  intro i W hW hS y
  exact lieBracket_mem_tangentSubmodule i ((hf i).of_le (by simp)).contDiffAt
    ((hW.of_le (by simp)).contDiffAt) hS

open scoped BigOperators

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
/-- An endpoint map obtained by composing local directions. The relation tracks how
many local variations have been applied. -/
theorem exists_endpoint_map_of_variations {n : ℕ} {x : X}
    (R : ℕ → X → X → Prop) (hself : ∀ y, R 0 y y)
    (hstep : ∀ k {a b c}, R k a b → R 1 b c → R (k + 1) a c)
    (v : Fin n → X) (hv : ∀ i, ∃ F, F (0, x) = x ∧
      HasStrictFDerivAt F (variationDerivative (v i)) (0, x) ∧
      ∀ᶠ p in 𝓝 (0, x), R 1 p.2 (F p)) (l : List (Fin n)) :
    ∃ (E : (Fin n → ℝ) → X) (D : (Fin n → ℝ) →L[ℝ] X), E 0 = x ∧
      HasStrictFDerivAt E D 0 ∧ (∀ t, D t = (l.map fun i ↦ t i • v i).sum) ∧
      ∀ᶠ t in 𝓝 0, R l.length x (E t) := by
  induction l with
  | nil =>
    exact ⟨fun _ ↦ x, 0, rfl, hasStrictFDerivAt_const _ _, fun _ ↦ by simp,
      Eventually.of_forall fun _ ↦ hself x⟩
  | cons i l ih =>
    obtain ⟨E, D, hE₀, hDE, hD, hRE⟩ := ih
    obtain ⟨F, hF₀, hDF, hRF⟩ := hv i
    let H : (Fin n → ℝ) → ℝ × X := fun t ↦ (t i, E t)
    have hH₀ : H 0 = (0, x) := Prod.ext (Pi.zero_apply i) hE₀
    have hDH : HasStrictFDerivAt H ((ContinuousLinearMap.proj i).prod D) 0 :=
      (ContinuousLinearMap.proj i).hasStrictFDerivAt.prodMk hDE
    have hDF' : HasStrictFDerivAt F (variationDerivative (v i)) (H 0) := by
      simpa only [hH₀] using hDF
    refine ⟨F ∘ H, _, by simp only [Function.comp_apply, hH₀, hF₀],
      hDF'.comp 0 hDH, ?_, ?_⟩
    · intro t
      simp [hD]
    · have hTH : Tendsto H (𝓝 0) (𝓝 (0, x)) := by
        simpa only [hH₀] using hDH.continuousAt.tendsto
      filter_upwards [hRE, hTH.eventually hRF] with t ht hu
      exact hstep _ ht hu

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
/-- Finite reachable variations can be composed to make one reachable endpoint map. -/
theorem exists_endpoint_map {n : ℕ} {f : Fin m → X → X} {x : X}
    (v : Fin n → X) (hv : ∀ i, v i ∈ tangentSubmodule f x) (l : List (Fin n)) :
    ∃ (E : (Fin n → ℝ) → X) (D : (Fin n → ℝ) →L[ℝ] X), E 0 = x ∧
      HasStrictFDerivAt E D 0 ∧ (∀ t, D t = (l.map fun i ↦ t i • v i).sum) ∧
      ∀ᶠ t in 𝓝 0, E t ∈ reachableByPiecewiseConstant f x := by
  exact exists_endpoint_map_of_variations (fun _ a b ↦ b ∈ reachableByPiecewiseConstant f a)
    (self_mem_reachableByPiecewiseConstant f) (fun _ ↦ reachable_trans) v hv l

/-- The signed orbit of smooth generators contains a neighborhood of the initial state
whenever the Lie algebra rank condition holds there. -/
theorem reachable_nhds_of_larc (f : Fin m → X → X) (x : X)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hRank : lieAlgebraRankCondition (range f) x) :
    reachableByPiecewiseConstant f x ∈ 𝓝 x := by
  classical
  let n := Module.finrank ℝ X
  let b := Module.finBasis ℝ X
  change accessibilityDistribution (range f) x = ⊤ at hRank
  have htop : tangentSubmodule f x = ⊤ := top_unique (by
    rw [← hRank]
    exact accessibilityDistribution_le_tangentSubmodule f hf x)
  obtain ⟨E, D, hE, hD, hsum, hreach⟩ :=
    exists_endpoint_map (f := f) (x := x) (n := n) b
      (fun i ↦ by rw [htop]; exact Submodule.mem_top) (List.finRange n)
  have hsurj : Function.Surjective D := by
    intro y
    refine ⟨fun i ↦ b.repr y i, ?_⟩
    rw [hsum, ← List.ofFn_eq_map, List.sum_ofFn]
    exact b.sum_repr y
  have hmap := hD.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  rw [hE] at hmap
  rw [← hmap, Filter.mem_map]
  exact hreach

/-- Full Lie algebra rank gives an interior point of the signed-time reachable set. -/
theorem chowInterior_of_smooth_generators (f : Fin m → X → X) (x : X)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hRank : lieAlgebraRankCondition (range f) x) :
    (interior (reachableByPiecewiseConstant f x)).Nonempty :=
  ⟨x, mem_interior_iff_mem_nhds.mpr (reachable_nhds_of_larc f x hf hRank)⟩

/-- If the Lie algebra has full rank everywhere, every state is reachable by
concatenating signed generator trajectories. -/
theorem reachable_eq_univ_of_everywhere_larc (f : Fin m → X → X) (x : X)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hRank : ∀ y, lieAlgebraRankCondition (range f) y) :
    reachableByPiecewiseConstant f x = univ := by
  have hopen : IsOpen (reachableByPiecewiseConstant f x) := isOpen_iff_mem_nhds.mpr fun y hy ↦
    mem_of_superset (reachable_nhds_of_larc f y hf (hRank y))
      fun _ hz ↦ reachable_trans hy hz
  have hclosed : IsClosed (reachableByPiecewiseConstant f x) := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_)
    refine mem_of_superset (reachable_nhds_of_larc f y hf (hRank y)) fun z hz hz' ↦ ?_
    exact hy (reachable_trans hz' (reachable_symm hz))
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, self_mem_reachableByPiecewiseConstant f x⟩

end ChowOrbit

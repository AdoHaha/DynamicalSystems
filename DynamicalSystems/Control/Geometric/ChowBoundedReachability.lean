/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Control.Geometric.ChowOrbit
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Small-time local controllability by bounded reversible controls

Each segment follows a genuine trajectory with a fixed control from the zero or
signed coordinate directions in the control unit ball. The concatenation records
nonnegative physical durations. Allowing the zero control lets short trajectories
be extended to any prescribed later horizon.

For each time budget, the span of reachable variation velocities is closed in
finite dimension. Pullbacks along sufficiently short generator trajectories and
their reversals preserve these spans with a smaller budget for the middle leg.
Differentiating yields the requisite Lie-bracket directions.
-/

@[expose] public section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace ChowOrbit

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}

/-- The driftless control-affine vector field with a fixed control value. -/
def controlledField (f : Fin m → X → X) (u : Fin m → ℝ) (x : X) : X :=
  ∑ i, u i • f i x

/-- The finite set of reversible controls used in the reachability construction. -/
def axisControls (m : ℕ) : Set (Fin m → ℝ) :=
  {u | u = 0 ∨ ∃ i : Fin m, u = Pi.single i 1 ∨ u = Pi.single i (-1)}

/-- Every control used in the construction has ℓ¹ norm at most one. -/
theorem sum_abs_le_one_of_mem_axisControls {u : Fin m → ℝ} (hu : u ∈ axisControls m) :
    ∑ i, |u i| ≤ 1 := by
  rcases hu with rfl | ⟨i, rfl | rfl⟩
  · simp
  · simp [Pi.single_apply, apply_ite abs]
  · simp [Pi.single_apply, apply_ite abs]

private theorem neg_mem_axisControls {u : Fin m → ℝ} (hu : u ∈ axisControls m) :
    -u ∈ axisControls m := by
  rcases hu with rfl | ⟨i, rfl | rfl⟩
  · exact Or.inl (by simp)
  · right
    exact ⟨i, Or.inr (by ext j; by_cases h : j = i <;> simp [h])⟩
  · right
    exact ⟨i, Or.inl (by ext j; by_cases h : j = i <;> simp [h])⟩

@[simp]
theorem controlledField_single (f : Fin m → X → X) (i : Fin m) (r : ℝ) (x : X) :
    controlledField f (Pi.single i r) x = r • f i x := by
  simp [controlledField, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

@[simp]
theorem controlledField_zero (f : Fin m → X → X) (x : X) :
    controlledField f 0 x = 0 := by simp [controlledField]

@[simp]
theorem controlledField_neg (f : Fin m → X → X) (u : Fin m → ℝ) (x : X) :
    controlledField f (-u) x = -controlledField f u x := by
  simp [controlledField, Finset.sum_neg_distrib]

/-- A nonnegative-duration segment of `x' = ∑ i, u i • f i x` with one
admissible constant control. -/
def ControlledSegment (f : Fin m → X → X) (U : Set (Fin m → ℝ))
    (T : ℝ) (x y : X) : Prop :=
  0 ≤ T ∧ ∃ (u : Fin m → ℝ) (γ : ℝ → X), u ∈ U ∧ γ 0 = x ∧ γ T = y ∧
    ∀ t ∈ Icc 0 T, HasDerivAt γ (controlledField f u (γ t)) t

/-- A finite concatenation of admissible constant-control trajectories, recording
its total duration as the sum of the segment durations. -/
inductive ControlledPath (f : Fin m → X → X) (U : Set (Fin m → ℝ)) : ℝ → X → X → Prop
  | refl (x : X) : ControlledPath f U 0 x x
  | tail {T S : ℝ} {x y z : X} : ControlledPath f U T x y →
      ControlledSegment f U S y z → ControlledPath f U (T + S) x z

namespace ControlledPath

variable {f : Fin m → X → X} {U V : Set (Fin m → ℝ)} {S T : ℝ} {x y z : X}

/-- A single admissible trajectory is a path. -/
theorem single (h : ControlledSegment f U T x y) : ControlledPath f U T x y := by
  simpa only [zero_add] using (ControlledPath.refl x).tail h

/-- Concatenation adds the durations. -/
theorem append (hxy : ControlledPath f U T x y) (hyz : ControlledPath f U S y z) :
    ControlledPath f U (T + S) x z := by
  induction hyz with
  | refl => simpa only [add_zero] using hxy
  | tail _ h ih => simpa only [add_assoc] using (ih hxy).tail h

/-- Enlarging the set of allowable controls preserves a path. -/
theorem mono (h : ControlledPath f U T x y) (hUV : U ⊆ V) : ControlledPath f V T x y := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih =>
    obtain ⟨hS, u, γ, hu, hγ₀, hγS, hder⟩ := hs
    exact ih.tail ⟨hS, u, γ, hUV hu, hγ₀, hγS, hder⟩

/-- Holding at the terminal state extends a path to any larger duration. -/
theorem extend (h : ControlledPath f U T x y) (h0 : 0 ∈ U) (hle : T ≤ S) :
    ControlledPath f U S x y := by
  have hw : ControlledSegment f U (S - T) y y :=
    ⟨sub_nonneg.mpr hle, 0, fun _ ↦ y, h0, rfl, rfl, fun t _ ↦ by
      simpa only [controlledField_zero] using hasDerivAt_const t y⟩
  convert h.tail hw using 1
  abel

private theorem reverse_segment (h : ControlledSegment f (axisControls m) T x y) :
    ControlledSegment f (axisControls m) T y x := by
  obtain ⟨hT, u, γ, hu, hγ₀, hγT, hder⟩ := h
  refine ⟨hT, -u, fun t ↦ γ (T - t), neg_mem_axisControls hu, by simpa, by simpa, ?_⟩
  intro t ht
  have ht' : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa [Function.comp_def] using
    (hder (T - t) ht').scomp t ((hasDerivAt_const t T).sub (hasDerivAt_id t))

/-- Reversing the segments and negating their controls preserves the duration. -/
theorem reverse (h : ControlledPath f (axisControls m) T x y) :
    ControlledPath f (axisControls m) T y x := by
  induction h with
  | refl => exact .refl _
  | @tail a b x y z _ hs ih =>
    simpa only [add_comm b a] using (single (reverse_segment hs)).append ih

/-- A signed generator segment is realized by a signed unit-axis control over the
positive elapsed time `|T|`. -/
theorem of_signed_segment (i : Fin m) (γ : ℝ → X) (h₀ : γ 0 = x) (hT : γ T = y)
    (hd : ∀ t ∈ uIcc 0 T, HasDerivAt γ (f i (γ t)) t) :
    ControlledPath f (axisControls m) |T| x y := by
  apply single
  by_cases ht : 0 ≤ T
  · rw [abs_of_nonneg ht]
    refine ⟨ht, Pi.single i 1, γ, Or.inr ⟨i, Or.inl rfl⟩, h₀, hT, ?_⟩
    intro t ht'
    simpa only [controlledField_single, one_smul] using hd t (Icc_subset_uIcc ht')
  · have hTneg : T ≤ 0 := le_of_lt (lt_of_not_ge ht)
    rw [abs_of_nonpos hTneg]
    refine ⟨neg_nonneg.mpr hTneg, Pi.single i (-1), fun t ↦ γ (-t),
      Or.inr ⟨i, Or.inr rfl⟩, by simpa, by simpa, ?_⟩
    intro t ht'
    have ht'' : -t ∈ uIcc 0 T := by
      rw [uIcc_comm, uIcc_of_le hTneg]
      exact ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    simpa [Function.comp_def] using (hd (-t) ht'').scomp t (hasDerivAt_id t).neg

/-- Multiplying every control value by `r > 0` divides the total duration by `r`. -/
theorem rescale (h : ControlledPath f U T x y) {r : ℝ} (hr : 0 < r) :
    ControlledPath f ((fun u ↦ r • u) '' U) (T / r) x y := by
  induction h with
  | refl x =>
    simpa only [zero_div] using
      (ControlledPath.refl (f := f) (U := (fun u ↦ r • u) '' U) x)
  | @tail T S x y z _ hs ih =>
    obtain ⟨hS, u, γ, hu, hγ₀, hγS, hder⟩ := hs
    have hEnd : r * (S / r) = S := by rw [mul_comm, div_mul_cancel₀ _ hr.ne']
    have hscaled : ControlledSegment f ((fun u ↦ r • u) '' U) (S / r) y z := by
      refine ⟨div_nonneg hS hr.le, r • u, fun t ↦ γ (r * t), ⟨u, hu, rfl⟩,
        by simpa, by simpa only [hEnd] using hγS, ?_⟩
      intro t ht
      have ht' : r * t ∈ Icc 0 S := ⟨mul_nonneg hr.le ht.1, by
        rw [← hEnd]
        exact mul_le_mul_of_nonneg_left ht.2 hr.le⟩
      have hd := (hder (r * t) ht').scomp t ((hasDerivAt_id t).const_mul r)
      simpa only [Function.comp_def, id_eq, mul_one, controlledField, Pi.smul_apply,
        smul_eq_mul, ← smul_smul, Finset.smul_sum] using hd
    exact (add_div T S r).symm ▸ ih.tail hscaled

private theorem duration_nonneg (h : ControlledPath f U T x y) : 0 ≤ T := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact add_nonneg ih hs.1

/-- The concatenation has one continuous state arc and one measurable control of
physically admissible values. Away from the finite set of joins the control is
locally constant and the arc solves the control-affine equation. -/
theorem exists_trajectory (h : ControlledPath f U T x y) (hU : U.Nonempty) :
    ∃ (u : ℝ → Fin m → ℝ) (γ : ℝ → X) (joins : Finset ℝ),
      Measurable u ∧ (∀ t, u t ∈ U) ∧ ContinuousOn γ (Icc 0 T) ∧ γ 0 = x ∧ γ T = y ∧
      ∀ t ∈ Ioo 0 T, t ∉ joins →
        (∀ᶠ s in 𝓝 t, u s = u t) ∧ HasDerivAt γ (controlledField f (u t) (γ t)) t := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU
  induction h with
  | refl x =>
    exact ⟨fun _ ↦ u₀, fun _ ↦ x, ∅, measurable_const, fun _ ↦ hu₀, continuousOn_const,
      rfl, rfl, fun t ht _ ↦ (lt_asymm ht.1 ht.2).elim⟩
  | @tail T S x y z hpath hs ih =>
    have hT := hpath.duration_nonneg
    obtain ⟨hS, u₂, γ₂, hu₂, hγ₂₀, hγ₂S, hder₂⟩ := hs
    obtain ⟨u₁, γ₁, c, hm₁, hu₁, hc₁, hγ₁₀, hγ₁T, hder₁⟩ := ih
    let u : ℝ → Fin m → ℝ := fun t ↦ if t < T then u₁ t else u₂
    let γ : ℝ → X := fun t ↦ if t < T then γ₁ t else γ₂ (t - T)
    have hj : γ₂ (T - T) = γ₁ T := by rw [sub_self, hγ₂₀, hγ₁T]
    have hc₂ : ContinuousOn (fun t ↦ γ₂ (t - T)) (Icc T (T + S)) := by
      have hcont : ContinuousOn γ₂ (Icc 0 S) := fun s hs ↦
        (hder₂ s hs).continuousAt.continuousWithinAt
      have hsub : Continuous (fun t : ℝ ↦ t - T) := continuous_id.sub continuous_const
      exact hcont.comp hsub.continuousOn fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hleft : ContinuousOn γ (Icc 0 T) := hc₁.congr (by
      intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · simp [γ, hlt]
      · simpa only [γ, lt_irrefl, ite_false] using hj)
    have hright : ContinuousOn γ (Icc T (T + S)) := hc₂.congr (by
      intro t ht
      simp [γ, not_lt_of_ge ht.1])
    have hc : ContinuousOn γ (Icc 0 (T + S)) := by
      rw [← Icc_union_Icc_eq_Icc hT (by linarith)]
      exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
    have hγ₀ : γ 0 = x := by
      rcases lt_or_eq_of_le hT with hpos | hzero
      · simp [γ, hpos, hγ₁₀]
      · have hyx : y = x := by rwa [← hzero, hγ₁₀, eq_comm] at hγ₁T
        simp [γ, ← hzero, hγ₂₀, hyx]
    have hγend : γ (T + S) = z := by
      have h := show ¬T + S < T by linarith
      simpa only [γ, h, ite_false, add_sub_cancel_left] using hγ₂S
    refine ⟨u, γ, insert T c, hm₁.ite measurableSet_Iio measurable_const,
      fun t ↦ by by_cases ht : t < T <;> simp [u, ht, hu₁, hu₂], hc, hγ₀, hγend, ?_⟩
    intro t ht hj
    have htne : t ≠ T := fun he ↦ hj (Finset.mem_insert.mpr (Or.inl he))
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · have hnear := eventually_lt_nhds hlt
      have hγnear : γ =ᶠ[𝓝 t] γ₁ := hnear.mono fun s hs ↦ ite_eq_left hs
      have hj' : t ∉ c := fun hc ↦ hj (Finset.mem_insert.mpr (Or.inr hc))
      obtain ⟨hconst, hd⟩ := hder₁ t ⟨ht.1, hlt⟩ hj'
      refine ⟨?_, ?_⟩
      · filter_upwards [hnear, hconst] with s hst hcs
        simpa [u, hst, hlt] using hcs
      · simpa only [u, γ, hlt, ite_true] using hd.congr_of_eventuallyEq hγnear
    · have hnear := eventually_gt_nhds hgt
      have hγnear : γ =ᶠ[𝓝 t] fun s ↦ γ₂ (s - T) := hnear.mono fun s hs ↦
        ite_eq_right (not_lt_of_ge hs.le)
      have ht' : t - T ∈ Icc 0 S := ⟨sub_nonneg.mpr hgt.le, by linarith [ht.2]⟩
      have hd := ((hder₂ (t - T) ht').scomp t ((hasDerivAt_id t).sub_const T))
      simp only [one_smul, id_eq, Function.comp_def] at hd
      refine ⟨hnear.mono fun s hs ↦ ?_, ?_⟩
      · simp [u, not_lt_of_ge hgt.le, not_lt_of_ge hs.le]
      · simpa only [u, γ, not_lt_of_ge hgt.le, ite_false] using hd.congr_of_eventuallyEq hγnear

end ControlledPath

/-- A differentiable endpoint family near `x` whose finite control paths have
fixed duration `T`. -/
def IsTimedVariation (f : Fin m → X → X) (T : ℝ) (x v : X) (F : ℝ × X → X) : Prop :=
  F (0, x) = x ∧ HasStrictFDerivAt F (variationDerivative v) (0, x) ∧
    ∀ᶠ p in 𝓝 (0, x), ControlledPath f (axisControls m) T p.2 (F p)

/-- The span of velocities of local endpoint families realized within the budget. -/
def timedTangentSubmodule (f : Fin m → X → X) (T : ℝ) (x : X) : Submodule ℝ X :=
  Submodule.span ℝ {v | ∃ F, IsTimedVariation f T x v F}

variable [CompleteSpace X]

private theorem eventually_localFlow_path {f : Fin m → X → X} {x : X} (i : Fin m)
    (hi : ContDiffAt ℝ 1 (f i) x) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ p : ℝ × X in 𝓝 (0, x),
      ControlledPath f (axisControls m) T p.2 (localFlow hi p.1 p.2) := by
  let d := getLocalFlowData hi
  have ht : Ioo (-d.ε) d.ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith [d.hε]) d.hε
  have hs : Ioo (-T) T ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hT
  have hx : Metric.ball x d.r ∈ 𝓝 x := Metric.ball_mem_nhds x d.hr
  filter_upwards [prod_mem_nhds ht hx, prod_mem_nhds hs (univ_mem : univ ∈ 𝓝 x)]
    with p hp hbudget
  rcases hp with ⟨hp₁, hp₂⟩
  have hnear : p.2 ∈ Metric.closedBall x d.r := Metric.ball_subset_closedBall hp₂
  have hd (t : ℝ) (h : t ∈ uIcc 0 p.1) :
      HasDerivAt (fun s ↦ localFlow hi s p.2) (f i (localFlow hi t p.2)) t := by
    apply d.ϕ_hasDerivAt t _ p.2 hnear
    rw [mem_uIcc] at h
    obtain (h | h) := h <;> constructor <;> linarith [h.1, h.2, hp₁.1, hp₁.2, d.hε]
  exact (ControlledPath.of_signed_segment i _ (d.ϕ_zero p.2 hnear) rfl hd).extend
    (Or.inl rfl) (abs_le.mpr ⟨hbudget.1.1.le, hbudget.1.2.le⟩)

private theorem generator_mem_timedTangentSubmodule {f : Fin m → X → X} {x : X}
    (i : Fin m) (hi : ContDiffAt ℝ 1 (f i) x) {T : ℝ} (hT : 0 < T) :
    f i x ∈ timedTangentSubmodule f T x := by
  apply Submodule.subset_span
  refine ⟨fun p ↦ localFlow hi p.1 p.2, localFlow_zero_apply _ _ hi, ?_,
    eventually_localFlow_path i hi hT⟩
  simpa only [variationDerivative, add_comm] using flowStrictFDerivAt hi

private theorem inverse_apply_mem_timedTangentSubmodule {f : Fin m → X → X}
    {T : ℝ} {x : X} {F : X → X} {A : X ≃L[ℝ] X}
    (hDF : HasStrictFDerivAt F A.toContinuousLinearMap x)
    (hRF : ∀ᶠ y in 𝓝 x, ControlledPath f (axisControls m) (T / 3) y (F y))
    {v : X} (hv : v ∈ timedTangentSubmodule f (T / 3) (F x)) :
    A.symm v ∈ timedTangentSubmodule f T x := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨G, hG₀, hDG, hRG⟩ := hw
    obtain ⟨h₀, hD, hTB, hTH⟩ := conjugate_variation hDF hG₀ hDG
    let J := hDF.localInverse F A x
    let B : ℝ × X → ℝ × X := fun p ↦ (p.1, F p.2)
    apply Submodule.subset_span
    refine ⟨J ∘ G ∘ B, h₀, hD, ?_⟩
    have hRJ : ∀ᶠ y in 𝓝 (F x), ControlledPath f (axisControls m) (T / 3) y (J y) := by
      filter_upwards [hDF.localInverse_tendsto.eventually hRF, hDF.eventually_right_inverse]
        with y hy hJy
      change F (J y) = y at hJy
      change ControlledPath f (axisControls m) (T / 3) (J y) (F (J y)) at hy
      rw [hJy] at hy
      exact hy.reverse
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually hRF,
      hTB.eventually hRG, hTH.eventually hRJ] with p hp hq hr
    have hsum : T / 3 + T / 3 + T / 3 = T := by ring
    simpa only [hsum, B, Function.comp_apply] using (hp.append hq).append hr
  | zero => simp
  | add u w _ _ hu hw => simpa using (timedTangentSubmodule f T x).add_mem hu hw
  | smul a u _ hu => simpa using (timedTangentSubmodule f T x).smul_mem a hu

variable [FiniteDimensional ℝ X]

private theorem lieBracket_mem_timedTangentSubmodule {f : Fin m → X → X} {x : X}
    (i : Fin m) (hi : ContDiffAt ℝ 1 (f i) x) {g : X → X} (hgd : ContDiffAt ℝ 1 g x)
    (hg : ∀ y T, 0 < T → g y ∈ timedTangentSubmodule f T y)
    {T : ℝ} (hT : 0 < T) : lieBracket (f i) g x ∈ timedTangentSubmodule f T x := by
  have hdiff : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 1 (localFlow hi t) x := by
    have ht : Tendsto (fun t : ℝ ↦ (t, x)) (𝓝 0) (𝓝 (0, x)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually (eventually_contDiffAt_localFlow_joint hi)] with t h
    exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hreach : ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ y in 𝓝 x,
      ControlledPath f (axisControls m) (T / 3) y (localFlow hi t y) := by
    have he := eventually_localFlow_path i hi (show 0 < T / 3 by positivity)
    rw [nhds_prod_eq] at he
    exact he.curry
  have h : ∀ᶠ t : ℝ in 𝓝 0,
      VectorField.pullback ℝ (localFlow hi t) g x ∈ timedTangentSubmodule f T x := by
    filter_upwards [hdiff, hreach, eventually_isInvertible_fderiv_localFlow hi] with t hd hr hinv
    obtain ⟨A, hA⟩ := hinv
    have hD : HasStrictFDerivAt (localFlow hi t) A.toContinuousLinearMap x := by
      rw [hA]
      exact hd.hasStrictFDerivAt one_ne_zero
    have hm := inverse_apply_mem_timedTangentSubmodule hD hr
      (hg (localFlow hi t x) (T / 3) (by positivity))
    rw [VectorField.pullback, ← hA, ContinuousLinearMap.inverse_equiv]
    exact hm
  have hd := lieDerivative_along_flow_of_contDiffAt (f i) g x hi hgd
  have h₀ := h.self_of_nhds
  apply (timedTangentSubmodule f T x).closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp hd)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
  rw [slope_def_module]
  exact (timedTangentSubmodule f T x).smul_mem _ ((timedTangentSubmodule f T x).sub_mem hs h₀)

/-- Lie-algebra directions belong to the span of genuine reachable variations within
any positive budget. -/
theorem accessibilityDistribution_le_timedTangentSubmodule (f : Fin m → X → X)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : X) {T : ℝ} (hT : 0 < T) :
    accessibilityDistribution (range f) x ≤ timedTangentSubmodule f T x := by
  let S (y : X) : Submodule ℝ X :=
    { carrier := {v | ∀ s, 0 < s → v ∈ timedTangentSubmodule f s y}
      zero_mem' := fun s _ ↦ (timedTangentSubmodule f s y).zero_mem
      add_mem' := fun hu hv s hs ↦ (timedTangentSubmodule f s y).add_mem (hu s hs) (hv s hs)
      smul_mem' := fun a _ hv s hs ↦ (timedTangentSubmodule f s y).smul_mem a (hv s hs) }
  have hgen : ∀ i y, f i y ∈ S y := fun i y s hs ↦
    generator_mem_timedTangentSubmodule i ((hf i).of_le (by simp)).contDiffAt hs
  have hbracket (i : Fin m) (W : X → X) (hW : ContDiff ℝ ∞ W) (hw : ∀ y, W y ∈ S y) :
      ∀ y, lieBracket (f i) W y ∈ S y := fun y s hs ↦
    lieBracket_mem_timedTangentSubmodule i ((hf i).of_le (by simp)).contDiffAt
      ((hW.of_le (by simp)).contDiffAt) (fun y' s' hs' ↦ hw y' s' hs') hs
  exact fun v hv ↦ accessibilityDistribution_le_of_generator_closure f hf S hgen hbracket x hv T hT

/-- If the Lie algebra has full rank at `x`, then every positive duration admits
an entire neighborhood of `x` reachable by bounded piecewise-constant controls.
Each control value is either zero or a signed unit coordinate. -/
theorem controlledPath_nhds_of_larc (f : Fin m → X → X) (x : X)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hRank : lieAlgebraRankCondition (range f) x)
    {T : ℝ} (hT : 0 < T) : {y | ControlledPath f (axisControls m) T x y} ∈ 𝓝 x := by
  classical
  let n := Module.finrank ℝ X
  let ε := T / ((n : ℝ) + 1)
  have hε : 0 < ε := div_pos hT (by positivity)
  let S := {v | ∃ F, IsTimedVariation f ε x v F}
  change accessibilityDistribution (range f) x = ⊤ at hRank
  have hspan : Submodule.span ℝ S = ⊤ := top_unique (by
    rw [← hRank]
    exact accessibilityDistribution_le_timedTangentSubmodule f hf x hε)
  obtain ⟨s, hsSub, hsSpan, hsLin⟩ := exists_linearIndependent ℝ S
  let b₀ : Module.Basis s ℝ X := Module.Basis.mk hsLin (by simpa using hsSpan.trans hspan)
  let b : Module.Basis (Fin n) ℝ X := b₀.reindex (b₀.indexEquiv (Module.finBasis ℝ X))
  have hb (i : Fin n) : b i ∈ S := by
    rw [show b i = ((b₀.indexEquiv (Module.finBasis ℝ X)).symm i : X) by
      simp [b, b₀, Module.Basis.reindex_apply, Module.Basis.mk_apply]]
    exact hsSub ((b₀.indexEquiv (Module.finBasis ℝ X)).symm i).property
  let R (k : ℕ) := ControlledPath f (axisControls m) ((k : ℝ) * ε)
  have hself (y : X) : R 0 y y := by
    simpa only [R, Nat.cast_zero, zero_mul] using
      (ControlledPath.refl (f := f) (U := axisControls m) y)
  have hstep (k : ℕ) {a b c : X} (h₁ : R k a b) (h₂ : R 1 b c) : R (k + 1) a c := by
    change ControlledPath f (axisControls m) (((k + 1 : ℕ) : ℝ) * ε) a c
    rw [Nat.cast_add, Nat.cast_one, add_mul]
    have h₂' : ControlledPath f (axisControls m) (1 * ε) b c := by
      simpa only [R, Nat.cast_one] using h₂
    exact h₁.append h₂'
  have hvar (i : Fin n) : ∃ F, F (0, x) = x ∧
      HasStrictFDerivAt F (variationDerivative (b i)) (0, x) ∧
      ∀ᶠ p in 𝓝 (0, x), R 1 p.2 (F p) := by
    obtain ⟨F, h₀, hD, hreach⟩ := hb i
    exact ⟨F, h₀, hD, by simpa [R] using hreach⟩
  obtain ⟨E, D, hE, hD, hsum, hreach⟩ :=
    exists_endpoint_map_of_variations R hself hstep b hvar (List.finRange n)
  have hsurj : Function.Surjective D := by
    intro y
    refine ⟨fun i ↦ b.repr y i, ?_⟩
    rw [hsum, ← List.ofFn_eq_map, List.sum_ofFn]
    exact b.sum_repr y
  have htime : (n : ℝ) * ε ≤ T := calc
    (n : ℝ) * ε ≤ ((n : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    _ = T := by rw [mul_comm]; exact div_mul_cancel₀ _ (by positivity)
  have hmap := hD.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  rw [hE] at hmap
  rw [← hmap, Filter.mem_map]
  filter_upwards [hreach] with t ht
  have ht' : ControlledPath f (axisControls m) ((n : ℝ) * ε) x (E t) := by
    simpa only [R, List.length_finRange] using ht
  exact ht'.extend (Or.inl rfl) htime

/-- The small-time result also joins any two points in one neighborhood. A path
from the first state to the base point takes half the prescribed time, and the
path from the base point to the second state takes the other half. -/
theorem locally_controllable_in_time_of_larc (f : Fin m → X → X) (x : X)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hRank : lieAlgebraRankCondition (range f) x)
    {T : ℝ} (hT : 0 < T) {U : Set (Fin m → ℝ)} (hU : axisControls m ⊆ U) :
    ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s, ControlledPath f U T y z := by
  refine ⟨_, controlledPath_nhds_of_larc f x hf hRank (show 0 < T / 2 by positivity), ?_⟩
  intro y hy z hz
  change ControlledPath f (axisControls m) (T / 2) x y at hy
  change ControlledPath f (axisControls m) (T / 2) x z at hz
  have h : T / 2 + T / 2 = T := by ring
  simpa only [h] using (hy.reverse.append hz).mono hU

/-- A positive prescribed ℓ¹ control bound and a positive prescribed duration
admit a neighborhood of pairwise reachable states. -/
theorem locally_controllable_in_time_with_control_bound (f : Fin m → X → X) (x : X)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hRank : lieAlgebraRankCondition (range f) x)
    {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s,
      ControlledPath f {u | ∑ i, |u i| ≤ r} T y z := by
  obtain ⟨s, hs, hp⟩ := locally_controllable_in_time_of_larc f x hf hRank
    (mul_pos hT hr) (Subset.rfl : axisControls m ⊆ axisControls m)
  refine ⟨s, hs, fun y hy z hz ↦ ?_⟩
  have he : T * r / r = T := mul_div_cancel_right₀ _ hr.ne'
  have hscaled : ControlledPath f ((fun u ↦ r • u) '' axisControls m) T y z := by
    simpa only [he] using (hp y hy z hz).rescale hr
  apply hscaled.mono
  rintro _ ⟨u, hu, rfl⟩
  change ∑ i, |r * u i| ≤ r
  simp only [abs_mul, abs_of_nonneg hr.le, ← Finset.mul_sum]
  exact mul_le_of_le_one_right hr.le (sum_abs_le_one_of_mem_axisControls hu)

end ChowOrbit

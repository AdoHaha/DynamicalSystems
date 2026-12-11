/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Estimation.KalmanGaussianInputs
public import DynamicalSystems.OptimalControl.LQR
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Scalar finite-horizon separation with partial observations

A control adds a known displacement to the uncontrolled state. Subtracting
its sensor response leaves an observation history independent of the choice
of policy. We work with this common information and prove equality with the
actual controlled history. The filtering hypotheses are the two conditional
means supplied by a Kalman filter. The separation argument itself needs only
second moments and these conditional means.

See Crassidis and Junkins, Optimal Estimation of Dynamic Systems, §8.6.
-/

@[expose] public noncomputable section

open MeasureTheory Filter DynamicalSystems.Estimation

namespace LQG

/-- Scalar transition, input coefficient and nonnegative quadratic weights. -/
structure Problem where
  a : ℝ
  b : ℝ
  q : ℝ
  r : ℝ
  terminal : ℝ
  q0 : 0 ≤ q
  r0 : 0 < r
  t0 : 0 ≤ terminal

variable (P : Problem)

/-- Riccati coefficient indexed by the number of stages remaining. -/
def riccati : ℕ → ℝ
  | 0 => P.terminal
  | j + 1 => P.q + P.a ^ 2 * riccati j * P.r / (P.r + P.b ^ 2 * riccati j)

/-- Input cost after including the next value. -/
def weight (j : ℕ) := P.r + P.b ^ 2 * riccati P j

/-- Apply the negative of this gain when j stages remain after this one. -/
def gain (j : ℕ) := P.a * P.b * riccati P j / weight P j

theorem riccati_nonneg (j : ℕ) : 0 ≤ riccati P j := by
  have hr := P.r0
  have hq := P.q0
  induction j with
  | zero => exact P.t0
  | succ j ih => rw [riccati]; positivity

theorem weight_pos (j : ℕ) : 0 < weight P j :=
  add_pos_of_pos_of_nonneg P.r0 (mul_nonneg (sq_nonneg _) (riccati_nonneg P j))

private theorem complete (j : ℕ) (x u : ℝ) :
    P.q * x ^ 2 + P.r * u ^ 2 + riccati P j * (P.a * x + P.b * u) ^ 2 =
      riccati P (j + 1) * x ^ 2 + weight P j * (u + gain P j * x) ^ 2 := by
  have hw := (weight_pos P j).ne'
  have hg : weight P j * gain P j = P.a * P.b * riccati P j := by
    rw [gain, mul_div_cancel₀ _ hw]
  have hp : riccati P (j + 1) + weight P j * gain P j ^ 2 =
      P.q + P.a ^ 2 * riccati P j := by
    rw [sq (gain P j), ← mul_assoc, hg, riccati, gain, ← mul_div_assoc]
    apply (mul_left_cancel₀ hw)
    change weight P j * (P.q + _ / weight P j + _ / weight P j) = _
    rw [mul_add, mul_add, mul_div_cancel₀ _ hw, mul_div_cancel₀ _ hw]
    unfold weight
    ring
  have hw' : P.r + P.b ^ 2 * riccati P j = weight P j := rfl
  linear_combination -(x ^ 2) * hp - 2 * u * x * hg + (u ^ 2) * hw'

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {y : ℕ → Ω → Fin m → ℝ}
  {z f u : ℕ → Ω → ℝ}

/-- The common history contains readings after subtracting known input effects.
At k, the controller sees observations through k. -/
abbrev info (y : ℕ → Ω → Fin m → ℝ) (k : ℕ) := observationHistorySpace y (k + 1)

/-- Square-integrable control using only the observation history. -/
structure Causal (μ : Measure Ω) (y : ℕ → Ω → Fin m → ℝ) (u : ℕ → Ω → ℝ) : Prop where
  seen : ∀ k, StronglyMeasurable[info y k] (u k)
  finite : ∀ k, MemLp (u k) 2 μ

/-- The state increment due to controls strictly before k. -/
def shift (u : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => 0
  | k + 1 => P.a • shift u k + P.b • u k

/-- Controlled state from the uncontrolled path z. -/
def state (z u : ℕ → Ω → ℝ) (k : ℕ) := z k + shift P u k

omit mΩ in
/-- The controlled state has the original process noise and known input. -/
theorem state_step (k : ℕ) {w : Ω → ℝ} (hz : z (k + 1) = P.a • z k + w) :
    state P z u (k + 1) = P.a • state P z u k + P.b • u k + w := by
  rw [state, shift, hz, state, smul_add]
  abel

omit [IsProbabilityMeasure μ] in
theorem Causal.shift_seen (hu : Causal μ y u) (k : ℕ) :
    StronglyMeasurable[observationHistorySpace y k] (shift P u k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    rw [shift]
    exact ((ih.mono (observationHistorySpace_mono y k.le_succ)).const_smul _).add
      ((hu.seen k).const_smul _)

omit [IsProbabilityMeasure μ] in
theorem Causal.shift_finite (hu : Causal μ y u) (k : ℕ) : MemLp (shift P u k) 2 μ := by
  induction k with
  | zero => exact MemLp.zero
  | succ k ih => exact (ih.const_smul _).add ((hu.finite k).const_smul _)

/-- Sensor response to the known state increment. -/
def readings (c : Fin m → ℝ) (y : ℕ → Ω → Fin m → ℝ) (u : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) (i : Fin m) := y k ω i + c i * shift P u k ω

omit [IsProbabilityMeasure μ] in
/-- Adding the known control response does not change the available information. -/
theorem Causal.history (hu : Causal μ y u) (c : Fin m → ℝ) (k : ℕ) :
    observationHistorySpace (readings P c y u) k = observationHistorySpace y k := by
  induction k with
  | zero => rw [observationHistorySpace_zero, observationHistorySpace_zero]
  | succ k ih =>
    rw [observationHistorySpace_succ, ih, observationHistorySpace_succ]
    let d := fun ω i ↦ c i * shift P u k ω
    have hd0 : Measurable[observationHistorySpace y k] (shift P u k) :=
      (hu.shift_seen P k).measurable
    have hd : Measurable[observationHistorySpace y k] d :=
      by
        let _ := observationHistorySpace y k
        exact Measurable.of_eval fun i ↦ measurable_const.mul hd0
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      exact ((comap_measurable (y k) |>.mono le_sup_right le_rfl).add
        (hd.mono le_sup_left le_rfl)).comap_le
    · refine sup_le le_sup_left ?_
      have he : y k = readings P c y u k - d := by
        funext ω i
        simp [readings, d]
      conv_lhs => rw [he]
      exact ((comap_measurable (readings P c y u k) |>.mono le_sup_right le_rfl).sub
        (hd.mono le_sup_left le_rfl)).comap_le

omit [IsProbabilityMeasure μ] in
/-- Causality for the physical readings is equivalent to causality for the
common history. This includes arbitrary nonlinear observation policies. -/
theorem causal_iff (c : Fin m → ℝ) :
    Causal μ (readings P c y u) u ↔ Causal μ y u := by
  constructor
  · intro hu
    have he : readings P (-c) (readings P c y u) u = y := by
      funext k ω i
      simp [readings]
    refine ⟨fun k ↦ ?_, hu.finite⟩
    have h := hu.history P (-c) (k + 1)
    rw [he] at h
    rw [info, h]
    exact hu.seen k
  · intro hu
    refine ⟨fun k ↦ ?_, hu.finite⟩
    rw [info, hu.history P]
    exact hu.seen k

/-- The uncontrolled filtering and one-step prediction identities. -/
structure FilterModel (P : Problem) (μ : Measure Ω) (y : ℕ → Ω → Fin m → ℝ)
    (z f : ℕ → Ω → ℝ) : Prop where
  le : ∀ k, info y k ≤ mΩ
  finite : ∀ k, MemLp (z k) 2 μ
  estimate : Causal μ y f
  filtered : ∀ k, μ[z k | info y k] =ᵐ[μ] f k
  predicted : ∀ k, μ[z (k + 1) | info y k] =ᵐ[μ] P.a • f k

private theorem known_shift {g : MeasurableSpace Ω} (hg : g ≤ mΩ)
    {x d a : Ω → ℝ} (hx : MemLp x 2 μ) (hd : MemLp d 2 μ)
    (hm : StronglyMeasurable[g] d) (he : μ[x | g] =ᵐ[μ] a) :
    μ[x + d | g] =ᵐ[μ] a + d := by
  have hdi := hd.integrable (by norm_num)
  refine (condExp_add (hx.integrable (by norm_num)) hdi g).trans ?_
  rw [condExp_of_stronglyMeasurable hg hm hdi]
  exact he.add (EventuallyEq.refl _ _)

variable {P}

/-- Prediction includes the current control. Both means condition on the
physical readings of this policy. -/
theorem FilterModel.controlled (H : FilterModel P μ y z f) (hu : Causal μ y u)
    (c : Fin m → ℝ) (k : ℕ) :
    let g := info (readings P c y u) k
    (μ[state P z u k | g] =ᵐ[μ] state P f u k) ∧
    (μ[state P z u (k + 1) | g] =ᵐ[μ] P.a • state P f u k + P.b • u k) := by
  dsimp only [info]
  rw [hu.history P]
  constructor
  · exact known_shift (H.le k) (H.finite k) (hu.shift_finite P k)
      ((hu.shift_seen P k).mono (observationHistorySpace_mono y k.le_succ)) (H.filtered k)
  · have h := known_shift (H.le k) (H.finite (k + 1)) (hu.shift_finite P (k + 1))
      (hu.shift_seen P (k + 1)) (H.predicted k)
    simpa only [state, shift, smul_add, add_assoc] using h

/-- Second moment, used below only for square-integrable quantities. -/
def energy (μ : Measure Ω) (x : Ω → ℝ) := ∫ ω, (x ω) ^ 2 ∂μ

private theorem split {g : MeasurableSpace Ω} (hg : g ≤ mΩ)
    {x d a : Ω → ℝ} (hx : MemLp x 2 μ) (ha : MemLp a 2 μ) (hd : MemLp d 2 μ)
    (hma : StronglyMeasurable[g] a) (hmd : StronglyMeasurable[g] d)
    (he : μ[x | g] =ᵐ[μ] a) :
    @energy Ω mΩ μ (x + d) = @energy Ω mΩ μ (x - a) + @energy Ω mΩ μ (a + d) := by
  let _ := mΩ
  simpa only [energy, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, sub_neg_eq_add] using
    conditionalMean_squaredError_decomposition μ hg hx ha hd.neg hma hmd.neg he

variable (P μ)

omit [IsProbabilityMeasure μ] in
private theorem integrate_complete (j : ℕ) {x v : Ω → ℝ} (hx : MemLp x 2 μ) (hv : MemLp v 2 μ) :
    P.q * energy μ x + P.r * energy μ v + riccati P j * energy μ (P.a • x + P.b • v) =
      riccati P (j + 1) * energy μ x + weight P j * energy μ (v + gain P j • x) := by
  have ha := ((hx.const_smul P.a).add (hv.const_smul P.b)).integrable_sq
  have hb := (hv.add (hx.const_smul (gain P j))).integrable_sq
  unfold energy
  simp only [← integral_const_mul]
  rw [← integral_add (hx.integrable_sq.const_mul P.q) (hv.integrable_sq.const_mul P.r),
    ← integral_add (f := fun ω ↦ P.q * (x ω) ^ 2 + P.r * (v ω) ^ 2)
      ((hx.integrable_sq.const_mul P.q).add (hv.integrable_sq.const_mul P.r))
      (ha.const_mul _), ← integral_add (hx.integrable_sq.const_mul _) (hb.const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ complete P j (x ω) (v ω))

/-- The expected quadratic criterion, with a terminal penalty and N stage costs. -/
def cost (z u : ℕ → Ω → ℝ) (N : ℕ) :=
  (∑ k ∈ Finset.range N, (P.q * energy μ (state P z u k) + P.r * energy μ (u k))) +
    P.terminal * energy μ (state P z u N)

/-- Policy-independent contribution of prediction and filtering errors.
The last term is the price of using an estimate in the feedback law. -/
def uncertainty (z f : ℕ → Ω → ℝ) (k j : ℕ) :=
  riccati P j * (energy μ (z (k + 1) - P.a • f k) - P.a ^ 2 * energy μ (z k - f k)) +
    weight P j * gain P j ^ 2 * energy μ (z k - f k)

/-- Excess cost incurred by departure from feedback on the conditional mean. -/
def excess (f u : ℕ → Ω → ℝ) (k j : ℕ) :=
  weight P j * energy μ (u k + gain P j • state P f u k)

variable {P μ}

private theorem stage (H : FilterModel P μ y z f) (hu : Causal μ y u) (k j : ℕ) :
    P.q * energy μ (state P z u k) + P.r * energy μ (u k) +
      riccati P j * energy μ (state P z u (k + 1)) =
    riccati P (j + 1) * energy μ (state P z u k) +
      uncertainty P μ z f k j + excess P μ f u k j := by
  have ht := split (H.le k) (H.finite k) (H.estimate.finite k) (hu.shift_finite P k)
    (H.estimate.seen k) ((hu.shift_seen P k).mono (observationHistorySpace_mono y k.le_succ))
    (H.filtered k)
  have hn := split (H.le k) (H.finite (k + 1)) ((H.estimate.finite k).const_smul P.a)
    (hu.shift_finite P (k + 1)) ((H.estimate.seen k).const_smul _)
    (hu.shift_seen P (k + 1)) (H.predicted k)
  have he : P.a • f k + shift P u (k + 1) = P.a • state P f u k + P.b • u k := by
    rw [shift, state, smul_add, add_assoc]
  rw [he] at hn
  change energy μ (state P z u (k + 1)) = _ at hn
  change energy μ (state P z u k) = energy μ (z k - f k) + energy μ (state P f u k) at ht
  have h := integrate_complete P μ j (x := state P f u k)
    ((H.estimate.finite k).add (hu.shift_finite P k)) (hu.finite k)
  have hp := complete P j 1 0
  norm_num at hp
  rw [ht, hn]
  unfold uncertainty excess
  linear_combination h + energy μ (z k - f k) * hp

/-- Finite-horizon separation identity for every causal square-integrable policy. -/
theorem FilterModel.decomposition (H : FilterModel P μ y z f) (hu : Causal μ y u) (N : ℕ) :
    cost P μ z u N =
      riccati P N * energy μ (z 0) +
      (∑ k ∈ Finset.range N, uncertainty P μ z f k (N - (k + 1))) +
      ∑ k ∈ Finset.range N, excess P μ f u k (N - (k + 1)) := by
  let V := fun k ↦ riccati P (N - k) * energy μ (state P z u k)
  have h := Finset.sum_range_sub V N
  have hv : V 0 = riccati P N * energy μ (z 0) := by simp [V, state, shift]
  have hw : V N = P.terminal * energy μ (state P z u N) := by simp [V, riccati]
  rw [hv, hw] at h
  have hs : (∑ k ∈ Finset.range N, (P.q * energy μ (state P z u k) + P.r * energy μ (u k))) =
      ∑ k ∈ Finset.range N, (uncertainty P μ z f k (N - (k + 1)) +
        excess P μ f u k (N - (k + 1)) - (V (k + 1) - V k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hstep := stage H hu k (N - (k + 1))
    rw [show N - (k + 1) + 1 = N - k by omega] at hstep
    unfold V
    linarith
  unfold cost
  rw [hs, Finset.sum_sub_distrib, Finset.sum_add_distrib, h]
  ring

variable (P)

/-- The controller propagates its own known contribution to the state. -/
def closedShift (f : ℕ → Ω → ℝ) (N : ℕ) : ℕ → Ω → ℝ
  | 0 => 0
  | k + 1 => P.a • closedShift f N k +
    P.b • (-(gain P (N - (k + 1)) • (f k + closedShift f N k)))

/-- Separated policy. Only indices strictly before N enter the objective. -/
def feedback (f : ℕ → Ω → ℝ) (N k : ℕ) :=
  -(gain P (N - (k + 1)) • (f k + closedShift P f N k))

omit mΩ in
theorem shift_feedback (f : ℕ → Ω → ℝ) (N k : ℕ) :
    shift P (feedback P f N) k = closedShift P f N k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shift, ih]; rfl

variable {P}

omit [IsProbabilityMeasure μ] in
/-- The feedback recursion produces a permissible control at every stage. -/
theorem FilterModel.causal (H : FilterModel P μ y z f) (N : ℕ) :
    Causal μ y (feedback P f N) := by
  have hs (k : ℕ) : StronglyMeasurable[info y k] (closedShift P f N k) ∧
      MemLp (closedShift P f N k) 2 μ := by
    induction k with
    | zero => exact ⟨stronglyMeasurable_const, MemLp.zero⟩
    | succ k ih =>
      rw [closedShift]
      have h := H.estimate
      constructor
      · apply StronglyMeasurable.mono _ (observationHistorySpace_mono y (k + 1).le_succ)
        exact (ih.1.const_smul _).add ((((h.seen k).add ih.1).const_smul _).neg.const_smul _)
      · exact (ih.2.const_smul _).add ((((h.finite k).add ih.2).const_smul _).neg.const_smul _)
  exact ⟨fun k ↦ (((H.estimate.seen k).add (hs k).1).const_smul _).neg,
    fun k ↦ (((H.estimate.finite k).add (hs k).2).const_smul _).neg⟩

omit [IsProbabilityMeasure μ] in
/-- The state and input terms of the criterion are genuine finite integrals. -/
theorem FilterModel.integrable_cost (H : FilterModel P μ y z f) (hu : Causal μ y u) (k : ℕ) :
    Integrable (fun ω ↦ P.q * (state P z u k ω) ^ 2 + P.r * (u k ω) ^ 2) μ ∧
      Integrable (fun ω ↦ P.terminal * (state P z u k ω) ^ 2) μ := by
  have hx := ((H.finite k).add (hu.shift_finite P k)).integrable_sq
  exact ⟨(hx.const_mul _).add ((hu.finite k).integrable_sq.const_mul _), hx.const_mul _⟩

/-- The Riccati controller on the conditional mean minimizes the expected
finite-horizon cost. Equality holds for the constructed causal policy. -/
theorem FilterModel.separation (H : FilterModel P μ y z f) (N : ℕ) :
    Causal μ y (feedback P f N) ∧
    cost P μ z (feedback P f N) N =
      riccati P N * energy μ (z 0) +
        ∑ k ∈ Finset.range N, uncertainty P μ z f k (N - (k + 1)) ∧
    ∀ v, Causal μ y v → cost P μ z (feedback P f N) N ≤ cost P μ z v N := by
  have h := H.causal N
  have he (k : ℕ) : excess P μ f (feedback P f N) k (N - (k + 1)) = 0 := by
    unfold excess state
    rw [shift_feedback, feedback, neg_add_cancel]
    simp [energy]
  have hc := H.decomposition h N
  simp only [he, Finset.sum_const_zero, add_zero] at hc
  refine ⟨h, hc, fun v hv ↦ ?_⟩
  rw [hc, H.decomposition hv]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (weight_pos P _).le (integral_nonneg fun ω ↦ sq_nonneg _))

/-- The filter is evaluated on the observations with the known control response
removed. The actual input is feedback on the controlled conditional mean. -/
theorem FilterModel.feedback_eq (H : FilterModel P μ y z f) (N k : ℕ) (c : Fin m → ℝ) :
    let v := feedback P f N
    let g := info (readings P c y v) k
    v k =ᵐ[μ] -(gain P (N - (k + 1)) • μ[state P z v k | g]) := by
  intro v g
  let _ := mΩ
  filter_upwards [(H.controlled (H.causal N) c k).1] with ω hw
  change v k ω = -(gain P (N - (k + 1)) * μ[state P z v k | g] ω)
  change μ[state P z v k | g] ω = state P f v k ω at hw
  rw [hw, state, show shift P v k = _ from shift_feedback P f N k]
  rfl

/-- Optimality against policies specified directly by their own physical
observation histories, including all controls induced by causal sensor maps. -/
theorem FilterModel.optimal_readings (H : FilterModel P μ y z f) (N : ℕ) (c : Fin m → ℝ) :
    Causal μ (readings P c y (feedback P f N)) (feedback P f N) ∧
    ∀ v, Causal μ (readings P c y v) v →
      cost P μ z (feedback P f N) N ≤ cost P μ z v N := by
  have h := H.separation N
  exact ⟨(causal_iff P c).mpr h.1, fun v hv ↦ h.2.2 v ((causal_iff P c).mp hv)⟩

omit [IsProbabilityMeasure μ] in
/-- Construct the separation hypotheses from the two identities of a scalar
Kalman filter. Square integrability of its posterior follows by projection. -/
theorem of_filter (P : Problem) (μ : Measure Ω)
    {prior : ℕ → Ω → ℝ} (hy : ∀ k, Measurable (y k))
    (hz : ∀ k, MemLp (z k) 2 μ) (hf : ∀ k, Measurable[info y k] (f k))
    (hp : ∀ k, prior (k + 1) = P.a • f k)
    (h : ∀ k, (μ[z k | observationHistorySpace y k] =ᵐ[μ] prior k) ∧
      (μ[z k | info y k] =ᵐ[μ] f k)) : FilterModel P μ y z f := by
  have hm (k) : Measurable (observationHistory y (k + 1)) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp (hy _)
  refine ⟨fun k ↦ (hm k).comap_le, hz, ⟨fun k ↦ (hf k).stronglyMeasurable, ?_⟩,
    fun k ↦ (h k).2, ?_⟩
  · intro k
    exact ((hz k).condExp (m := info y k) (by norm_num)).ae_eq (h k).2
  · intro k
    rw [← hp]
    exact (h (k + 1)).1

end LQG

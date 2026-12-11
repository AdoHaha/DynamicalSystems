/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystemsTest.SlowFastFamily
import DynamicalSystems.Stability.Tikhonov

/-!
# Confinement and matched approximation in a coupled family

Use only the model and the frozen flow from the explicit example. On the ball
of radius ten the slow speed is at most 21. The initial fast mismatch is one,
so the initial layer cannot be omitted from an estimate at time zero.
-/

open Set SlowFast
open scoped NNReal
noncomputable section

namespace SlowFastFamily

/-- Only the initial error affects the fast flow, with sensitivity exp(-s). -/
def sensitivity : Layer frozen where
  B := 1
  b := 1
  B_nonneg := zero_le_one
  b_pos := zero_lt_one
  smooth := fun p _ s _ ↦ by
    change DifferentiableAt ℝ (fun x : (ℝ × ℝ × ℝ) × ℝ ↦ Real.exp (-x.2) * x.1.2.2) (p, s)
    fun_prop
  lip := fun s _ ↦ by
    apply LipschitzOnWith.of_dist_le_mul
    intro p _ q _
    simp only [frozen, one_mul, dist_eq_norm, ← mul_sub, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) (Real.exp_pos _).le

private theorem full_lip (ε : ℝ) : ∃ K : ℝ≥0, ∀ t, LipschitzWith K (model.fullField ε t) := by
  have hx : LipschitzWith 1 (@Prod.fst ℝ ℝ) := LipschitzWith.prod_fst
  have hz : LipschitzWith 1 (@Prod.snd ℝ ℝ) := LipschitzWith.prod_snd
  have hs := (LipschitzWith.const (1 : ℝ)).add (hz.sub hx)
  have hf := (hx.sub hz).add ((ε • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.comp hs)
  exact ⟨_, fun _ ↦ hs.prodMk ((ε⁻¹ • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.comp hf)⟩

/-- The constants and local bounds hold uniformly up to ε = 1/2, except that
the full-field Lipschitz constant is allowed to grow as ε tends to zero. -/
def data : LocalData frozen id (fun _ ↦ 0) (fun _ ↦ 1) 1 1 where
  R := 10
  R₀ := 1
  maxParam := 1 / 2
  L := 0
  coupling := 1
  parameter := 0
  graph := 1
  speed := 21
  perturb := 21
  graphSpeed := 21
  I := 0
  J := 4
  time_pos := zero_lt_one
  max_pos := by norm_num
  gap := by norm_num
  reduced := fun t _ ↦ by simpa [Model.reducedField, model] using hasDerivAt_id t
  reduced_bound := fun t ht ↦ by simpa [model, Prod.norm_def, Real.norm_of_nonneg ht.1] using ht.2
  reduced_lip := fun _ _ ↦ by simp [Model.reducedField, model]
  graph_lip := fun _ _ ↦ LipschitzWith.id
  initial_mem := mem_univ _
  initial_ball := fun _ _ ↦ by norm_num [Prod.norm_def]
  initial_fast := fun _ _ ↦ by
    norm_num [FrozenFlow.upper, FrozenFlow.weight, FrozenFlow.horizon, frozen, model]
    exact Real.sqrt_le_iff.mpr (by norm_num)
  initial_error := fun _ _ ↦ by simp [model]
  local_lip := fun ε _ ↦ by
    obtain ⟨K, hK⟩ := full_lip ε
    exact ⟨K, fun t _ ↦ (hK t).lipschitzOnWith⟩
  continuous := fun ε _ ↦ by
    obtain ⟨K, hK⟩ := full_lip ε
    exact ((hK 0).continuous.comp (continuous_snd (X := ℝ))).continuousOn
  domain := fun _ _ _ _ _ ↦ mem_univ _
  graph_diff := fun _ _ _ _ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt
  bounds := fun ε hε t _ x z hball ↦ by
    rw [Prod.norm_def, max_le_iff] at hball
    have hs : ‖model.slow t x z ε‖ ≤ 21 := by
      refine (norm_add_le (1 : ℝ) (z - x)).trans ?_
      rw [norm_one]
      linarith [norm_sub_le z x, hball.1, hball.2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Prod.norm_def]
      exact max_le (by norm_num) (by simpa using hs)
    · have h : model.fast t x z ε - model.fast t x z 0 = ε * model.slow t x z ε := by
        simp [model]
      rw [h, norm_mul, Real.norm_of_nonneg hε.1.le]
      exact mul_le_mul_of_nonneg_left (by simpa using hs) hε.1.le
    · change ‖fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x) _‖ ≤ _
      rw [(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv]
      simpa using hs
    · simp [Model.reducedField, model]

/-- A concrete range satisfying the smallness conditions for confinement. -/
theorem small_parameter {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 20000)) : data.Small ε := by
  norm_num [LocalData.Small, LocalData.marginCost, LocalData.slowConstant,
    LocalData.bias, LocalData.rate, FrozenFlow.upper, FrozenFlow.factor,
    FrozenFlow.weight, FrozenFlow.horizon, data, frozen]
  obtain ⟨hl, hu⟩ := hε
  exact ⟨⟨hl, by linarith⟩, by linarith, by linarith⟩

/-- For any proposed constant and threshold, the uncorrected fast estimate
already fails at time zero for some parameter in that interval. -/
theorem uncorrected_fails_at_zero {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ ε ∈ Ioc 0 η, ∀ w : ℝ → ℝ × ℝ, w 0 = (0, 1) →
      ε * C < ‖(w 0).2 - model.equilibrium (0, 0)‖ := by
  let ε := min η (1 / (C + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have h : ε * (C + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨ε, ⟨hε, min_le_left _ _⟩, fun w hw ↦ ?_⟩
  simp only [hw, model, sub_zero, norm_one]
  linarith

#print axioms uncorrected_fails_at_zero

/-- A common positive threshold gives unique confined solutions, slow tracking,
fast tracking with the exponential layer throughout [0,1] and fast tracking
without it on [1/2,1]. No explicit full trajectory is supplied. -/
theorem exists_matched_solution :
    ∃ η cs cm cf : ℝ, 0 < η ∧ 0 ≤ cs ∧ 0 ≤ cm ∧ 0 ≤ cf ∧
      ∀ ε ∈ Ioc 0 η, ∃ w : ℝ → ℝ × ℝ,
        w 0 = (0, 1) ∧
        (∀ t ∈ Icc 0 1, HasDerivAt w (model.fullField ε t (w t)) t) ∧
        (∀ v : ℝ → ℝ × ℝ, v 0 = (0, 1) →
          (∀ t ∈ Icc 0 1, HasDerivAt v (model.fullField ε t (v t)) t) → EqOn v w (Icc 0 1)) ∧
        (∀ t ∈ Icc 0 1, ‖w t‖ ≤ 10) ∧
        (∀ t ∈ Icc 0 1, ‖(w t).1 - t‖ ≤ ε * cs) ∧
        (∀ t ∈ Icc 0 1, ‖(w t).2 - t - layer ε t‖ ≤ ε * cm) ∧
        (∀ t ∈ Icc (1 / 2) 1, ‖(w t).2 - t‖ ≤ ε * cf) := by
  obtain ⟨η, cs, cm, cf, hη, hs, hm, hf, hall⟩ :=
    data.approximation sensitivity (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨η, cs, cm, cf, hη, hs, hm, hf, fun ε hε ↦ ?_⟩
  obtain ⟨w, hw, hd, hu, hr, hslow, hmatch, hfast⟩ := hall ε hε
  refine ⟨w, hw, hd, hu, hr, hslow, fun t ht ↦ ?_, hfast⟩
  simpa only [frozen, model, layer, id_eq, neg_div, mul_one] using hmatch t ht

#print axioms exists_matched_solution

end SlowFastFamily

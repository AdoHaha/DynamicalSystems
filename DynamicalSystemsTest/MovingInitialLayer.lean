/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystemsTest.InitialLayer

/-!
# A fixed boundary layer for moving initial data

Set `x(0) = ε` and `z(0) = 1 - ε` in the coupled family. The actual initial
fast error is `1 - 2ε` whereas the frozen layer at ε = 0 starts at one.
The remainder after subtracting the reduced graph and this fixed layer
has norm exactly ε at time zero.
-/

open Set SlowFast
noncomputable section

namespace SlowFastFamily

/-- The moving initial pair obeys the same ball and initial energy bounds. -/
def movingData : LocalData frozen id id (fun ε ↦ 1 - ε) 1 1 :=
  { data with
    I := 2
    initial_ball := by
      intro ε hε
      change ε ∈ Ioc (0 : ℝ) (1 / 2) at hε
      change ‖(ε, 1 - ε)‖ ≤ 10
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      obtain ⟨hl, hu⟩ := hε
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    initial_fast := by
      intro ε hε
      have h := data.initial_fast ε hε
      change Real.sqrt frozen.upper * ‖(1 : ℝ) - 0‖ ≤ data.J at h
      change Real.sqrt frozen.upper * ‖1 - ε - ε‖ ≤ data.J
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) h
      change ε ∈ Ioc (0 : ℝ) (1 / 2) at hε
      obtain ⟨hl, hu⟩ := hε
      rw [sub_zero, norm_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    initial_error := by
      intro ε hε
      have hp := hε.1
      simp only [model, id, Prod.mk_sub_mk, Prod.norm_def, sub_zero, sub_self, norm_zero,
        max_le_iff, Real.norm_eq_abs, abs_le, NNReal.coe_ofNat]
      repeat' constructor
      all_goals linarith }

/-- The nominal exponential layer tracks a family whose initial states both vary with ε.
At time zero the order-ε bound is sharp in its dependence on ε. -/
theorem moving_initial_layer :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
      ∀ ε ∈ Ioc 0 η, ∃ w : ℝ → ℝ × ℝ,
        w 0 = (ε, 1 - ε) ∧
        (∀ t ∈ Icc 0 1, HasDerivAt w (model.fullField ε t (w t)) t) ∧
        (∀ t ∈ Icc 0 1, ‖(w t).2 - t - layer ε t‖ ≤ ε * C) ∧
        ‖(w 0).2 - 0 - layer ε 0‖ = ε := by
  obtain ⟨η, _, C, _, hη, _, hC, _, hall⟩ :=
    movingData.approximation sensitivity (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨η, C, hη, hC, fun ε hε ↦ ?_⟩
  obtain ⟨w, hw, hd, _, _, _, hmatch, _⟩ := hall ε hε
  refine ⟨w, hw, hd, fun t ht ↦ ?_, ?_⟩
  · simpa only [frozen, model, layer, id_eq, neg_div, mul_one] using hmatch t ht
  · simp [hw, layer, Real.norm_of_nonneg hε.1.le]

#print axioms moving_initial_layer

end SlowFastFamily

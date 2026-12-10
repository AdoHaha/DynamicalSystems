/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Stability.ScalarLag

/-- A unit ramp and initial state `-1` attain the tracking bound for every nonnegative time. -/
theorem scalarLag_unitRamp_sharp_bound {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    let z := ScalarLag.rampResponse ε 0 1 (-1)
    z 0 = -1 ∧ HasDerivAt z ((t - z t) / ε) t ∧
      |z t - t| = Real.exp (-(t / ε)) + ε * (1 - Real.exp (-(t / ε))) := by
  dsimp only
  refine ⟨ScalarLag.rampResponse_initial _ _ _ _, ?_, ?_⟩
  · simpa only [one_mul, zero_add] using ScalarLag.hasDerivAt_rampResponse hε 0 1 (-1) t
  · have he : Real.exp (-(t / ε)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht hε.le))
    rw [show ScalarLag.rampResponse ε 0 1 (-1) t - t =
        -(Real.exp (-(t / ε)) + ε * (1 - Real.exp (-(t / ε)))) by
      unfold ScalarLag.rampResponse
      ring]
    rw [abs_neg, abs_of_nonneg (add_nonneg (Real.exp_nonneg _) (mul_nonneg hε.le (sub_nonneg.mpr he)))]

#print axioms scalarLag_unitRamp_sharp_bound
#print axioms ScalarLag.tracking_bound

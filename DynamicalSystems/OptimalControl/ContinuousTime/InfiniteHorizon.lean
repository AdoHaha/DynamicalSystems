/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Nonnegative infinite-horizon control

A trajectory satisfies the integral dynamics on every compact subinterval after its
start time, so a change of control can cause a corner in the trajectory. The running
cost is nonnegative. Its integral on the entire half-line may be infinite. We separate
feasibility from finiteness of the value. This supplies a half-line model for the
optimality and stability questions in Sontag, *Mathematical Control Theory*, §§8.4–8.5.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace OptimalControl

/-- Continuous-time dynamics and a nonnegative stage cost, without a terminal time. -/
structure InfiniteHorizon (X U : Type*) where
  dynamics : ℝ → X → U → X
  stage : ℝ → X → U → ℝ≥0
  controls : Set U

namespace InfiniteHorizon

variable {X U : Type*} (P : InfiniteHorizon X U)

/-- Total running cost starting at absolute time `s`. -/
def cost (s : ℝ) (x : ℝ → X) (u : ℝ → U) : ℝ≥0∞ :=
  ∫⁻ t in Ici s, (P.stage t (x t) (u t) : ℝ≥0∞)

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace U]

/-- Admissibility from time `s`. The integral equation includes both endpoints on
each compact interval. Control values on null sets do not affect feasibility. -/
structure Admissible [CompleteSpace X] (s : ℝ) (x₀ : X) (x : ℝ → X) (u : ℝ → U) : Prop where
  start_nonneg : 0 ≤ s
  initial : x s = x₀
  control_measurable : AEMeasurable u (volume.restrict (Ici s))
  allowed : ∀ᵐ t ∂volume.restrict (Ici s), u t ∈ P.controls
  stage_measurable : AEMeasurable (fun t ↦ P.stage t (x t) (u t)) (volume.restrict (Ici s))
  integrable : ∀ a b : ℝ, s ≤ a → a ≤ b →
    IntervalIntegrable (fun t ↦ P.dynamics t (x t) (u t)) volume a b
  evolution : ∀ a b : ℝ, s ≤ a → a ≤ b →
    x b = x a + ∫ t in a..b, P.dynamics t (x t) (u t)

variable [CompleteSpace X]

/-- Existence of an admissible pair, even if every such pair has infinite cost. -/
def Feasible (s : ℝ) (x₀ : X) : Prop := ∃ x u, P.Admissible s x₀ x u

/-- The infimum over admissible pairs. An empty feasible set has value infinity. -/
def value (s : ℝ) (x₀ : X) : ℝ≥0∞ :=
  ⨅ x, ⨅ u, ⨅ _ : P.Admissible s x₀ x u, P.cost s x u

/-- An optimal pair realizes a finite value. -/
def Optimal (s : ℝ) (x₀ : X) (x : ℝ → X) (u : ℝ → U) : Prop :=
  P.Admissible s x₀ x u ∧ P.cost s x u < ∞ ∧ P.cost s x u = P.value s x₀

variable {P} {s : ℝ} {x₀ : X} {x : ℝ → X} {u : ℝ → U}

/-- Every admissible cost bounds the value from above. -/
theorem Admissible.value_le (h : P.Admissible s x₀ x u) : P.value s x₀ ≤ P.cost s x u :=
  iInf_le_of_le x <| iInf_le_of_le u <| iInf_le _ h

/-- A common lower bound for all admissible pairs also bounds the value. -/
theorem le_value {c : ℝ≥0∞} (h : ∀ x u, P.Admissible s x₀ x u → c ≤ P.cost s x u) :
    c ≤ P.value s x₀ :=
  le_iInf fun x ↦ le_iInf fun u ↦ le_iInf (h x u)

/-- Finiteness is exactly the existence of a finite-cost feasible pair.
No attainment of the infimum is required. -/
theorem value_lt_top_iff :
    P.value s x₀ < ∞ ↔ ∃ x u, P.Admissible s x₀ x u ∧ P.cost s x u < ∞ := by
  simp only [value, iInf_lt_iff, exists_prop]

/-- Infeasibility cannot be mistaken for zero cost. -/
theorem value_of_infeasible (h : ¬ P.Feasible s x₀) : P.value s x₀ = ∞ :=
  top_unique (le_value fun x u ha ↦ (h ⟨x, u, ha⟩).elim)

/-- The comparison form of finite optimality. -/
theorem optimal_iff :
    P.Optimal s x₀ x u ↔ P.Admissible s x₀ x u ∧ P.cost s x u < ∞ ∧
      ∀ z v, P.Admissible s x₀ z v → P.cost s x u ≤ P.cost s z v := by
  constructor
  · rintro ⟨ha, hf, he⟩
    exact ⟨ha, hf, fun _ _ h ↦ he.le.trans h.value_le⟩
  · rintro ⟨ha, hf, h⟩
    exact ⟨ha, hf, le_antisymm (le_value h) ha.value_le⟩

end InfiniteHorizon
end OptimalControl

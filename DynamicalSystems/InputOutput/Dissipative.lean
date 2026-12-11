/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DynamicalSystems.Mathlib.Analysis.ODE.GlobalExistence
public import DynamicalSystems.InputOutput.Causal

/-! # Dissipative maps

-/

public section

open MeasureTheory Filter Bornology Set
open scoped NNReal ENNReal

variable {ι α 𝕜 E F G : Type*}

variable [MeasurableSpace α] [Bornology α]

variable (B : E → F → ℝ) {s : ι → Set α}

/-- A relation is dissipative if every admissible pair satisfies
`∫ x in s t, B (u x) (y x) ∂μ ≤ -β`.

For passivity use `B u y = -inner ℝ u y` and `β = -E₀`, where `E₀` bounds initial
storage. Equivalently, supplied work is at least `-E₀`. Input strictness adds
`δ * ‖u‖ ^ 2` to `B` and output strictness adds `ε * ‖y‖ ^ 2`, with positive
coefficients. Add both for very strict passivity. -/
@[expose]
def SetRel.IsDissipativeWith (f : SetRel (α → E) (α → F)) (β : ℝ) (P : (α → E) → (α → F) → Prop)
    (μ : Measure α := by volume_tac) : Prop :=
  ∀ ⦃t⦄, MeasurableSet (s t) → ∀ ⦃u y⦄, P u y ∧ (u, y) ∈ f → ∫ x in s t, B (u x) (y x) ∂μ ≤ - β

/-- A map is dissipative if every admissible input satisfies
`∫ x in s t, B (u x) (f u x) ∂μ ≤ -β`. As for `SetRel.IsDissipativeWith`, use
negative supplied power for passivity and add positive quadratic penalties
to that integrand for strict passivity. -/
def Function.IsDissipativeWith (f : (α → E) → α → F) (β : ℝ) (P : (α → E) → Prop)
    (μ : Measure α := by volume_tac) : Prop :=
  ∀ ⦃t⦄, MeasurableSet (s t) → ∀ ⦃u⦄, P u → ∫ x in s t, B (u x) (f u x) ∂μ ≤ - β

variable [NormedAddCommGroup E] [NormedAddCommGroup F]

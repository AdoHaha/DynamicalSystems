/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Measurable representatives of finite-dimensional partial derivatives

Finite differences on a basis determine a measurable operator-valued
function that agrees with the spatial derivative whenever the derivative
exists. The parameter space needs only a measurable structure.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace DynamicalSystems

variable {T E F : Type*} [MeasurableSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace (E →L[ℝ] F)] [BorelSpace (E →L[ℝ] F)]

set_option maxSynthPendingDepth 20 in
/-- A jointly measurable parameterized field has a jointly measurable
representative of the partial derivative in a finite-dimensional state.
No differentiability or convergence hypothesis is imposed off its
differentiability set. -/
theorem exists_measurable_partialFDeriv (f : T × E → F) (hf : Measurable f) :
    ∃ D : T × E → E →L[ℝ] F, Measurable D ∧
      ∀ t x L, HasFDerivAt (fun y ↦ f (t, y)) L x → D (t, x) = L := by
  classical
  let b := Module.finBasis ℝ E
  let step (n : ℕ) := 1 / ((n : ℝ) + 1)
  let diff (i : Fin (Module.finrank ℝ E)) (n : ℕ) (p : T × E) :=
    (step n)⁻¹ • (f (p.1, p.2 + step n • b i) - f p)
  let col (i : Fin (Module.finrank ℝ E)) (p : T × E) := limUnder atTop (fun n ↦ diff i n p)
  have hdiff (i : Fin (Module.finrank ℝ E)) (n : ℕ) : Measurable (diff i n) := by
    refine measurable_const.smul ((hf.comp (measurable_fst.prodMk ?_)).sub hf)
    exact measurable_snd.add measurable_const
  have hcol (i : Fin (Module.finrank ℝ E)) : Measurable (col i) :=
    (StronglyMeasurable.limUnder fun n ↦ (hdiff i n).stronglyMeasurable).measurable
  let coord (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
  let assemble (v : Fin (Module.finrank ℝ E) → F) : E →L[ℝ] F :=
    ∑ i, (coord i).smulRight (v i)
  have hassemble : Continuous assemble := continuous_finsetSum _ fun i _ ↦
    (((ContinuousLinearMap.smulRightL ℝ E F) (coord i)).continuous.comp (continuous_apply i))
  let D (p : T × E) := assemble (fun i ↦ col i p)
  refine ⟨D, hassemble.measurable.comp (Measurable.of_eval hcol), fun t x L hL ↦ ?_⟩
  have hstep : Tendsto step atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ one_div_pos.mpr (by positivity)⟩
  have hcolEq (i : Fin (Module.finrank ℝ E)) : col i (t, x) = L (b i) := by
    have hs : HasDerivAt (fun u : ℝ ↦ x + u • b i) (b i) 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add x
    have hL' : HasFDerivAt (fun y ↦ f (t, y)) L (x + (0 : ℝ) • b i) := by
      rwa [zero_smul, add_zero]
    have h := (hL'.comp_hasDerivAt (0 : ℝ) hs).tendsto_slope_zero_right.comp hstep
    apply Tendsto.limUnder_eq
    simpa only [Function.comp_def, zero_add, zero_smul, add_zero, diff] using h
  have he : (D (t, x)).toLinearMap = L.toLinearMap := by
    apply b.ext
    intro i
    simp [D, assemble, coord, hcolEq, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  exact DFunLike.ext _ _ fun y ↦ DFunLike.congr_fun he y

end DynamicalSystems

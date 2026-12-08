/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedEpigraph
public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedControls
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Occupation measures of finite relaxed controls

A measurable finite atom law with almost-everywhere simplex weights defines
an occupation probability measure with the prescribed time marginal. Its
Bochner integral reproduces the time integral of the weighted evaluation at
the original atoms, including for measurable time restrictions.
-/

public section

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OptimalControl.RelaxedControl

variable {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {N : ℕ}

private noncomputable def atomicKernel
    (u : T → FiniteRelaxedControl N U) (hu : Measurable u) : Kernel T U :=
  Kernel.sum fun i ↦
    (Kernel.deterministic (fun t ↦ (u t).2 i) ((measurable_pi_apply i).comp hu.snd)).withDensity
      (fun t _ ↦ ENNReal.ofReal ((u t).1 i))

private theorem atomicKernel_apply
    (u : T → FiniteRelaxedControl N U) (hu : Measurable u) (t : T) :
    atomicKernel u hu t = ∑ i, ENNReal.ofReal ((u t).1 i) • Measure.dirac ((u t).2 i) := by
  rw [atomicKernel, Kernel.sum_apply, Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  have hm : Measurable (Function.uncurry (fun t : T ↦ fun _ : U ↦
      ENNReal.ofReal ((u t).1 i))) :=
    ENNReal.measurable_ofReal.comp (((measurable_pi_apply i).comp hu.fst).comp measurable_fst)
  rw [Kernel.withDensity_apply _ hm, Kernel.deterministic_apply, withDensity_const]

private def simplexTimes (u : T → FiniteRelaxedControl N U) : Set T :=
  {t | (∀ i, 0 ≤ (u t).1 i) ∧ (∑ i, (u t).1 i) = 1}

private theorem measurableSet_simplexTimes
    (u : T → FiniteRelaxedControl N U) (hu : Measurable u) :
    MeasurableSet (simplexTimes u) := by
  have hm (i : Fin N) : Measurable (fun t ↦ (u t).1 i) := (measurable_pi_apply i).comp hu.fst
  simp only [simplexTimes, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hm i)).inter
    (measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ hm i) measurable_const)

variable [Nonempty U]

open Classical in
private noncomputable def probabilityAtomicKernel
    (u : T → FiniteRelaxedControl N U) (hu : Measurable u) : Kernel T U :=
  Kernel.piecewise (measurableSet_simplexTimes u hu) (atomicKernel u hu)
    (Kernel.const T (Measure.dirac (Classical.choice ‹Nonempty U›)))

private theorem probabilityAtomicKernel_apply_of_mem
    (u : T → FiniteRelaxedControl N U) (hu : Measurable u) {t : T}
    (ht : t ∈ simplexTimes u) :
    probabilityAtomicKernel u hu t =
      ∑ i, ENNReal.ofReal ((u t).1 i) • Measure.dirac ((u t).2 i) := by
  classical
  simpa [probabilityAtomicKernel, Kernel.piecewise_apply, ht] using atomicKernel_apply u hu t

private instance probabilityAtomicKernel_isMarkov
    (u : T → FiniteRelaxedControl N U) (hu : Measurable u) :
    IsMarkovKernel (probabilityAtomicKernel u hu) := by
  classical
  constructor
  intro t
  by_cases ht : t ∈ simplexTimes u
  · constructor
    rw [probabilityAtomicKernel_apply_of_mem u hu ht, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ht.1 i), ht.2, ENNReal.ofReal_one]
  · simpa [probabilityAtomicKernel, Kernel.piecewise_apply, ht] using
      (inferInstance : IsProbabilityMeasure (Measure.dirac (Classical.choice ‹Nonempty U›)))

/-- The occupation measure of a measurable finite atom law. The Markov kernel
uses a fallback point mass at times with invalid weights. When the simplex
conditions hold almost everywhere, those times have zero marginal measure. -/
noncomputable def ofFiniteAtoms (ν : ProbabilityMeasure T)
    (u : T → FiniteRelaxedControl N U) (hu : Measurable u) :
    RelaxedControl T U ν := by
  let κ := probabilityAtomicKernel u hu
  refine ⟨(ν.toMeasure ⊗ₘ κ).toProbabilityMeasure, ?_⟩
  apply Subtype.ext
  exact Measure.fst_compProd ν.toMeasure κ

/-- The derived conditional law is the original weighted sum of point masses. -/
theorem kernel_ofFiniteAtoms_ae [StandardBorelSpace U] (ν : ProbabilityMeasure T)
    (u : T → FiniteRelaxedControl N U) (hu : Measurable u)
    (hsimplex : ∀ᵐ t ∂ν.toMeasure, (∀ i, 0 ≤ (u t).1 i) ∧ (∑ i, (u t).1 i) = 1) :
    (fun t ↦ (ofFiniteAtoms ν u hu).kernel t) =ᵐ[ν.toMeasure]
      (fun t ↦ ∑ i, ENNReal.ofReal ((u t).1 i) • Measure.dirac ((u t).2 i)) := by
  have h := Kernel.ae_eq_of_compProd_eq
    ((ofFiniteAtoms ν u hu).disintegrate.trans
      (show (ofFiniteAtoms ν u hu).measure =
        ν.toMeasure ⊗ₘ probabilityAtomicKernel u hu from rfl))
  filter_upwards [h, hsimplex] with t ht hs
  exact ht.trans (probabilityAtomicKernel_apply_of_mem u hu hs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSingletonClass U]

private theorem integral_probabilityAtomicKernel
    (u : T → FiniteRelaxedControl N U) (hu : Measurable u) {t : T} (ht : t ∈ simplexTimes u)
    (f : U → E) :
    (∫ w, f w ∂probabilityAtomicKernel u hu t) = ∑ i, (u t).1 i • f ((u t).2 i) := by
  rw [probabilityAtomicKernel_apply_of_mem u hu ht, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ht.1 i)]
  · exact fun i _ ↦ (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

/-- Time-restricted occupation integration is exactly the weighted evaluation
on the finite atom law, for both vector-valued dynamics and real costs. -/
theorem setIntegral_ofFiniteAtoms (ν : ProbabilityMeasure T)
    (u : T → FiniteRelaxedControl N U) (hu : Measurable u)
    (hsimplex : ∀ᵐ t ∂ν.toMeasure, (∀ i, 0 ≤ (u t).1 i) ∧ (∑ i, (u t).1 i) = 1)
    {s : Set T} (hs : MeasurableSet s) (f : T × U → E)
    (hf : IntegrableOn f (s ×ˢ univ) (ofFiniteAtoms ν u hu).measure) :
    (∫ z in s ×ˢ univ, f z ∂(ofFiniteAtoms ν u hu).measure) =
      ∫ t in s, ∑ i, (u t).1 i • f (t, (u t).2 i) ∂ν.toMeasure := by
  change (∫ z in s ×ˢ univ, f z ∂(ν.toMeasure ⊗ₘ probabilityAtomicKernel u hu)) = _
  rw [Measure.setIntegral_compProd hs MeasurableSet.univ hf]
  simp only [Measure.restrict_univ]
  exact setIntegral_congr_ae hs
    (hsimplex.mono fun t ht _ ↦ integral_probabilityAtomicKernel u hu ht (fun w ↦ f (t, w)))

/-- Integrating over the entire occupation measure evaluates the weighted
atom law against its prescribed time probability measure. -/
theorem integral_ofFiniteAtoms (ν : ProbabilityMeasure T)
    (u : T → FiniteRelaxedControl N U) (hu : Measurable u)
    (hsimplex : ∀ᵐ t ∂ν.toMeasure, (∀ i, 0 ≤ (u t).1 i) ∧ (∑ i, (u t).1 i) = 1)
    (f : T × U → E) (hf : Integrable f (ofFiniteAtoms ν u hu).measure) :
    (∫ z, f z ∂(ofFiniteAtoms ν u hu).measure) =
      ∫ t, ∑ i, (u t).1 i • f (t, (u t).2 i) ∂ν.toMeasure := by
  simpa only [univ_prod_univ, Measure.restrict_univ] using
    setIntegral_ofFiniteAtoms ν u hu hsimplex MeasurableSet.univ f hf.integrableOn

end OptimalControl.RelaxedControl

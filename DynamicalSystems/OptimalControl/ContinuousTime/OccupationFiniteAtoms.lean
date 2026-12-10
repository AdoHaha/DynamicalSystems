/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedOccupation
import DynamicalSystems.Mathlib.Analysis.Convex.FiniteCaratheodory
import DynamicalSystems.Mathlib.MeasureTheory.MeasurableArgmin
import Mathlib.Analysis.Convex.Integral

/-!
# Measurable finite atoms for occupation averages

The average of a finite-dimensional field under a compact-control occupation
kernel admits a measurable finite-atomic representation. Applying the result
to the pair of dynamics and running cost preserves both averages simultaneously.
-/

public section

open Set MeasureTheory ProbabilityTheory
open DynamicalSystems.ConvexAnalysis DynamicalSystems.MeasurableArgmin
open scoped BigOperators

namespace OptimalControl.RelaxedControl

variable {T U V : Type*} [MeasurableSpace T]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [StandardBorelSpace U]
  [CompactSpace U] [Nonempty U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ν : ProbabilityMeasure T}

/-- Every conditional average of a jointly measurable field with continuous
compact control sections is realized by measurable simplex weights and atoms.
The same atoms realize every component of a vector-valued field, with
`finrank + 1` slots. -/
theorem exists_finiteAtoms_average (ρ : RelaxedControl T U ν) (F : T × U → V)
    (hF : Measurable F) (hFu : ∀ t, Continuous (fun u ↦ F (t, u))) :
    ∃ v : T → FiniteRelaxedControl (Module.finrank ℝ V + 1) U, Measurable v ∧
      ∀ t, (∀ i, 0 ≤ (v t).1 i) ∧ (∑ i, (v t).1 i) = 1 ∧
        (∑ i, (v t).1 i • F (t, (v t).2 i)) = ∫ u, F (t, u) ∂ρ.kernel t := by
  classical
  let N := Module.finrank ℝ V + 1
  let S := {w : Fin N → ℝ | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1}
  let A := S × (Fin N → U)
  have hclosed : IsClosed S := by
    rw [show S = (⋂ i : Fin N, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} by
      ext w
      simp [S]]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  have hS : CompactSpace S := by
    refine isCompact_iff_compactSpace.mp
      (IsCompact.of_isClosed_subset (s := Icc 0 1) isCompact_Icc hclosed ?_)
    intro w hw
    refine ⟨hw.1, fun i ↦ ?_⟩
    change w i ≤ (1 : ℝ)
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
  have hS₀ : Nonempty S := by
    let w : Fin N → ℝ := Pi.single 0 1
    refine ⟨⟨w, ?_, ?_⟩⟩
    · intro i
      by_cases hi : i = 0 <;> simp [w, hi]
    · simp [w]
  let moment (t : T) (a : A) : V := ∑ i, (a.1 : Fin N → ℝ) i • F (t, a.2 i)
  let avg (t : T) : V := ∫ u, F (t, u) ∂ρ.kernel t
  have hmoment (t : T) : Continuous (moment t) :=
    continuous_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp continuous_subtype_val).comp continuous_fst).smul
        ((hFu t).comp ((continuous_apply i).comp continuous_snd))
  have hrange (t : T) : range (moment t) = convexHull ℝ (range (fun u ↦ F (t, u))) := by
    apply Subset.antisymm
    · rintro _ ⟨a, rfl⟩
      exact mem_convexHull_of_exists_fintype a.1.val (fun i ↦ F (t, a.2 i))
        a.1.property.1 a.1.property.2 (fun i ↦ mem_range_self (a.2 i)) rfl
    · intro p hp
      obtain ⟨w, z, hw₀, hw₁, hz, heq⟩ :=
        exists_fin_convexCombination_of_mem_convexHull hp N le_rfl
      choose atoms hatoms using hz
      refine ⟨(⟨w, hw₀, hw₁⟩, atoms), ?_⟩
      change (∑ i, w i • F (t, atoms i)) = p
      simpa only [hatoms] using heq
  have havg (t : T) : avg t ∈ range (moment t) := by
    rw [hrange]
    apply Convex.integral_mem (convex_convexHull ℝ _)
    · rw [← hrange]
      exact (isCompact_range (hmoment t)).isClosed
    · exact Filter.Eventually.of_forall fun u ↦ subset_convexHull ℝ _ (mem_range_self u)
    · exact (hFu t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have havgm : Measurable avg := (ρ.stronglyMeasurable_average hF.stronglyMeasurable).measurable
  have hm (a : A) : Measurable (fun t ↦ moment t a) :=
    Finset.measurable_sum _ fun i _ ↦
      measurable_const.smul (hF.comp (measurable_id.prodMk measurable_const))
  obtain ⟨select, hselect, hmin⟩ :=
    exists_measurable_isMinOn (φ := fun t (a : A) ↦ dist (moment t a) (avg t))
      (fun a ↦ (hm a).dist havgm) (fun t ↦ (hmoment t).dist continuous_const)
  refine ⟨fun t ↦ ((select t).1.val, (select t).2),
    (measurable_subtype_coe.comp hselect.fst).prodMk hselect.snd, fun t ↦ ?_⟩
  refine ⟨(select t).1.property.1, (select t).1.property.2, ?_⟩
  obtain ⟨a, ha⟩ := havg t
  change moment t (select t) = avg t
  exact dist_eq_zero.mp (le_antisymm (by simpa only [ha, dist_self] using hmin t a) dist_nonneg)

end OptimalControl.RelaxedControl

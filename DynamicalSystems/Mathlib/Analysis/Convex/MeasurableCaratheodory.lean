/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.Convex.FiniteCaratheodory
public import DynamicalSystems.Mathlib.MeasureTheory.MeasurableSigmaCompactLift
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Nat

/-!
# Measurable finite Carathéodory reduction

A measurable finite family of moment vectors and simplex weights can be
reduced to the ambient dimension plus one slots. The selected indices are
measurable, so they can be used to recover the original atoms.
-/

public section

open Set MeasureTheory Filter
open scoped BigOperators

namespace DynamicalSystems.ConvexAnalysis

open MeasurableLift

variable {T E : Type*} [MeasurableSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A measurable finite convex combination has a measurable representation
with exactly `finrank + 1` slots drawn from its original indexed family.
Zero weights and repeated indices are allowed, including for padding. -/
theorem exists_measurable_fin_convexCombination_reduction {N : ℕ} (hN : 0 < N)
    (x : T → Fin N → E) (w : T → Fin N → ℝ)
    (hx : Measurable x) (hw : Measurable w)
    (hwn : ∀ t i, 0 ≤ w t i) (hws : ∀ t, ∑ i, w t i = 1) :
    ∃ (v : T → Fin (Module.finrank ℝ E + 1) → ℝ)
      (idx : T → Fin (Module.finrank ℝ E + 1) → Fin N),
      Measurable v ∧ Measurable idx ∧
        ∀ t, (∀ i, 0 ≤ v t i) ∧ (∑ i, v t i) = 1 ∧
          (∑ i, v t i • x t (idx t i)) = ∑ i, w t i • x t i := by
  classical
  have hf : Continuous (Fin.val : Fin N → ℕ) := continuous_of_discreteTopology
  let _ : MetricSpace (Fin N) :=
    (hf.isClosedEmbedding Fin.val_injective).isEmbedding.comapMetricSpace Fin.val
  let K := Module.finrank ℝ E + 1
  let Param := (Fin N → E) × (Fin N → ℝ)
  let Data := Param × (Fin K → ℝ) × (Fin K → Fin N)
  let oldMoment (d : Data) : E := ∑ i, d.1.2 i • d.1.1 i
  let newMoment (d : Data) : E := ∑ i, d.2.1 i • d.1.1 (d.2.2 i)
  let S := {d : Data | (∀ i, 0 ≤ d.2.1 i) ∧ (∑ i, d.2.1 i) = 1 ∧
    newMoment d = oldMoment d}
  let Φ : S → Param := fun d ↦ d.val.1
  let Γ (t : T) : Param := (x t, w t)
  have heval : Continuous (fun p : (Fin N → E) × Fin N ↦ p.1 p.2) :=
    continuous_prod_of_discrete_right.mpr fun i ↦ continuous_apply i
  have hcOld : Continuous oldMoment :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst.snd).smul
        ((continuous_apply i).comp continuous_fst.fst)
  have hcNew : Continuous newMoment :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd.fst).smul
        (heval.comp (continuous_fst.fst.prodMk ((continuous_apply i).comp continuous_snd.snd)))
  have hpos : IsClosed {d : Data | ∀ i, 0 ≤ d.2.1 i} := by
    rw [← Set.iInter_ofPred]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const ((continuous_apply i).comp continuous_snd.fst)
  have hsum : IsClosed {d : Data | (∑ i, d.2.1 i) = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_snd.fst)
      continuous_const
  have hclosed : IsClosed S := hpos.inter (hsum.inter (isClosed_eq hcNew hcOld))
  have : SigmaCompactSpace S := hclosed.sigmaCompactSpace
  have hsurj (p : Param) (hpnonneg : ∀ i, 0 ≤ p.2 i) (hpsum : ∑ i, p.2 i = 1) :
      p ∈ range Φ := by
    have hm : (∑ i, p.2 i • p.1 i) ∈ convexHull ℝ (range p.1) :=
      mem_convexHull_of_exists_fintype p.2 p.1 hpnonneg hpsum
        (fun i ↦ mem_range_self i) rfl
    obtain ⟨v, z, hv, hsum', hz, heq⟩ :=
      exists_fin_convexCombination_of_mem_convexHull hm K le_rfl
    choose idx hidx using hz
    refine ⟨⟨(p, v, idx), hv, hsum', ?_⟩, rfl⟩
    change (∑ i, v i • p.1 (idx i)) = ∑ i, p.2 i • p.1 i
    simpa only [hidx] using heq
  have : Nonempty S := by
    let i₀ : Fin N := ⟨0, hN⟩
    let w₀ : Fin N → ℝ := fun i ↦ if i = i₀ then 1 else 0
    obtain ⟨d, -⟩ := hsurj (0, w₀) (fun i ↦ by
      change 0 ≤ w₀ i
      unfold w₀
      split <;> norm_num) (by simp [w₀])
    exact ⟨d⟩
  have hΓ : Measurable Γ := hx.prodMk hw
  have hΦ : Continuous Φ := continuous_fst.comp continuous_subtype_val
  obtain ⟨select, hselect, hmatch⟩ :=
    exists_measurable_lift_of_continuous_sigmaCompact Φ Γ hΦ hΓ
      (fun t ↦ hsurj (Γ t) (hwn t) (hws t))
  have hdata : Measurable (fun t ↦ (select t).val) := measurable_subtype_coe.comp hselect
  refine ⟨fun t ↦ (select t).val.2.1, fun t ↦ (select t).val.2.2,
    hdata.snd.fst, hdata.snd.snd, fun t ↦ ?_⟩
  refine ⟨(select t).property.1, (select t).property.2.1, ?_⟩
  have hp := hmatch t
  change (select t).val.1 = Γ t at hp
  have he := (select t).property.2.2
  change (∑ i, (select t).val.2.1 i • (select t).val.1.1 ((select t).val.2.2 i)) =
    ∑ i, (select t).val.1.2 i • (select t).val.1.1 i at he
  rw [hp] at he
  exact he

/-- The reduction also applies when the original weights belong to the simplex
almost everywhere. The selected weights are normalized everywhere and preserve
the original moment almost everywhere. -/
theorem exists_measurable_fin_convexCombination_reduction_ae
    {N : ℕ} (hN : 0 < N) (μ : Measure T)
    (x : T → Fin N → E) (w : T → Fin N → ℝ)
    (hx : Measurable x) (hw : Measurable w)
    (hs : ∀ᵐ t ∂μ, (∀ i, 0 ≤ w t i) ∧ (∑ i, w t i) = 1) :
    ∃ (v : T → Fin (Module.finrank ℝ E + 1) → ℝ)
      (idx : T → Fin (Module.finrank ℝ E + 1) → Fin N),
      Measurable v ∧ Measurable idx ∧
        (∀ t, (∀ i, 0 ≤ v t i) ∧ (∑ i, v t i) = 1) ∧
        ∀ᵐ t ∂μ, (∑ i, v t i • x t (idx t i)) = ∑ i, w t i • x t i := by
  classical
  let i₀ : Fin N := ⟨0, hN⟩
  let w₀ : Fin N → ℝ := fun i ↦ if i = i₀ then 1 else 0
  let good := {t : T | (∀ i, 0 ≤ w t i) ∧ (∑ i, w t i) = 1}
  have hwc (i : Fin N) : Measurable (fun t ↦ w t i) := (measurable_pi_apply i).comp hw
  have hn : MeasurableSet {t : T | ∀ i, 0 ≤ w t i} := by
    rw [← Set.iInter_ofPred]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hwc i)
  have he : MeasurableSet {t : T | (∑ i, w t i) = 1} :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ hwc i) measurable_const
  have hgood : MeasurableSet good := hn.inter he
  let w' := good.piecewise w (fun _ ↦ w₀)
  have hw' : Measurable w' := hw.piecewise hgood measurable_const
  have hnorm (t : T) : (∀ i, 0 ≤ w' t i) ∧ (∑ i, w' t i) = 1 := by
    by_cases h : t ∈ good
    · have hwt : w' t = w t := piecewise_eq_of_mem good w _ h
      rw [hwt]
      exact h
    · have hwt : w' t = w₀ := piecewise_eq_of_notMem good w _ h
      rw [hwt]
      refine ⟨fun i ↦ ?_, by simp [w₀]⟩
      unfold w₀
      split <;> norm_num
  obtain ⟨v, idx, hv, hidx, hmoment⟩ := exists_measurable_fin_convexCombination_reduction
    hN x w' hx hw' (fun t ↦ (hnorm t).1) (fun t ↦ (hnorm t).2)
  refine ⟨v, idx, hv, hidx, fun t ↦ ⟨(hmoment t).1, (hmoment t).2.1⟩, ?_⟩
  filter_upwards [hs] with t ht
  have hwt : w' t = w t := piecewise_eq_of_mem good w _ ht
  simpa only [hwt] using (hmoment t).2.2

end DynamicalSystems.ConvexAnalysis

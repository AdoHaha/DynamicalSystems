/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory.WeightedPicard
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Backward linear adjoint equation with integrable coefficients

Time reversal reduces the terminal-value problem to a forward linear
Carathéodory equation. Weighted Picard iteration gives a solution on the
entire interval for an arbitrary interval-integrable operator coefficient.
-/

public section

open Set Filter MeasureTheory
open scoped Interval Topology

namespace DynamicalSystems

section LinearVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An integrable operator field applied to a continuous arc is interval integrable. -/
theorem intervalIntegrable_apply_of_continuousOn
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E}
    (hA : IntervalIntegrable A volume a b) {p : ℝ → E}
    (hp : ContinuousOn p (Icc a b)) :
    IntervalIntegrable (fun s ↦ A s (p s)) volume a b := by
  have hc : ContinuousOn p (uIcc a b) := uIcc_of_le hab ▸ hp
  refine (hA.norm.mul_continuousOn hc.norm).mono_fun' ?_
    (Eventually.of_forall fun s ↦ (A s).le_opNorm (p s))
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (F := E)).continuous.comp_aestronglyMeasurable₂
    hA.def'.aestronglyMeasurable
    ((hc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)

/-- The backward Volterra equation and its forward-base-point form agree
when the shared integrand is interval integrable. -/
theorem backwardVolterra_iff_forward {a b : ℝ} (hab : a ≤ b) (p f : ℝ → E)
    (hf : IntervalIntegrable f volume a b) :
    (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, f s) ↔
      (∀ t ∈ Icc a b, p t = p a - ∫ s in a..t, f s) := by
  have hsplit (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ s in a..t, f s) + (∫ s in t..b, f s) = ∫ s in a..b, f s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.subinterval left_mem_uIcc (uIcc_of_le hab ▸ ht))
      (hf.subinterval (uIcc_of_le hab ▸ ht) right_mem_uIcc)
  constructor
  · intro hp t ht
    rw [hp t ht, hp a (left_mem_Icc.mpr hab), ← hsplit t ht]
    abel
  · intro hp t ht
    rw [hp t ht, hp b (right_mem_Icc.mpr hab), ← hsplit t ht]
    abel

/-- A terminal value and integrable linear coefficient and forcing admit a
continuous backward Volterra solution. -/
theorem exists_backward_linearVolterra [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {A : ℝ → E →L[ℝ] E} (hA : IntervalIntegrable A volume a b)
    {r : ℝ → E} (hr : IntervalIntegrable r volume a b) (pT : E) :
    ∃ p : ℝ → E, Continuous p ∧ p b = pT ∧
      IntervalIntegrable (fun s ↦ A s (p s) + r s) volume a b ∧
      (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s (p s) + r s)) ∧
      ∀ t ∈ Icc a b, p t = p a - ∫ s in a..t, (A s (p s) + r s) := by
  let Ar (s : ℝ) := A (-s)
  let rr (s : ℝ) := r (-s)
  let f (s : ℝ) (x : E) := Ar s x + rr s
  have habr : -b ≤ -a := neg_le_neg hab
  have hAr : IntervalIntegrable Ar volume (-b) (-a) :=
    (IntervalIntegrable.iff_comp_neg (by finiteness)).1 hA.symm
  have hrr : IntervalIntegrable rr volume (-b) (-a) :=
    (IntervalIntegrable.iff_comp_neg (by finiteness)).1 hr.symm
  have hint (γ : C(Icc (-b) (-a), E)) :
      IntervalIntegrable (fun s ↦ f s (γ (projIcc (-b) (-a) habr s))) volume (-b) (-a) := by
    have hc : Continuous (fun s ↦ γ (projIcc (-b) (-a) habr s)) :=
      γ.continuous.comp continuous_projIcc
    exact (intervalIntegrable_apply_of_continuousOn habr hAr hc.continuousOn).add hrr
  have hlip : ∀ᵐ s ∂volume.restrict (Ioc (-b) (-a)),
      ∀ x y, ‖f s x - f s y‖ ≤ ‖Ar s‖ * ‖x - y‖ := by
    refine Eventually.of_forall fun s x y ↦ ?_
    simp only [f, add_sub_add_right_eq_sub, ← map_sub]
    exact (Ar s).le_opNorm (x - y)
  obtain ⟨γ, hγ, -⟩ := exists_unique_caratheodory_solution_on_Icc
    f (fun s ↦ ‖Ar s‖) habr pT hint hAr.norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hlip
  let p (t : ℝ) := γ (projIcc (-b) (-a) habr (-t))
  have hpc : Continuous p := γ.continuous.comp (continuous_projIcc.comp continuous_neg)
  have heq : ∀ t ∈ Icc a b, p t = pT + ∫ s in t..b, (A s (p s) + r s) := by
    intro t ht
    have ht' : -t ∈ Icc (-b) (-a) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    have he := hγ (-t) ht'
    change p t = pT + ∫ s in (-b)..(-t),
      (A (-s) (γ (projIcc (-b) (-a) habr s)) + r (-s)) at he
    have hflip := intervalIntegral.integral_comp_neg
      (f := fun s ↦ A s (p s) + r s) (a := -b) (b := -t)
    change (∫ s in (-b)..(-t), (A (-s) (γ (projIcc (-b) (-a) habr (- -s))) + r (-s))) =
      ∫ s in (- -t)..(- -b), (A s (p s) + r s) at hflip
    simp only [neg_neg] at hflip
    rwa [hflip] at he
  have hpb : p b = pT := by simpa using heq b (right_mem_Icc.mpr hab)
  have hback : ∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s (p s) + r s) :=
    hpb ▸ heq
  have hi := (intervalIntegrable_apply_of_continuousOn hab hA hpc.continuousOn).add hr
  exact ⟨p, hpc, hpb, hi, hback, (backwardVolterra_iff_forward hab p _ hi).mp hback⟩

end LinearVolterra

/-- An integrable Hilbert-space operator coefficient and integrable forcing
give a continuous adjoint arc with any prescribed terminal value. -/
theorem exists_backward_linearAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {A : ℝ → E →L[ℝ] E} (hA : IntervalIntegrable A volume a b)
    {r : ℝ → E} (hr : IntervalIntegrable r volume a b) (pT : E) :
    ∃ p : ℝ → E, Continuous p ∧ p b = pT ∧
      IntervalIntegrable (fun s ↦ (A s).adjoint (p s) + r s) volume a b ∧
      (∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, ((A s).adjoint (p s) + r s)) ∧
      ∀ t ∈ Icc a b, p t = p a - ∫ s in a..t, ((A s).adjoint (p s) + r s) := by
  have hAadj : IntervalIntegrable (fun s ↦ (A s).adjoint) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hA ⊢
    refine hA.norm.mono'
      (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun s ↦ le_of_eq (ContinuousLinearMap.adjoint.norm_map (A s))
  exact exists_backward_linearVolterra hab hAadj hr pT

end DynamicalSystems

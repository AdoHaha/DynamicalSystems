/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.MeasurablePathConstraintPMP

/-!
# State-constrained necessity for a finite set of actions

Measurable simplex weights describe the relaxed choices among finitely many
smooth fields. The PMP comparison against the simplex vertices gives an
almost-everywhere minimum over the original action set.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology

namespace OptimalControl

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {T : ℝ}

local notation "Weights" => ι → ℝ
local notation "Time" => Icc (0 : ℝ) T

/-- Nonnegative weights with total mass one, represented as a set in the
finite-dimensional space of weights. -/
def finiteActionSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem finiteActionSimplex_isCompact : IsCompact (finiteActionSimplex ι) := by
  have he : finiteActionSimplex ι = (⋂ i, {w : Weights | 0 ≤ w i}) ∩
      {w : Weights | ∑ i, w i = 1} := by
    ext w
    simp [finiteActionSimplex]
  have hc : IsClosed (finiteActionSimplex ι) := by
    rw [he]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  apply (isCompact_Icc (a := (0 : Weights)) (b := 1)).of_isClosed_subset hc
  intro w hw
  refine ⟨hw.1, fun i ↦ ?_⟩
  have h := Finset.single_le_sum (f := w) (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
  change w i ≤ (1 : ℝ)
  exact h.trans_eq hw.2

theorem finiteActionSimplex_convex : Convex ℝ (finiteActionSimplex ι) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hu.2, hv.2, mul_one, mul_one, hab]

theorem finiteActionSimplex_single [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ finiteActionSimplex ι := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases h : j = i <;> simp [h]
  · simp [Pi.single_apply, Finset.sum_ite_eq']

/-- The state field of a finite-action law is linear in its simplex weights. -/
def finiteActionDynamics
    (f : ι → Time × E → E) (Df : ι → Time × E → E →L[ℝ] E)
    (hf : ∀ i, Continuous (f i)) (hDf : ∀ i, Continuous (Df i))
    (hder : ∀ i t x, HasFDerivAt (fun y ↦ f i (t, y)) (Df i (t, x)) x) :
    SmoothControlDynamics T E Weights where
  field z := ∑ i, z.2.1 i • f i (z.1, z.2.2)
  field_continuous := continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_snd.fst).smul
      ((hf i).comp (continuous_fst.prodMk continuous_snd.snd))
  derivative z := ∑ i, (z.2.1 i • (Df i (z.1, z.2.2)).comp (snd ℝ Weights E) +
    ((proj i : Weights →L[ℝ] ℝ).comp (fst ℝ Weights E)).smulRight (f i (z.1, z.2.2)))
  derivative_continuous := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).comp continuous_snd.fst).smul
      (((hDf i).comp (continuous_fst.prodMk continuous_snd.snd)).clm_comp continuous_const)).add
      ((smulRightL ℝ (Weights × E) E ((proj i).comp (fst ℝ Weights E))).continuous.comp
        ((hf i).comp (continuous_fst.prodMk continuous_snd.snd)))
  hasFDerivAt_field t q := by
    apply HasFDerivAt.fun_sum
    intro i _
    exact ((proj i : Weights →L[ℝ] ℝ).hasFDerivAt.comp q (fst ℝ Weights E).hasFDerivAt).smul
      ((hder i t q.2).comp q (snd ℝ Weights E).hasFDerivAt)

/-- At each time the state Jacobian is the same weighted sum of the
original state Jacobians. -/
theorem finiteActionDynamics_stateCoefficient
    (f : ι → Time × E → E) (Df : ι → Time × E → E →L[ℝ] E)
    (hf : ∀ i, Continuous (f i)) (hDf : ∀ i, Continuous (Df i))
    (hder : ∀ i t x, HasFDerivAt (fun y ↦ f i (t, y)) (Df i (t, x)) x)
    (hT : 0 ≤ T) (u : MeasurableControl T Weights) (γ : C(Time, E)) (t : ℝ) :
    (finiteActionDynamics f Df hf hDf hder).measurableStateCoefficient hT u γ t =
      ∑ i, u (projIcc 0 T hT t) i • (Df i (projIcc 0 T hT t, γ (projIcc 0 T hT t))) := by
  ext x
  simp [SmoothControlDynamics.measurableStateCoefficient, finiteActionDynamics]

variable [CompleteSpace E] [FiniteDimensional ℝ E]
variable {Y Ω : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]

set_option maxHeartbeats 450000 in
-- Unfolding the finite weighted field identifies its Hamiltonian at every vertex.
/-- A locally optimal measurable relaxed law among finitely many actions
has a normal bounded-variation adjoint and selects a minimum across the
original actions. The endpoint correction varies the weights in a two-sided
slice and the inward variation varies them toward an admissible weight law. -/
theorem exists_normal_finiteActionPathConstraintPMP
    (f : ι → Time × E → E) (Df : ι → Time × E → E →L[ℝ] E)
    (hf : ∀ i, Continuous (f i)) (hDf : ∀ i, Continuous (Df i))
    (hder : ∀ i t x, HasFDerivAt (fun y ↦ f i (t, y)) (Df i (t, x)) x)
    (hT : 0 ≤ T) (x₀ : E) (u : MeasurableControl T Weights) (γ : C(Time, E))
    (hu : ∀ t, u t ∈ finiteActionSimplex ι)
    (hγ : (finiteActionDynamics f Df hf hDf hder).IsMeasurableTrajectory hT x₀ u γ)
    (κ : C(Ω, Time)) (g : Ω × E → ℝ) (hg : Continuous g)
    (Dg : Ω × E → E →L[ℝ] ℝ) (hDg : Continuous Dg)
    (hgd : ∀ q x, HasFDerivAt (fun y ↦ g (q, y)) (Dg (q, x)) x)
    (J : E → ℝ) (H : E → Y) (J' : E →L[ℝ] ℝ) (H' : E →L[ℝ] Y)
    (hJ : HasFDerivAt J J' (γ ⟨T, hT, le_rfl⟩))
    (hH : HasStrictFDerivAt H H' (γ ⟨T, hT, le_rfl⟩))
    (hfeas : ∀ q, g (q, γ (κ q)) ≤ 0)
    (hopt : ∀ᶠ z : MeasurableControl T Weights × C(Time, E) in 𝓝 (u, γ),
      (∀ t, z.1 t ∈ finiteActionSimplex ι) →
      (finiteActionDynamics f Df hf hDf hder).IsMeasurableTrajectory hT x₀ z.1 z.2 →
      H (z.2 ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) →
      (∀ q, g (q, z.2 (κ q)) ≤ 0) → J (γ ⟨T, hT, le_rfl⟩) ≤ J (z.2 ⟨T, hT, le_rfl⟩))
    (R : Y →L[ℝ] MeasurableControl T Weights)
    (hRmem : ∀ᶠ y in 𝓝 (0 : Y), ∀ t, (u + R y) t ∈ finiteActionSimplex ι)
    (hR : ∀ y, ∃ v, (finiteActionDynamics f Df hf hDf hder).IsMeasurableVariation hT u γ
      (R y) v ∧ H' (v ⟨T, hT, le_rfl⟩) = y)
    (hinward : ∃ w v, (∀ t, w t ∈ finiteActionSimplex ι) ∧
      (finiteActionDynamics f Df hf hDf hder).IsMeasurableVariation hT u γ (w - u) v ∧
      H' (v ⟨T, hT, le_rfl⟩) = 0 ∧
      ∀ q, g (q, γ (κ q)) = 0 → Dg (q, γ (κ q)) (v (κ q)) < 0) :
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure Ω) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ q, g (q, γ (κ q)) ∂μ) = 0 ∧
      μ {q | g (q, γ (κ q)) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint Ω T hT κ (fun q ↦ Dg (q, γ (κ q))) μ
        (fun t ↦ ∑ i, u (projIcc 0 T hT t) i • (Df i (projIcc 0 T hT t, γ (projIcc 0 T hT t))))
        (α • J' + l.comp H') p ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        ∀ j, (∑ i, u (projIcc 0 T hT t) i * p t (f i (projIcc 0 T hT t, γ (projIcc 0 T hT t)))) ≤
          p t (f j (projIcc 0 T hT t, γ (projIcc 0 T hT t))) := by
  classical
  let D := finiteActionDynamics f Df hf hDf hder
  obtain ⟨α, l, μ, p, hα, hμ, hcomp, hsupp, hp, hmin⟩ :=
    D.exists_normal_measurablePathConstraintPMP_measurableState hT x₀ u γ hγ
      (finiteActionSimplex ι) finiteActionSimplex_isCompact finiteActionSimplex_convex hu
      κ g hg Dg hDg hgd J H J' H' hJ hH hfeas hopt R hRmem hR hinward
  refine ⟨α, l, μ, p, hα, hμ, hcomp, hsupp, ?_, ?_⟩
  · rw [← funext (finiteActionDynamics_stateCoefficient f Df hf hDf hder hT u γ)]
    exact hp
  · filter_upwards [hmin] with t ht
    intro j
    let s := projIcc 0 T hT t
    let L : Weights →L[ℝ] ℝ :=
      ∑ i, (p t (f i (s, γ s))) • (proj i : Weights →L[ℝ] ℝ)
    have he (v : Weights) : p t (D.field (s, v, γ s)) = L v := by
      simp [D, L, finiteActionDynamics, smul_eq_mul, mul_comm]
    have hconv : ConvexOn ℝ (finiteActionSimplex ι) (fun v ↦ p t (D.field (s, v, γ s))) := by
      simp_rw [he]
      exact L.toLinearMap.convexOn finiteActionSimplex_convex
    have hh := ht hconv (Pi.single j (1 : ℝ)) (finiteActionSimplex_single j)
    change p t (D.field (s, u s, γ s)) ≤ p t (D.field (s, Pi.single j 1, γ s)) at hh
    rw [he, he] at hh
    simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply, proj_apply, smul_eq_mul] at hh
    simpa [Pi.single_apply, Finset.sum_ite_eq', mul_comm] using hh

end OptimalControl

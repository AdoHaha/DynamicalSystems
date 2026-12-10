/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.CompactOccupationMayerPMP
public import DynamicalSystems.OptimalControl.ContinuousTime.LinearGrowthControlExistence
public import DynamicalSystems.OptimalControl.ContinuousTime.OccupationHamiltonianMinimum
public import DynamicalSystems.Mathlib.Analysis.ODE.IntegralGronwall
import DynamicalSystems.OptimalControl.ContinuousTime.AffineControlPath
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Existence and normal necessity for autonomous Mayer problems

The occupation trajectory produced by linear-growth existence satisfies the
optimality premise of compact Mayer necessity. Encoding the fixed initial
state by a regular equality leaves the terminal state free. In this case,
the terminal equation and uniqueness of the homogeneous adjoint give normality.
-/

public section

open Set MeasureTheory DynamicalSystems
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

namespace OptimalControl.LinearGrowthProblem

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

/-- A feasible autonomous linear-growth Mayer problem with compact controls,
a fixed initial state, and free terminal state has a minimizer satisfying
normal adjoint, terminal, and occupation Hamiltonian comparison conditions. -/
theorem exists_normalMayerPMP_of_linearGrowth
    (P : LinearGrowthProblem E U) {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hdyn : P.dynamics = fun _ ↦ F) (hF : Continuous (Function.uncurry F))
    (hDF : Continuous (Function.uncurry DF)) (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (hcost : P.runningCost = fun _ _ _ ↦ 0) (hterminal : ContDiff ℝ 1 P.terminalCost)
    (htarget : P.target = univ) (hstate : ∀ t, P.stateConstraint t = univ)
    (hfeasible : ∃ γ ρ, P.RelaxedAdmissible γ ρ) :
    ∃ (γ : P.Path) (ρ : P.Relaxed), P.RelaxedAdmissible γ ρ ∧
      (∀ ζ σ, P.RelaxedAdmissible ζ σ → P.relaxedCost γ ρ ≤ P.relaxedCost ζ σ) ∧
      let T := P.horizon
      let proj := projIcc 0 T P.horizon_pos.le
      let A := fun s ↦ ∫ u, DF (γ (proj s)) u ∂ρ.kernel (proj s)
      ∃ (c : ℝ) (p : ℝ → E), 0 < c ∧ Continuous p ∧
        (∀ s ∈ Icc 0 T, p s = p T + ∫ r in s..T, (A r).adjoint (p r)) ∧
        (∀ v : E, -⟪p T, v⟫ = c * fderiv ℝ P.terminalCost (γ (timeEnd T P.horizon_pos.le)) v) ∧
        ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ u,
          (∫ v, -⟪p s, F (γ (proj s)) v⟫ ∂ρ.kernel (proj s)) ≤ -⟪p s, F (γ (proj s)) u⟫ := by
  obtain ⟨γ, ρ, hadm, hmin⟩ := P.exists_relaxed_minimizer_global hfeasible
  refine ⟨γ, ρ, hadm, hmin, ?_⟩
  let T := P.horizon
  let t₀ := timeZero T P.horizon_pos.le
  let t₁ := timeEnd T P.horizon_pos.le
  let proj := projIcc 0 T P.horizon_pos.le
  let A (s : ℝ) := ∫ u, DF (γ (proj s)) u ∂ρ.kernel (proj s)
  have hstart : γ t₀ = P.initial := by simpa [t₀, T, IsRelaxedTrajectory] using hadm.1 t₀
  have hsol : IsRelaxedTrajectory P.horizon_pos (fun _ ↦ F) (γ t₀)
      (BoundedContinuousFunction.mkOfCompact γ.toContinuousMap) ρ := by
    rw [hstart, ← hdyn]
    exact hadm.1
  let Φ (z : E × E) := P.terminalCost z.2
  let DG := ContinuousLinearMap.fst ℝ E E
  let DΦ := (fderiv ℝ P.terminalCost (γ t₁)).comp (ContinuousLinearMap.snd ℝ E E)
  have hΦ : ContDiffAt ℝ 1 Φ (γ t₀, γ t₁) :=
    (hterminal.comp contDiff_snd).contDiffAt
  have hΦ' : HasFDerivAt Φ DΦ (γ t₀, γ t₁) :=
    (hterminal.differentiable (by norm_num) (γ t₁)).hasFDerivAt.comp (γ t₀, γ t₁) hasFDerivAt_snd
  have hreg : Function.Surjective DG := fun x ↦ ⟨(x, 0), rfl⟩
  obtain ⟨c, p, hc, hp, hn, hi, hback, htrans, hcomp⟩ :=
    exists_compactOccupationMayerPMP P.horizon_pos hF hDF hder γ.toContinuousMap ρ univ
      isOpen_univ (mem_univ _) Φ Prod.fst DΦ DG hsol hΦ contDiff_fst.contDiffAt hΦ'
      hasFDerivAt_fst hreg (by
        intro ζ σ _ hz he
        change ζ t₀ = γ t₀ at he
        rw [← hdyn, he, hstart] at hz
        have hζ := hmin (BoundedContinuousFunction.mkOfCompact ζ) σ
          ⟨hz, by rw [htarget]; trivial, fun t ↦ by rw [hstate t]; trivial⟩
        simpa [relaxedCost, hcost, Φ] using hζ)
  have hterminal_eq (v : E) : -⟪p T, v⟫ = c * fderiv ℝ P.terminalCost (γ t₁) v := by
    simpa [DΦ] using htrans (0, v) rfl
  refine ⟨c, p, ?_, hp, hback, hterminal_eq, ?_⟩
  · by_contra h
    have hc₀ : c = 0 := le_antisymm (le_of_not_gt h) hc
    have hpt : p T = 0 := by
      have he := hterminal_eq (p T)
      simpa [hc₀] using he
    have hp₀ : p 0 ≠ 0 := (hn.resolve_left (by simp [hc₀])).resolve_right (not_not_intro hpt)
    have hA : IntervalIntegrable A volume 0 T :=
      intervalIntegrable_relaxed_average P.horizon_pos hDF ρ γ.toContinuousMap
    have hAadj : IntervalIntegrable (fun s ↦ -(A s).adjoint) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le P.horizon_pos.le] at hA ⊢
      refine hA.norm.mono' ?_ (Filter.Eventually.of_forall fun s ↦ by
        simp [ContinuousLinearMap.adjoint.norm_map])
      exact (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable
        hA.aestronglyMeasurable).neg
    have hfwd := (backwardVolterra_iff_forward P.horizon_pos.le p
      (fun s ↦ (A s).adjoint (p s)) hi).1 hback
    exact linearIntegralEquation_ne_zero_of_initial_ne_zero P.horizon_pos.le hAadj hp.continuousOn
      (fun t ht ↦ by simpa [intervalIntegral.integral_neg, sub_eq_add_neg] using hfwd t ht) hp₀ T
      (right_mem_Icc.mpr P.horizon_pos.le) hpt
  · let H (t : ControlTime T) (u : U) := -⟪p (t : ℝ), F (γ t) u⟫
    have hH : Continuous (Function.uncurry H) :=
      ((hp.comp (continuous_subtype_val.comp continuous_fst)).inner
        (hF.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd))).neg
    have hcompare : ∀ σ : P.Relaxed,
        (∫ s in 0..T, ∫ u, H (proj s) u ∂ρ.kernel (proj s)) ≤
          ∫ s in 0..T, ∫ u, H (proj s) u ∂σ.kernel (proj s) := by
      intro σ
      let avg (κ : P.Relaxed) (s : ℝ) := ∫ u, H (proj s) u ∂κ.kernel (proj s)
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
      have hint (κ : P.Relaxed) : IntervalIntegrable (avg κ) volume 0 T :=
        intervalIntegrable_horizon_extend P.horizon_pos
          (κ.stronglyMeasurable_average hH.stronglyMeasurable).measurable
          (fun t ↦ norm_relaxed_average_le (κ.kernel t) (fun u ↦ hB (t, u) (mem_univ _)))
      rw [← sub_nonpos, ← intervalIntegral.integral_sub (hint ρ) (hint σ)]
      have hf (κ : P.Relaxed) (s : ℝ) :
          Integrable (fun u ↦ F (γ (proj s)) u) (κ.kernel (proj s)) :=
        (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hh := hcomp σ
      refine (le_of_eq (intervalIntegral.integral_congr fun s hs ↦ ?_)).trans hh
      have hs' : s ∈ Icc 0 T := uIcc_of_le P.horizon_pos.le ▸ hs
      have he : (proj s : ℝ) = s := congrArg Subtype.val (projIcc_of_mem P.horizon_pos.le hs')
      simp only [avg, H, he, integral_neg, integral_inner (hf ρ s), integral_inner (hf σ s),
        inner_sub_right, BoundedContinuousFunction.coe_toContinuousMap]
      ring
    filter_upwards [ae_minimum_of_occupationComparisons P.horizon_pos ρ hH hcompare,
      ae_restrict_mem measurableSet_Ioc] with s hmin hs u
    have he : (projIcc 0 P.horizon P.horizon_pos.le s : ℝ) = s :=
      congrArg Subtype.val (projIcc_of_mem P.horizon_pos.le (Ioc_subset_Icc_self hs))
    simpa only [H, he] using hmin u

end OptimalControl.LinearGrowthProblem

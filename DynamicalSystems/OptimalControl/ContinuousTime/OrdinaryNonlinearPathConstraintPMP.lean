/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.CompactRelaxedPathTerminalEqualityPMP
import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryComparisonEndpointRepair
import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryPathResponseInequality

/-! Ordinary state-constrained necessity with exact nonlinear terminal repair. -/

open Set Filter MeasureTheory ContinuousLinearMap DynamicalSystems
open scoped Topology

namespace OptimalControl

variable {E U Ω Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] {T : ℝ}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [CompactSpace U] [Nonempty U] in
/-- Paths driven by a measurable ordinary control, represented by the occupation
measure of its graph. -/
def ordinaryComparisonPaths (hT : 0 < T) (F : E → U → E) (x₀ : E) :
    Set C(ControlTime T, E) :=
  {z | ∃ (u : ControlTime T → U) (hu : Measurable u),
    IsRelaxedTrajectory hT (fun _ ↦ F) x₀ (BoundedContinuousFunction.mkOfCompact z)
      (RelaxedControl.ofControl (horizonProbability T hT) u hu)}

/-- Uniform continuous ordinary approximations of a two-sided comparison
family realize the endpoint and preserve its inward response. The assumption
is imposed only on endpoint-tangent responses that have strict linearized
path slack. -/
def HasOrdinaryPathCorrection (S : Set C(ControlTime T, E)) (γ v : C(ControlTime T, E))
    (R : Y →L[ℝ] C(ControlTime T, E)) : Prop :=
  ∃ (solve : ℝ × Y → C(ControlTime T, E)) (r : ℝ),
    solve 0 = γ ∧ 0 < r ∧ HasFDerivAt solve (pathCorrectionDerivative v R) 0 ∧
    ∀ η > 0, ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0,
      ∃ z : Metric.closedBall (0 : Y) (r * s) → C(ControlTime T, E),
        Continuous z ∧ ∀ y, z y ∈ S ∧ ‖z y - solve (s, y)‖ ≤ η * s

set_option maxHeartbeats 650000 in
-- Exact terminal repair supplies the directional cost inequality for ordinary comparisons.
/-- An ordinary optimum with a nonlinear terminal equality and active path
inequalities satisfies a normal Hamiltonian minimum over its compact action
space. Two-sided endpoint corrections are supplied by continuous families
of actual ordinary approximations, and the directional path qualification
keeps the repaired comparisons feasible. Nearby endpoint directions need
linearized responses, which may come from different comparison laws in
opposite directions. `DF` is the state linearization in those responses. -/
theorem exists_normal_ordinaryPathConstraintPMP_with_terminalEquality (hT : 0 < T)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (γ : C(ControlTime T, E)) (u : ControlTime T → U) (hu : Measurable u)
    (κ : C(Ω, ControlTime T)) (g : Ω × E → ℝ) (hg : Continuous g)
    (Dg : Ω × E → E →L[ℝ] ℝ) (hDg : Continuous Dg)
    (hgd : ∀ q x, HasFDerivAt (fun y ↦ g (q, y)) (Dg (q, x)) x)
    (J : E → ℝ) (H : E → Y) (J' : E →L[ℝ] ℝ) (H' : E →L[ℝ] Y)
    (hJ : HasFDerivAt J J' (γ (timeEnd T hT.le)))
    (hH : HasStrictFDerivAt H H' (γ (timeEnd T hT.le)))
    (hfeas : ∀ q, g (q, γ (κ q)) ≤ 0)
    (hopt : ∀ᶠ z : C(ControlTime T, E) in 𝓝 γ, (∀ q, g (q, z (κ q)) ≤ 0) →
      z ∈ ordinaryComparisonPaths hT F (γ (timeZero T hT.le)) →
      H (z (timeEnd T hT.le)) = H (γ (timeEnd T hT.le)) →
      J (γ (timeEnd T hT.le)) ≤ J (z (timeEnd T hT.le)))
    (R : Y →L[ℝ] C(ControlTime T, E)) (hR : ∀ y, H' (R y (timeEnd T hT.le)) = y) :
    let ν := horizonProbability T hT
    let ρ := RelaxedControl.ofControl ν u hu
    let S := ordinaryComparisonPaths hT F (γ (timeZero T hT.le))
    IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
      (BoundedContinuousFunction.mkOfCompact γ) ρ →
    (∀ᶠ y in 𝓝 (0 : Y),
      ∃ σ v, IsRelaxedPathResponse hT F DF γ ρ σ v ∧ H' (v (timeEnd T hT.le)) = y) →
    (∀ σ v, IsRelaxedPathResponse hT F DF γ ρ σ v →
      H' (v (timeEnd T hT.le)) = 0 →
      (∃ ε > 0, ∀ q, g (q, γ (κ q)) + Dg (q, γ (κ q)) (v (κ q)) ≤ -ε) →
      HasOrdinaryPathCorrection S γ v R) →
    (∃ σ v, IsRelaxedPathResponse hT F DF γ ρ σ v ∧
      H' (v (timeEnd T hT.le)) = 0 ∧
      ∀ q, g (q, γ (κ q)) = 0 → Dg (q, γ (κ q)) (v (κ q)) < 0) →
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure Ω) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ q, g (q, γ (κ q)) ∂μ) = 0 ∧
      μ {q | g (q, γ (κ q)) ≠ 0} = 0 ∧
      IsPathMeasureAdjoint Ω T hT.le κ (fun q ↦ Dg (q, γ (κ q))) μ
        (fun s ↦ relaxedPathField hT DF ρ s (γ (projIcc 0 T hT.le s)))
        (α • J' + l.comp H') p ∧
      ∀ᵐ t : ControlTime T ∂ν.toMeasure, ∀ v, p t (F (γ t) (u t)) ≤ p t (F (γ t) v) := by
  intro ν ρ S _hγ hRange hApprox hinward
  let C := pathReadout κ g hg
  let DC := pathReadoutDerivative κ Dg hDg γ
  let finish := timeEnd T hT.le
  let J₀ (z : C(ControlTime T, E)) := J (z finish)
  let H₀ (z : C(ControlTime T, E)) := H (z finish)
  let ev := ContinuousMap.evalCLM ℝ (M := E) finish
  let DJ := J'.comp ev
  let DH := H'.comp ev
  have hC : HasFDerivAt C DC γ := (hasStrictFDerivAt_pathReadout κ g Dg hg hDg hgd γ).hasFDerivAt
  have hJ₀ : HasFDerivAt J₀ DJ γ := hJ.comp γ ev.hasFDerivAt
  have hH₀ : HasStrictFDerivAt H₀ DH γ := hH.comp γ ev.hasStrictFDerivAt
  have hDR : DH.comp R = .id ℝ Y := by ext y; exact hR y
  have hHcont : ∃ r > 0, ContinuousOn H₀ (Metric.ball γ r) := by
    obtain ⟨_, V, hV, hLip⟩ := hH₀.exists_lipschitzOnWith
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨r, hr, hLip.continuousOn.mono hsub⟩
  have hopt₀ : IsLocalMinOn J₀ {z | (z ∈ S ∧ H₀ z = H₀ γ) ∧ C z ≤ 0} γ := by
    filter_upwards [hopt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz'
    exact hz hz'.2 hz'.1.1 hz'.1.2
  obtain ⟨α, l, μ, p, hα, hμ, hcomp, hsupp, hp, hmin⟩ :=
    exists_normal_compactPathConstraintPMP_of_response_inequality hT hF hDF γ ρ κ
      g hg Dg hDg J' H' hfeas hRange (fun σ v hv ht hslack ↦ by
        obtain ⟨solve, r, hsolve₀, hr, hsolve, hfamily⟩ := hApprox σ v hv ht hslack
        have hpaths := exists_ordinary_comparison_firstOrder_of_ballApprox hsolve
          (fun s y ↦ pathCorrectionDerivative_apply v R (s, y))
          (hsolve₀.symm ▸ hH₀.hasFDerivAt) (hsolve₀.symm ▸ hHcont) ht hDR hr hfamily
        obtain ⟨ε, hε, hstrict⟩ := hslack
        change 0 ≤ DJ v
        exact costDerivative_nonneg_of_uniformInward_ordinaryApproximations hJ₀ hC hfeas hopt₀ hε
          (by simpa only [C, DC, pathReadout_apply, pathReadoutDerivative_apply] using hstrict)
          (fun η hη ↦ by
            filter_upwards [hpaths η hη] with s hs
            obtain ⟨z, hz, he, hc⟩ := hs
            exact ⟨z, ⟨hz, hsolve₀ ▸ he⟩, hsolve₀ ▸ hc⟩)) hinward
  refine ⟨α, l, μ, p, hα, hμ, hcomp, hsupp, hp, ?_⟩
  filter_upwards [hmin, RelaxedControl.kernel_ofControl_ae_dirac (ν := ν) u hu] with t ht he v
  exact (by simpa only [ρ, he, integral_dirac] using ht v)

end OptimalControl

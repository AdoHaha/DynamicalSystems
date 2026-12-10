/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryFiniteDwellFamiliesLocal
import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryNonlinearPathConstraintPMP
import DynamicalSystems.OptimalControl.ContinuousTime.AffineControlPath

/-!
# Finite-action ordinary approximations for nonlinear path comparisons

Continuity of the integrated action weights permits common dwell cells on each
compact correction ball. The resulting actual switched trajectories supply the
ordinary approximations used in nonlinear endpoint repair.
-/

open Set Filter MeasureTheory DynamicalSystems
open scoped Interval Topology

namespace OptimalControl

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] {T : ℝ}

/-- The clamped Carathéodory equation of a measurable ordinary control is
also the relaxed equation for the occupation measure of that control. -/
theorem mem_ordinaryComparisonPaths_of_caratheodory (hT : 0 < T)
    {F : E → U → E} (hF : Continuous (Function.uncurry F)) {x₀ : E}
    {x : C(ControlTime T, E)} {u : ℝ → U} (hu : Measurable u)
    (hx : IsCaratheodorySolutionOn (fun s ↦ x (projIcc 0 T hT.le s))
      (fun s y ↦ F y (u s)) 0 x₀ (Icc 0 T)) : x ∈ ordinaryComparisonPaths hT F x₀ := by
  let ν := horizonProbability T hT
  let v (s : ControlTime T) := u s
  have hv : Measurable v := hu.comp measurable_subtype_coe
  refine ⟨v, hv, fun t ↦ ?_⟩
  let g (p : ControlTime T × U) := F (x p.1) p.2
  have hgc : Continuous g := hF.comp ((x.continuous.comp continuous_fst).prodMk continuous_snd)
  change x t = x₀ + T • ∫ p in Ioc (timeZero T hT.le) t ×ˢ univ, g p
    ∂(RelaxedControl.ofControl ν v hv).measure
  rw [RelaxedControl.setIntegral_ofControl ν v hv measurableSet_Ioc g
    hgc.stronglyMeasurable.aestronglyMeasurable, integral_horizon_prefix]
  have he := hx t t.2
  change x (projIcc 0 T hT.le t) = x₀ + ∫ s in 0..(t : ℝ), F (x (projIcc 0 T hT.le s)) (u s) at he
  rw [show projIcc 0 T hT.le t = t from projIcc_of_mem hT.le t.2] at he
  rw [he]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.2.1] at hs
  have hsI : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
  have hproj : (projIcc 0 T hT.le s : ℝ) = s := by rw [projIcc_of_mem hT.le hsI]
  simp only [g, v, hproj]

variable {Y ι : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [CompleteSpace E] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

set_option maxHeartbeats 550000 in
-- Elaborating the compact parameter subtype and the continuous-path spaces uses the extra budget.
/-- A differentiable relaxed comparison built from finitely many actions
supplies the continuous ordinary families needed for exact nonlinear path
correction. The integrated simplex weights must vary continuously on each
perturbation ball. The relaxed trajectories and their ordinary approximations
solve the original dynamics with the same initial state. -/
theorem hasOrdinaryPathCorrection_of_finiteActionRelaxedFamilies (hT : 0 < T)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hD : ∀ x u, HasFDerivAt (fun y ↦ F y u) (DF x u) x)
    (action : ι → U) (fallback : ι) (x₀ : E)
    {γ v : C(ControlTime T, E)} {R : Y →L[ℝ] C(ControlTime T, E)}
    (solve : ℝ × Y → C(ControlTime T, E)) (hsolve₀ : solve 0 = γ)
    (hsolve : HasFDerivAt solve (pathCorrectionDerivative v R) 0)
    {r : ℝ} (hr : 0 < r)
    (hfamily : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0,
      let P := Metric.closedBall (0 : Y) (r * s)
      ∃ w : P → ℝ → ι → ℝ,
        (∀ p t, w p t ∈ finiteActionSimplex ι) ∧
        (∀ p i, StronglyMeasurable (fun t ↦ w p t i)) ∧
        (∀ a b i, Continuous (fun p ↦ ∫ t in a..b, w p t i)) ∧
        Continuous (fun p : P ↦ solve (s, p)) ∧
        ∀ (p : P) (t : ControlTime T), solve (s, p) t = x₀ + ∫ τ in 0..(t : ℝ),
          ∑ i, w p τ i • F (solve (s, p) (projIcc 0 T hT.le τ)) (action i)) :
    HasOrdinaryPathCorrection (ordinaryComparisonPaths hT F x₀) γ v R := by
  refine ⟨solve, r, hsolve₀, hr, hsolve, fun η hη ↦ ?_⟩
  filter_upwards [hfamily, self_mem_nhdsWithin] with s hslice hs
  have hs₀ : 0 < s := hs
  let P := Metric.closedBall (0 : Y) (r * s)
  let hk : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨w, hw, hwm, hwi, hγc, hγ⟩ := hslice
  let f (i : ι) (p : ℝ × E) := F p.2 (action i)
  let df (i : ι) (p : ℝ × E) := DF p.2 (action i)
  have hf (i : ι) : Continuous (f i) := hF.comp (continuous_snd.prodMk continuous_const)
  have hdf (i : ι) : Continuous (df i) := hDF.comp (continuous_snd.prodMk continuous_const)
  obtain ⟨u, z, hzc, hz⟩ := exists_continuous_chattering_approximation_of_continuousDerivative
    hT.le f hf df hdf (fun i _ x ↦ hD x (action i)) x₀ w hw hwm hwi
    (fun p : P ↦ solve (s, p)) hγc hγ fallback (mul_pos hη hs₀)
  refine ⟨z, hzc, fun p ↦ ⟨?_, (hz p).2.2.le⟩⟩
  exact mem_ordinaryComparisonPaths_of_caratheodory hT hF
    ((measurable_of_countable action).comp (hz p).1) (hz p).2.1


/-- A finite-action relaxed correction slice, with continuous trajectory and
integrated-weight coordinates on each compact parameter ball. -/
def HasFiniteActionRelaxedPathCorrection (hT : 0 < T)
    (F : E → U → E) (action : ι → U) (x₀ : E)
    (γ v : C(ControlTime T, E)) (R : Y →L[ℝ] C(ControlTime T, E)) : Prop :=
  ∃ (solve : ℝ × Y → C(ControlTime T, E)) (r : ℝ),
    solve 0 = γ ∧ 0 < r ∧ HasFDerivAt solve (pathCorrectionDerivative v R) 0 ∧
    ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0,
      let P := Metric.closedBall (0 : Y) (r * s)
      ∃ w : P → ℝ → ι → ℝ,
        (∀ p t, w p t ∈ finiteActionSimplex ι) ∧
        (∀ p i, StronglyMeasurable (fun t ↦ w p t i)) ∧
        (∀ a b i, Continuous (fun p ↦ ∫ t in a..b, w p t i)) ∧
        Continuous (fun p : P ↦ solve (s, p)) ∧
        ∀ (p : P) (t : ControlTime T), solve (s, p) t = x₀ + ∫ τ in 0..(t : ℝ),
          ∑ i, w p τ i • F (solve (s, p) (projIcc 0 T hT.le τ)) (action i)

/-- The finite-action relaxed correction data generate genuine ordinary
comparisons to arbitrary uniform precision. -/
theorem HasFiniteActionRelaxedPathCorrection.toOrdinary {hT : 0 < T}
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hD : ∀ x u, HasFDerivAt (fun y ↦ F y u) (DF x u) x)
    {action : ι → U} (fallback : ι) {x₀ : E}
    {γ v : C(ControlTime T, E)} {R : Y →L[ℝ] C(ControlTime T, E)}
    (h : HasFiniteActionRelaxedPathCorrection hT F action x₀ γ v R) :
    HasOrdinaryPathCorrection (ordinaryComparisonPaths hT F x₀) γ v R := by
  obtain ⟨solve, r, hsolve₀, hr, hsolve, hfamily⟩ := h
  exact hasOrdinaryPathCorrection_of_finiteActionRelaxedFamilies hT hF hDF hD action fallback x₀
    solve hsolve₀ hsolve hr hfamily

section Necessity

variable [Nonempty U]
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]

/-- Normal necessity for an ordinary path-constrained optimum with a nonlinear
terminal equality. Its two-sided comparison data consist entirely of
finite-action relaxed paths. Chattering constructs the ordinary family,
and endpoint repair retains the first-order response and exact feasibility. -/
theorem exists_normal_ordinaryPathConstraintPMP_of_finiteActionCorrections (hT : 0 < T)
    {F : E → U → E} {DF : E → U → E →L[ℝ] E}
    (hF : Continuous (Function.uncurry F)) (hDF : Continuous (Function.uncurry DF))
    (hder : ∀ x u, HasFDerivAt (F · u) (DF x u) x)
    (action : ι → U) (fallback : ι)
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
    IsRelaxedTrajectory hT (fun _ ↦ F) (γ (timeZero T hT.le))
      (BoundedContinuousFunction.mkOfCompact γ) ρ →
    (∀ᶠ y in 𝓝 (0 : Y),
      ∃ σ v, IsRelaxedPathResponse hT F DF γ ρ σ v ∧ H' (v (timeEnd T hT.le)) = y) →
    (∀ σ v, IsRelaxedPathResponse hT F DF γ ρ σ v →
      H' (v (timeEnd T hT.le)) = 0 →
      (∃ ε > 0, ∀ q, g (q, γ (κ q)) + Dg (q, γ (κ q)) (v (κ q)) ≤ -ε) →
      HasFiniteActionRelaxedPathCorrection hT F action (γ (timeZero T hT.le)) γ v R) →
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
  intro ν ρ hγ hRange hApprox hinward
  exact exists_normal_ordinaryPathConstraintPMP_with_terminalEquality hT hF hDF γ u hu κ
    g hg Dg hDg hgd J H J' H' hJ hH hfeas hopt R hR hγ hRange
    (fun σ v hv ht hs ↦ (hApprox σ v hv ht hs).toOrdinary hF hDF hder fallback) hinward

end Necessity

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.ContinuousControlFirstVariation
public import DynamicalSystems.OptimalControl.ContinuousTime.NonlinearPathConstraintAdjoint
public import DynamicalSystems.OptimalControl.ContinuousTime.NonlinearPathConstraintNormality
import DynamicalSystems.OptimalControl.ContinuousTime.StateControlFirstVariation

/-!
# Normal PMP for continuous controls and nonlinear path constraints

Actual continuous-control solutions furnish equality-corrected variations of
the compact path constraint. Linearized reachability of the endpoint equality
and a strict inward direction on each active constraint give a normal measure
multiplier. Variation of constants and Fubini give its BV adjoint and the
pointwise control condition.
-/

@[expose] public noncomputable section

open DynamicalSystems MeasureTheory Set Filter
open scoped Topology Interval NNReal

namespace OptimalControl.SmoothControlDynamics

variable {E V Ω Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [T2Space Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {T : ℝ} (D : SmoothControlDynamics T E V)

omit [CompleteSpace V] in
/-- The state variation is determined by the linearized initial-value equation. -/
theorem variation_unique (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, V)) (γ : C(Icc (0 : ℝ) T, E))
    {d : C(Icc (0 : ℝ) T, V)} {v₁ v₂ : C(Icc (0 : ℝ) T, E)}
    (h₁ : D.IsVariation hT u γ d v₁) (h₂ : D.IsVariation hT u γ d v₂) : v₁ = v₂ := by
  let A := D.stateCoefficient u γ
  let Ac (t : ℝ) := A (projIcc 0 T hT t)
  let b (t : ℝ) := D.controlCoefficient u γ (projIcc 0 T hT t) (d (projIcc 0 T hT t))
  have hA : Continuous Ac := A.continuous.comp continuous_projIcc
  have hb : Continuous b := ((D.controlCoefficient u γ).continuous.comp
    continuous_projIcc).clm_apply (d.continuous.comp continuous_projIcc)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn A.continuous.continuousOn
  obtain ⟨Phi, hPhi⟩ := exists_stateTransition_of_continuous_bounded
    (K := ⟨max K 0, le_max_right _ _⟩) hA fun t ↦
      (hK (projIcc 0 T hT t) (mem_univ _)).trans (le_max_left _ _)
  ext t
  exact (response_of_volterra hT hPhi hA hb v₁ h₁ t).trans
    (response_of_volterra hT hPhi hA hb v₂ h₂ t).symm

/-- Normal necessity for locally optimal continuous controls in a nonlinear system.
The endpoint direction and the inward direction are witnessed by actual solutions
of the linearized integral equation. Convexity of the resulting Hamiltonian in
the control variable upgrades almost-everywhere stationarity to minimization. -/
theorem exists_normal_pathConstraintPMP
    (hT : 0 ≤ T) (x₀ : E) (u : C(Icc (0 : ℝ) T, V)) (γ : C(Icc (0 : ℝ) T, E))
    (hγ : D.IsTrajectory hT x₀ u γ)
    (κ : C(Ω, Icc (0 : ℝ) T)) (g : Ω × E → ℝ) (hg : Continuous g)
    (Dg : Ω × E → E →L[ℝ] ℝ) (hDg : Continuous Dg)
    (hgd : ∀ q x, HasFDerivAt (fun y ↦ g (q, y)) (Dg (q, x)) x)
    (J : E → ℝ) (H : E → Y) (J' : E →L[ℝ] ℝ) (H' : E →L[ℝ] Y)
    (hJ : HasFDerivAt J J' (γ ⟨T, hT, le_rfl⟩))
    (hH : HasStrictFDerivAt H H' (γ ⟨T, hT, le_rfl⟩))
    (hfeas : ∀ q, g (q, γ (κ q)) ≤ 0)
    (hopt : ∀ᶠ z : C(Icc (0 : ℝ) T, V) × C(Icc (0 : ℝ) T, E) in 𝓝 (u, γ),
      D.IsTrajectory hT x₀ z.1 z.2 → H (z.2 ⟨T, hT, le_rfl⟩) = H (γ ⟨T, hT, le_rfl⟩) →
      (∀ q, g (q, z.2 (κ q)) ≤ 0) → J (γ ⟨T, hT, le_rfl⟩) ≤ J (z.2 ⟨T, hT, le_rfl⟩))
    (hsurj : ∀ y : Y, ∃ d v, D.IsVariation hT u γ d v ∧ H' (v ⟨T, hT, le_rfl⟩) = y)
    (hinward : ∃ d v, D.IsVariation hT u γ d v ∧ H' (v ⟨T, hT, le_rfl⟩) = 0 ∧
      ∀ q, g (q, γ (κ q)) = 0 → Dg (q, γ (κ q)) (v (κ q)) < 0) :
    ∃ (α : ℝ) (l : Y →L[ℝ] ℝ) (μ : Measure Ω) (p : ℝ → E →L[ℝ] ℝ),
      0 < α ∧ IsFiniteMeasure μ ∧ (∫ q, g (q, γ (κ q)) ∂μ) = 0 ∧ μ {q | g (q, γ (κ q)) ≠ 0} = 0 ∧
      IsNonlinearPathAdjoint Ω T hT κ (fun q ↦ Dg (q, γ (κ q))) μ
        (D.stateCoefficient u γ) (D.controlCoefficient u γ) (α • J' + l.comp H') p ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        let s := projIcc 0 T hT t
        let Hamiltonian := fun w : V ↦ p t (D.field (s, w, γ s))
        ConvexOn ℝ univ Hamiltonian → ∀ w, Hamiltonian (u s) ≤ Hamiltonian w := by
  obtain ⟨solve, variation, hsolve, hSolveD, hactual, hvar⟩ :=
    D.exists_solution_firstVariation hT x₀ u γ hγ
  let zT : Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  let endpoint := fun w ↦ solve w zT
  let dEndpoint := (ContinuousMap.evalCLM ℝ (M := E) zT).comp variation
  let R := pathReadout κ g hg
  let dr := pathReadoutDerivative κ Dg hDg γ
  have hEnd : HasStrictFDerivAt endpoint dEndpoint u :=
    (ContinuousMap.evalCLM ℝ (M := E) zT).hasStrictFDerivAt.comp u hSolveD
  have hEnd₀ : endpoint u = γ zT := by simp [endpoint, hsolve]
  have hHF : HasStrictFDerivAt (H ∘ endpoint) (H'.comp dEndpoint) u :=
    (show HasStrictFDerivAt H H' (endpoint u) by rw [hEnd₀]; exact hH).comp u hEnd
  have hJF : HasFDerivAt (J ∘ endpoint) (J'.comp dEndpoint) u :=
    (show HasFDerivAt J J' (endpoint u) by rw [hEnd₀]; exact hJ).comp u hEnd.hasFDerivAt
  have hG : HasFDerivAt (R ∘ solve) (dr.comp variation) u := by
    have hR : HasStrictFDerivAt R dr (solve u) := by
      rw [hsolve]
      exact hasStrictFDerivAt_pathReadout κ g Dg hg hDg hgd γ
    exact (hR.comp u hSolveD).hasFDerivAt
  have hSafe : (R ∘ solve) u ≤ 0 := by
    change R (solve u) ≤ 0
    rw [hsolve]
    exact hfeas
  have hSurj : Function.Surjective (H'.comp dEndpoint) := by
    intro y
    obtain ⟨d, v, hv, he⟩ := hsurj y
    refine ⟨d, ?_⟩
    change H' (variation d zT) = y
    rw [D.variation_unique hT u γ (hvar d) hv]
    exact he
  have hIn : ∃ d, (H'.comp dEndpoint) d = 0 ∧
      ∀ q, (R ∘ solve) u q = 0 → (dr.comp variation) d q < 0 := by
    obtain ⟨d, v, hv, hzero, hstrict⟩ := hinward
    have he := D.variation_unique hT u γ (hvar d) hv
    refine ⟨d, ?_, ?_⟩
    · change H' (variation d zT) = 0
      rw [he]
      exact hzero
    · intro q hq
      change pathReadout κ g hg (solve u) q = 0 at hq
      rw [hsolve, pathReadout_apply] at hq
      change pathReadoutDerivative κ Dg hDg γ (variation d) q < 0
      rw [he, pathReadoutDerivative_apply]
      exact hstrict q hq
  have hLoc : IsLocalMinOn (J ∘ endpoint)
      {w | (H ∘ endpoint) w = (H ∘ endpoint) u ∧ (R ∘ solve) w ≤ 0} u := by
    have hnear : Tendsto (fun w ↦ (w, solve w)) (𝓝 u) (𝓝 (u, γ)) :=
      (continuousAt_id.prodMk hSolveD.continuousAt).tendsto.trans (by simp [hsolve])
    have he := hactual.and (hnear.eventually hopt)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hfeasible
    change (J ∘ endpoint) u ≤ (J ∘ endpoint) w
    change H (endpoint w) = H (endpoint u) ∧ R (solve w) ≤ 0 at hfeasible
    rw [Function.comp_apply, Function.comp_apply, hEnd₀]
    exact hw.2 hw.1 (by simpa only [hEnd₀] using hfeasible.1) hfeasible.2
  obtain ⟨α, l, μ, hα, hμ, hcomp, hsupp, hstat⟩ :=
    exists_normal_pathConstraint_multipliers_of_activeInward hHF hSurj hJF hG hSafe hLoc hIn
  let n (q : Ω) := Dg (q, γ (κ q))
  let terminal := α • J' + l.comp H'
  have hn : Continuous n := hDg.comp (continuous_id.prodMk (γ.continuous.comp κ.continuous))
  have hPair (d : C(Icc (0 : ℝ) T, V)) :
      terminal (variation d zT) + (∫ q, n q (variation d (κ q)) ∂μ) = 0 := by
    simpa only [terminal, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, dEndpoint, ContinuousMap.evalCLM_apply, smul_eq_mul, dr,
      pathReadoutDerivative_apply, n] using hstat d
  obtain ⟨p, hp⟩ := exists_nonlinearPathAdjoint_of_volterra_stationarity hT κ κ.continuous
    n hn μ (D.stateCoefficient u γ) (D.controlCoefficient u γ) terminal variation hvar hPair
  have hG₀ (q : Ω) : (R ∘ solve) u q = g (q, γ (κ q)) := by
    change pathReadout κ g hg (solve u) q = _
    rw [hsolve, pathReadout_apply]
  refine ⟨α, l, μ, p, hα, hμ, ?_, ?_, hp, ?_⟩
  · simpa only [hG₀] using hcomp
  · simpa only [hG₀] using hsupp
  filter_upwards [hp.stationarity] with t ht
  dsimp only
  intro hc w
  let s := projIcc 0 T hT t
  let B := D.controlCoefficient u γ s
  have hB : HasFDerivAt (fun w ↦ D.field (s, w, γ s)) B (u s) := by
    have he : HasFDerivAt (fun w ↦ (w, γ s)) (ContinuousLinearMap.inl ℝ V E) (u s) := by
      simpa only [ContinuousLinearMap.inl, id_eq] using
        (hasFDerivAt_id (u s)).prodMk (hasFDerivAt_const (γ s) (u s))
    have hd := (D.hasFDerivAt_field s (u s, γ s)).comp (u s) he
    simpa only [Function.comp_def, B, controlCoefficient, ContinuousMap.coe_mk] using hd
  have hD' : HasFDerivAt (fun w ↦ p t (D.field (s, w, γ s))) ((p t).comp B) (u s) :=
    (p t).hasFDerivAt.comp (u s) hB
  simpa only [show (p t).comp B = 0 from ht, zero_apply, add_zero] using
    ConvexStateControlProblem.convex_supporting_derivative _ hc (u s) w _ hD'

end OptimalControl.SmoothControlDynamics

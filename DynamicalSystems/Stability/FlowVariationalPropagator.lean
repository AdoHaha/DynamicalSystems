/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Control.Geometric.FlowRegularity
public import DynamicalSystems.Control.Geometric.VariationalEquation
public import DynamicalSystems.Stability.PeriodicLinearStability
public import DynamicalSystems.Mathlib.Analysis.ODE.CompleteFlow
import DynamicalSystems.Mathlib.Analysis.ODE.UniformlyLocallyLipschitzUniqueness
import DynamicalSystems.Mathlib.Analysis.ODE.Duhamel

/-!
# The variational propagator is the derivative of the actual flow

Local uniqueness identifies a global integral-curve flow with the differentiable
local Picard–Lindelöf flow. On short intervals the variational propagator equals
its spatial derivative. The cocycle and the reverse flow extend the identity to
every time.
-/

@[expose] public section

open Filter Set Function
open scoped Topology ContDiff

namespace Poincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem eventuallyEq_localFlow (Φ : Flow ℝ E) {f : E → E}
    (hf : ContDiff ℝ 1 f) (hsol : ∀ x, IsIntegralCurve (Φ · x) (fun _ ↦ f)) (x : E) :
    ∀ᶠ p : ℝ × E in 𝓝 (0, x), Φ p.1 p.2 = localFlow (hf.contDiffAt (x := x)) p.1 p.2 := by
  let hi := hf.contDiffAt (x := x)
  let d := getLocalFlowData hi
  have ht : Ioo (-d.ε) d.ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith [d.hε]) d.hε
  have hx : Metric.ball x d.r ∈ 𝓝 x := Metric.ball_mem_nhds x d.hr
  filter_upwards [prod_mem_nhds ht hx] with p hp
  have hnear : p.2 ∈ Metric.closedBall x d.r := Metric.ball_subset_closedBall hp.2
  have hCurve : IsIntegralCurveOn (fun s ↦ localFlow hi s p.2) (fun _ ↦ f)
      (Ioo (-d.ε) d.ε) := fun s hs ↦ (d.ϕ_hasDerivAt s hs p.2 hnear).hasDerivWithinAt
  have h₀ : Φ 0 p.2 = localFlow hi 0 p.2 :=
    (Φ.map_zero_apply p.2).trans (d.ϕ_zero p.2 hnear).symm
  exact IsIntegralCurveOn.eqOn_Ioo_of_uniformlyLocallyLipschitz
    hf.locallyLipschitz.uniformlyLocallyLipschitz ⟨neg_neg_of_pos d.hε, d.hε⟩
    ((hsol p.2).isIntegralCurveOn _) hCurve h₀ hp.1

private theorem contDiffAt_joint_zero (Φ : Flow ℝ E) {f : E → E}
    (hf : ContDiff ℝ 1 f) (hsol : ∀ x, IsIntegralCurve (Φ · x) (fun _ ↦ f)) (x : E) :
    ContDiffAt ℝ 1 (fun p : ℝ × E ↦ Φ p.1 p.2) (0, x) :=
  (contDiffAt_localFlow_joint (hf.contDiffAt (x := x))).congr_of_eventuallyEq
    (eventuallyEq_localFlow Φ hf hsol x)

private theorem eventually_variational_step (Φ : Flow ℝ E) {f : E → E}
    (hf : ContDiff ℝ 1 f) (hsol : ∀ x, IsIntegralCurve (Φ · x) (fun _ ↦ f)) (x : E)
    {X : ℝ → ℝ → E →L[ℝ] E} (hX : LinearPropagator (fun t ↦ fderiv ℝ f (Φ t x)) X)
    (t : ℝ) : ∀ᶠ s : ℝ in 𝓝 0, HasFDerivAt (Φ s) (X t (s + t)) (Φ t x) := by
  let q := Φ t x
  let hi := hf.contDiffAt (x := q)
  let J (s : ℝ) := fderiv ℝ (localFlow hi s) q
  have hspatial : ∀ᶠ s : ℝ in 𝓝 0, (Φ s) =ᶠ[𝓝 q] localFlow hi s := by
    have he := eventuallyEq_localFlow Φ hf hsol q
    rw [nhds_prod_eq] at he
    exact he.curry
  have hJder : ∀ᶠ s : ℝ in 𝓝 0,
      HasDerivAt J ((fderiv ℝ f (Φ (s + t) x)).comp (J s)) s := by
    filter_upwards [hspatial, eventually_hasDerivAt_fderiv_localFlow hi] with s h₁ h₂
    rw [Φ.map_add, h₁.self_of_nhds]
    exact h₂
  let L (s : ℝ) := ContinuousLinearMap.compL ℝ E E E (fderiv ℝ f (Φ (s + t) x))
  have hL : Continuous L := (ContinuousLinearMap.compL ℝ E E E).continuous.comp
    ((hf.continuous_fderiv (by simp)).comp (Φ.continuous (continuous_id.add continuous_const)
      continuous_const))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hJder
  have hinterval (s : ℝ) (hs : s ∈ Ioo (-ε) ε) : s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt]
    exact hs
  have hJ : IsIntegralCurveOn J (L · ·) (Ioo (-ε) ε) := fun s hs ↦
    (hball (hinterval s hs)).hasDerivWithinAt
  have hLin : IsIntegralCurveOn (fun s ↦ X t (s + t)) (L · ·) (Ioo (-ε) ε) := by
    intro s _
    apply HasDerivAt.hasDerivWithinAt
    have h := (hX.hasDerivAt t (s + t)).scomp s ((hasDerivAt_id s).add_const t)
    simpa [L, Function.comp_def] using h
  have hzero : J 0 = X t (0 + t) := by
    rw [zero_add, hX.initial]
    exact flow_deriv_at_zero f q hi
  have huniq := IsIntegralCurveOn.eqOn_Ioo_of_uniformlyLocallyLipschitz
    hL.uniformlyLocallyLipschitz_clm ⟨neg_neg_of_pos hε, hε⟩ hJ hLin hzero
  have hDiffLocal : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ (localFlow hi s) q := by
    have hpair : Tendsto (fun s : ℝ ↦ (s, q)) (𝓝 0) (𝓝 (0, q)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hpair.eventually (eventually_contDiffAt_localFlow_joint hi)] with s h
    exact (h.comp q (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  have hmem : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_neg_of_pos hε) hε
  filter_upwards [hmem, hspatial, hDiffLocal] with s h₁ h₂ h₃
  have hd : HasFDerivAt (localFlow hi s) (J s) q := h₃.hasFDerivAt
  rw [huniq h₁] at hd
  exact hd.congr_of_eventuallyEq h₂

/-- The spatial flow derivative is the variational propagator along that orbit.
Both follow the same local variational equation and propagate by composition. -/
theorem flow_spatial_derivative_eq_propagator (Φ : Flow ℝ E) {f : E → E}
    (hf : ContDiff ℝ 1 f) (hsol : ∀ x, IsIntegralCurve (Φ · x) (fun _ ↦ f)) (x : E)
    {X : ℝ → ℝ → E →L[ℝ] E} (hX : LinearPropagator (fun t ↦ fderiv ℝ f (Φ t x)) X) (t : ℝ) :
    ContDiffAt ℝ 1 (Φ t) x ∧ HasFDerivAt (Φ t) (X 0 t) x := by
  let Good : Set ℝ := {s | ContDiffAt ℝ 1 (Φ s) x ∧ HasFDerivAt (Φ s) (X 0 s) x}
  have hlocal (s : ℝ) : ∀ᶠ q in 𝓝 s, q ∈ Good ↔ s ∈ Good := by
    have hsub : Tendsto (fun q : ℝ ↦ q - s) (𝓝 s) (𝓝 0) := by
      have hc : Continuous (fun q : ℝ ↦ q - s) := continuous_id.sub continuous_const
      simpa only [sub_self] using (hc.continuousAt (x := s)).tendsto
    have ht₁ : Tendsto (fun q : ℝ ↦ (q - s, Φ s x)) (𝓝 s) (𝓝 (0, Φ s x)) :=
      hsub.prodMk_nhds tendsto_const_nhds
    have ht₂ : Tendsto (fun q : ℝ ↦ (s - q, Φ q x)) (𝓝 s) (𝓝 (0, Φ s x)) := by
      have hsub' : Continuous (fun q : ℝ ↦ s - q) := continuous_const.sub continuous_id
      have hΦc : Continuous (fun q : ℝ ↦ Φ q x) := Φ.continuous continuous_id continuous_const
      simpa only [sub_self] using ((hsub'.prodMk hΦc).continuousAt (x := s)).tendsto
    have hstep := hsub.eventually (eventually_variational_step Φ hf hsol x hX s)
    have hC := (contDiffAt_joint_zero Φ hf hsol (Φ s x)).eventually (by simp)
    filter_upwards [hstep, ht₁.eventually hC, ht₂.eventually hC] with q hD hC₁ hC₂
    have hfwd : HasFDerivAt (Φ (q - s)) (X s q) (Φ s x) := by
      simpa only [sub_add_cancel] using hD
    have hfwdC : ContDiffAt ℝ 1 (Φ (q - s)) (Φ s x) :=
      hC₁.comp (Φ s x) (contDiffAt_const.prodMk contDiffAt_id)
    have hrevC : ContDiffAt ℝ 1 (Φ (s - q)) (Φ q x) :=
      hC₂.comp (Φ q x) (contDiffAt_const.prodMk contDiffAt_id)
    have heq₁ : Φ (q - s) ∘ Φ s = Φ q := by
      funext y
      exact (Φ.map_add (q - s) s y).symm.trans (by rw [sub_add_cancel])
    have heq₂ : Φ (s - q) ∘ Φ q = Φ s := by
      funext y
      exact (Φ.map_add (s - q) q y).symm.trans (by rw [sub_add_cancel])
    have heq₃ : Φ (s - q) ∘ Φ (q - s) = id := by
      funext y
      rw [Function.comp_apply, ← Φ.map_add, show s - q + (q - s) = 0 by ring,
        Φ.map_zero_apply, id_eq]
    constructor
    · rintro ⟨hCq, hDq⟩
      have hrev := (hrevC.differentiableAt one_ne_zero).hasFDerivAt
      have hrev' : HasFDerivAt (Φ (s - q)) (X q s) (Φ q x) := by
        have he : (fderiv ℝ (Φ (s - q)) (Φ q x)).comp (X s q) = ContinuousLinearMap.id ℝ E := by
          have hc : HasFDerivAt (Φ (s - q)) (fderiv ℝ (Φ (s - q)) (Φ q x))
              (Φ (q - s) (Φ s x)) := by simpa only [← Φ.map_add, sub_add_cancel] using hrev
          have hd := hc.comp (Φ s x) hfwd
          rw [heq₃] at hd
          exact hd.unique (hasFDerivAt_id _)
        have hcancel := congrArg (fun A : E →L[ℝ] E ↦ A.comp (X q s)) he
        rw [ContinuousLinearMap.comp_assoc, hX.comp q s q, hX.initial,
          ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at hcancel
        rwa [← hcancel]
      have hc := hrevC.comp x hCq
      have hd := hrev'.comp x hDq
      rw [heq₂] at hc hd
      exact ⟨hc, by simpa only [hX.comp] using hd⟩
    · rintro ⟨hCs, hDs⟩
      have hc := hfwdC.comp x hCs
      have hd := hfwd.comp x hDs
      rw [heq₁] at hc hd
      exact ⟨hc, by simpa only [hX.comp] using hd⟩
  have hop : IsOpen Good := isOpen_iff_mem_nhds.mpr fun s hs ↦
    (hlocal s).mono fun _ h ↦ h.mpr hs
  have hcl : IsClosed Good := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs ↦
    (hlocal s).mono fun _ h hq ↦ hs (h.mp hq))
  have hzero : 0 ∈ Good := by
    change ContDiffAt ℝ 1 (Φ 0) x ∧ HasFDerivAt (Φ 0) (X 0 0) x
    rw [Φ.map_zero, hX.initial]
    exact ⟨contDiffAt_id, hasFDerivAt_id x⟩
  have hall := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, hzero⟩
  change t ∈ Good
  rw [hall]
  trivial

/-- The actual flow of a continuously differentiable vector field is jointly
continuously differentiable along the orbit, using spatial regularity at the
specified time and local flow regularity at time zero. -/
theorem flow_contDiffAt_joint (Φ : Flow ℝ E) {f : E → E}
    (hf : ContDiff ℝ 1 f) (hsol : ∀ x, IsIntegralCurve (Φ · x) (fun _ ↦ f)) (x : E)
    {X : ℝ → ℝ → E →L[ℝ] E} (hX : LinearPropagator (fun t ↦ fderiv ℝ f (Φ t x)) X) (t : ℝ) :
    ContDiffAt ℝ 1 (fun p : E × ℝ ↦ Φ p.2 p.1) (x, t) := by
  let G : E × ℝ → ℝ × E := fun p ↦ (p.2 - t, Φ t p.1)
  have hG : ContDiffAt ℝ 1 G (x, t) := (contDiffAt_snd.sub contDiffAt_const).prodMk
    ((flow_spatial_derivative_eq_propagator Φ hf hsol x hX t).1.comp (x, t) contDiffAt_fst)
  have hC : ContDiffAt ℝ 1 (fun p : ℝ × E ↦ Φ p.1 p.2) (G (x, t)) := by
    simpa only [G, sub_self] using contDiffAt_joint_zero Φ hf hsol (Φ t x)
  simpa only [Function.comp_def, G, ← Φ.map_add, sub_add_cancel] using hC.comp (x, t) hG

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The neutral velocity is fixed by the monodromy of an actual periodic flow. -/
theorem monodromy_fixes_velocity (Φ : Flow ℝ E) {f : E → E}
    (hf : ContDiff ℝ 1 f) (hsol : ∀ x, IsIntegralCurve (Φ · x) (fun _ ↦ f)) (x : E)
    {T : ℝ} (hT : Φ T x = x) {X : ℝ → ℝ → E →L[ℝ] E}
    (hX : LinearPropagator (fun t ↦ fderiv ℝ f (Φ t x)) X) :
    monodromyOperator X T (f x) = f x := by
  let L (t : ℝ) := fderiv ℝ f (Φ t x)
  have hL : Continuous L := (hf.continuous_fderiv (by simp)).comp
    (Φ.continuous continuous_id continuous_const)
  have hv : IsIntegralCurve (fun t ↦ f (Φ t x)) (L · ·) := fun t ↦
    ((hf.differentiable (by simp) (Φ t x)).hasFDerivAt.comp_hasDerivAt t (hsol x t))
  have he := (hX.isFundamentalSolution.isIntegralCurve 0 (f x)).eq_of_uniformlyLocallyLipschitz
    (t₀ := 0) hL.uniformlyLocallyLipschitz_clm hv (by simp [hX.initial_apply, Φ.map_zero_apply])
  simpa only [monodromyOperator, hT] using congrFun he T

end Poincare

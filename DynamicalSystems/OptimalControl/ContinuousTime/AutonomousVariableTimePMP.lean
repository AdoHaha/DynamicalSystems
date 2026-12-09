/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedTimeRescaling
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import DynamicalSystems.OptimalControl.ContinuousTime.ConvexEqualityMultiplier
import DynamicalSystems.OptimalControl.ContinuousTime.RelaxedControlMixture
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable-time relaxed PMP for autonomous state-independent data

For `x′ = F(u)` and running cost `L(u)`, the physical endpoints and running
cost are affine in the initial point and duration-weighted occupation
moments. Each such moment comes from an actual relaxed Volterra path.
Positive durations and occupation mixtures make the lifted domain convex.

The proof derives a supporting multiplier from actual Bolza optimality,
then uses signed variations of the initial point and duration and compares
with constant controls. It gives the constant-adjoint specialization of
Berkovitz and Medhin (2012), Theorems 6.3.12 and 6.3.22, with a differentiable
endpoint cost and a surjective affine endpoint equality map.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction Topology Interval

namespace OptimalControl

private abbrev UnitOccupation (U : Type*) [MeasurableSpace U] :=
  RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one)

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace U] [MetricSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

omit [Nonempty U] in
private theorem occupationIntegrable_of_continuous {Z : Type*} [NormedAddCommGroup Z]
    {T : ℝ} {hT : 0 < T} (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    {F : U → Z} (hF : Continuous F) :
    Integrable (fun z : ControlTime T × U ↦ F z.2) ρ.measure :=
  (hF.comp continuous_snd).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem occupationIntegral_eq_endPrefix {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {T : ℝ} (hT : 0 < T)
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    {F : U → Z} (hF : Continuous F) :
    (∫ z in Ioc (timeZero T hT.le) (timeEnd T hT.le) ×ˢ univ, F z.2 ∂ρ.measure) =
      ∫ z, F z.2 ∂ρ.measure := by
  let A := Ioc (timeZero T hT.le) (timeEnd T hT.le)
  have he : A =ᵐ[(horizonProbability T hT).toMeasure] univ := by
    have hsub : Aᶜ ⊆ {timeZero T hT.le} := by
      intro s hs
      simp only [A, mem_compl_iff, mem_Ioc, not_and] at hs
      simp only [mem_singleton_iff]
      by_contra hne
      exact hs (lt_of_le_of_ne s.2.1 (Ne.symm hne)) s.2.2
    rw [ae_eq_univ]
    apply measure_mono_null hsub
    change ((ENNReal.ofReal T)⁻¹ • horizonVolume T) {timeZero T hT.le} = 0
    rw [Measure.smul_apply, horizonVolume, comap_subtype_coe_apply measurableSet_Icc]
    simp [timeZero]
  rw [← ρ.setIntegral_kernel measurableSet_Ioc
      (occupationIntegrable_of_continuous ρ hF).integrableOn,
      ← ρ.integral_kernel (occupationIntegrable_of_continuous ρ hF)]
  exact (setIntegral_congr_set (f := fun t ↦ ∫ u, F u ∂ρ.kernel t) he).trans setIntegral_univ

private noncomputable def autonomousPrimitive {T : ℝ} {hT : 0 < T}
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (F : U → E) (x₀ : E) (t : ControlTime T) : E :=
  x₀ + T • ∫ z in Ioc (timeZero T hT.le) t ×ˢ univ, F z.2 ∂ρ.measure

omit [CompleteSpace E] in
private theorem continuous_autonomousPrimitive {T : ℝ} {hT : 0 < T}
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    (F : U → E) (hF : Continuous F) (x₀ : E) :
    Continuous (autonomousPrimitive ρ F x₀) := by
  have hFi := occupationIntegrable_of_continuous ρ hF
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (F (Classical.choice ‹Nonempty U›))).trans
    (hM _ (mem_univ _))
  have hbound : ∀ r s : ControlTime T, r ≤ s →
      dist (autonomousPrimitive ρ F x₀ s) (autonomousPrimitive ρ F x₀ r) ≤ M * dist s r := by
    intro r s hrs
    let a := timeZero T hT.le
    have har : a ≤ r := r.2.1
    have hdiff : (Ioc a s ×ˢ (univ : Set U)) \ (Ioc a r ×ˢ univ) = Ioc r s ×ˢ univ := by
      ext z
      simp only [Set.mem_sdiff, mem_prod, mem_Ioc, mem_univ, and_true]
      constructor
      · rintro ⟨⟨haz, hzs⟩, hn⟩
        exact ⟨lt_of_not_ge (fun hzr ↦ hn ⟨haz, hzr⟩), hzs⟩
      · rintro ⟨hrz, hzs⟩
        exact ⟨⟨har.trans_lt hrz, hzs⟩, fun h ↦ (not_le_of_gt hrz) h.2⟩
    have hsub : Ioc a r ×ˢ (univ : Set U) ⊆ Ioc a s ×ˢ univ :=
      Set.prod_mono (Ioc_subset_Ioc_right hrs) Subset.rfl
    have heq := setIntegral_sdiff (measurableSet_Ioc.prod MeasurableSet.univ) hFi.integrableOn hsub
    rw [hdiff] at heq
    have hxsub : autonomousPrimitive ρ F x₀ s - autonomousPrimitive ρ F x₀ r =
        T • ∫ z in Ioc r s ×ˢ univ, F z.2 ∂ρ.measure := by
      unfold autonomousPrimitive
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← heq]
    rw [dist_eq_norm, hxsub, norm_smul, Real.norm_of_nonneg hT.le]
    have hn : ‖∫ z in Ioc r s ×ˢ univ, F z.2 ∂ρ.measure‖ ≤
        M * ρ.measure.real (Ioc r s ×ˢ univ) :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun z _ ↦ hM z.2 (mem_univ _))
    have hm : T * ρ.measure.real (Ioc r s ×ˢ univ) = (s : ℝ) - r := by
      rw [measureReal_def, ρ.measure_prod_univ measurableSet_Ioc]
      exact scale_horizonProbability_real_Ioc T hT r s hrs
    calc
      _ ≤ T * (M * ρ.measure.real (Ioc r s ×ˢ univ)) := mul_le_mul_of_nonneg_left hn hT.le
      _ = M * ((s : ℝ) - r) := by rw [← hm]; ring
      _ = _ := by
        have hrs' : (r : ℝ) ≤ (s : ℝ) := hrs
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrs')]
  have hLip : LipschitzWith ⟨M,hM0⟩ (autonomousPrimitive ρ F x₀) :=
    LipschitzWith.of_dist_le_mul fun s r ↦ by
      rcases le_total r s with h | h
      · exact hbound r s h
      · rw [dist_comm s r, dist_comm (autonomousPrimitive ρ F x₀ s)]
        exact hbound s r h
  exact hLip.continuous

private noncomputable def autonomousPath {T : ℝ} {hT : 0 < T}
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    {F : U → E} (hF : Continuous F) (x₀ : E) : ControlTime T →ᵇ E :=
  BoundedContinuousFunction.mkOfCompact ⟨autonomousPrimitive ρ F x₀,
    continuous_autonomousPrimitive ρ F hF x₀⟩

omit [CompleteSpace E] in
private theorem autonomousPath_initial {T : ℝ} {hT : 0 < T}
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    {F : U → E} (hF : Continuous F) (x₀ : E) :
    autonomousPath ρ hF x₀ (timeZero T hT.le) = x₀ := by
  change autonomousPrimitive ρ F x₀ _ = _
  simp [autonomousPrimitive]

omit [CompleteSpace E] in
private theorem autonomousPath_terminal {T : ℝ} {hT : 0 < T}
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    {F : U → E} (hF : Continuous F) (x₀ : E) :
    autonomousPath ρ hF x₀ (timeEnd T hT.le) = x₀ + T • ∫ z, F z.2 ∂ρ.measure := by
  change autonomousPrimitive ρ F x₀ _ = _
  rw [autonomousPrimitive, occupationIntegral_eq_endPrefix hT ρ hF]

omit [CompleteSpace E] in
private theorem autonomousPath_isRelaxedTrajectory {T : ℝ} {hT : 0 < T}
    (ρ : RelaxedControl (ControlTime T) U (horizonProbability T hT))
    {F : U → E} (hF : Continuous F) (x₀ : E) :
    IsRelaxedTrajectory hT (fun _ _ ↦ F) x₀ (autonomousPath ρ hF x₀) ρ :=
  fun _ ↦ rfl


section LiftSetup

local notation "Endpoints" => (ℝ × E) × (ℝ × E)
local notation "Lift" => (ℝ × E) × (ℝ × (E × ℝ))

private noncomputable def occupationMoment (F : U → E) (L : U → ℝ)
    (ρ : UnitOccupation U) : E × ℝ := ∫ z, (F z.2, L z.2) ∂ρ.measure

omit [Nonempty U] in
private theorem occupationMoment_eq (F : U → E) (L : U → ℝ)
    (hF : Continuous F) (hL : Continuous L) (ρ : UnitOccupation U) :
    occupationMoment F L ρ = (∫ z, F z.2 ∂ρ.measure, ∫ z, L z.2 ∂ρ.measure) :=
  integral_pair (occupationIntegrable_of_continuous ρ hF) (occupationIntegrable_of_continuous ρ hL)

private noncomputable def liftedPoint (F : U → E) (L : U → ℝ)
    (a : ℝ) (x₀ : E) (d : ℝ) (ρ : UnitOccupation U) : Lift :=
  ((a, x₀), (d, d • occupationMoment F L ρ))

private def liftedDomain (F : U → E) (L : U → ℝ) : Set Lift :=
  {z | ∃ (a : ℝ) (x₀ : E) (d : ℝ), 0 < d ∧ ∃ (ρ : UnitOccupation U), z = liftedPoint F L a x₀ d ρ}

omit [CompleteSpace E] [Nonempty U] in
private theorem convex_liftedDomain {F : U → E} {L : U → ℝ}
    (hF : Continuous F) (hL : Continuous L) :
    Convex ℝ (liftedDomain F L) := by
  rintro _ ⟨a₀,x₀,d₀,hd₀,ρ,rfl⟩ _ ⟨a₁,x₁,d₁,hd₁,σ,rfl⟩ u v hu hv huv
  let d := u*d₀ + v*d₁
  have hd : 0 < d := by
    change 0 < u*d₀ + v*d₁
    rcases eq_or_lt_of_le hu with h | h
    · have h' : 0 < v := by linarith
      nlinarith [mul_pos h' hd₁]
    · exact add_pos_of_pos_of_nonneg (mul_pos h hd₀) (mul_nonneg hv hd₁.le)
  let θ := v*d₁ / d
  have hθ : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hv hd₁.le) hd.le, (div_le_one hd).mpr
      (le_add_of_nonneg_left (mul_nonneg hu hd₀.le))⟩
  let η := RelaxedControl.mix θ hθ ρ σ
  have hθ₁ : d * θ = v * d₁ := by
    change d * (v*d₁/d) = _
    field_simp
  have hθ₀ : d * (1-θ) = u * d₀ := by
    rw [mul_sub, mul_one, hθ₁]
    dsimp [d]
    ring
  have hm : occupationMoment F L η =
      (1-θ) • occupationMoment F L ρ + θ • occupationMoment F L σ :=
    RelaxedControl.integral_mix θ hθ ρ σ
      (occupationIntegrable_of_continuous ρ (hF.prodMk hL))
      (occupationIntegrable_of_continuous σ (hF.prodMk hL))
  refine ⟨u*a₀+v*a₁, u • x₀ + v • x₁, d, hd, η, ?_⟩
  have hM : d • occupationMoment F L η =
      u • (d₀ • occupationMoment F L ρ) + v • (d₁ • occupationMoment F L σ) := by
    rw [hm, smul_add, smul_smul, smul_smul, hθ₀, hθ₁, ← smul_smul, ← smul_smul]
  change ((u*a₀+v*a₁, u • x₀ + v • x₁), (d,
    u • (d₀ • occupationMoment F L ρ) + v • (d₁ • occupationMoment F L σ))) = _
  unfold liftedPoint
  rw [hM]

private noncomputable def liftedEndpoint : Lift →L[ℝ] Endpoints :=
  let X := ContinuousLinearMap.fst ℝ (ℝ × E) (ℝ × (E × ℝ))
  let M := ContinuousLinearMap.snd ℝ (ℝ × E) (ℝ × (E × ℝ))
  let D := (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)).comp M
  let Y := (ContinuousLinearMap.fst ℝ E ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (E × ℝ)).comp M)
  X.prod (X + D.prod Y)

private noncomputable def liftedRunningCost : Lift →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (E × ℝ)).comp
      (ContinuousLinearMap.snd ℝ (ℝ × E) (ℝ × (E × ℝ))))

private def timeEndpoints (a : ℝ) (x₀ : E) (d : ℝ) (v : E) : Endpoints :=
  ((a, x₀), (a + d, x₀ + d • v))

omit [Nonempty U] in
private theorem liftedEndpoint_liftedPoint {F : U → E} {L : U → ℝ}
    (hF : Continuous F) (hL : Continuous L) (a : ℝ) (x₀ : E) (d : ℝ) (ρ : UnitOccupation U) :
    liftedEndpoint (liftedPoint F L a x₀ d ρ) =
      timeEndpoints a x₀ d (∫ z, F z.2 ∂ρ.measure) := by
  unfold liftedPoint
  rw [occupationMoment_eq F L hF hL]
  rfl

omit [Nonempty U] in
private theorem liftedRunningCost_liftedPoint {F : U → E} {L : U → ℝ}
    (hF : Continuous F) (hL : Continuous L) (a : ℝ) (x₀ : E) (d : ℝ) (ρ : UnitOccupation U) :
    liftedRunningCost (liftedPoint F L a x₀ d ρ) = d * ∫ z, L z.2 ∂ρ.measure := by
  unfold liftedPoint
  rw [occupationMoment_eq F L hF hL]
  rfl

omit [CompleteSpace E] in
private theorem trajectory_terminal_eq_moment {F : U → E} (hF : Continuous F)
    {d : ℝ} (hd : 0 < d) {x : ControlTime d →ᵇ E} {ρ : UnitOccupation U}
    (hx : IsRelaxedTrajectory hd (fun _ _ ↦ F) (x (timeZero d hd.le)) x
      (scaleRelaxedControl d hd ρ)) :
    x (timeEnd d hd.le) = x (timeZero d hd.le) + d • ∫ z, F z.2 ∂ρ.measure := by
  rw [hx (timeEnd d hd.le), occupationIntegral_eq_endPrefix hd _ hF, integral_scaleRelaxedControl]

omit [Nonempty U] in
private theorem occupationIntegral_constantControl {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (F : U → Z) (hF : Continuous F) (u : U) :
    (∫ z, F z.2 ∂(RelaxedControl.ofControl (horizonProbability 1 zero_lt_one)
      (fun _ ↦ u) measurable_const).measure) = F u := by
  rw [RelaxedControl.integral_ofControl]
  · change (∫ _t : ControlTime 1, F u ∂(horizonProbability 1 zero_lt_one).toMeasure) = F u
    rw [integral_const]
    simp [Measure.real]
  · exact (occupationIntegrable_of_continuous _ hF).aestronglyMeasurable

end LiftSetup

section PMP

local notation "Endpoints" => (ℝ × E) × (ℝ × E)
local notation "Lift" => (ℝ × E) × (ℝ × (E × ℝ))

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- For autonomous dynamics and running cost independent of the state,
with an affine endpoint equality and a differentiable endpoint cost,
derive the genuine variable-time Pontryagin necessary conditions directly
from relaxed Bolza optimality. This is the constant-adjoint specialization
of BM Theorems 6.3.12 and 6.3.22, including endpoint orthogonality (6.3.26). -/
theorem exists_autonomousVariableTimePMP
    (F : U → E) (L : U → ℝ) (hF : Continuous F) (hL : Continuous L)
    (g : (ℝ × E) → (ℝ × E) → ℝ)
    (B : Endpoints →L[ℝ] W) (hB : Function.Surjective B) (b : W)
    (a T : ℝ) (hT : 0 < T) (x : ControlTime T →ᵇ E)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one))
    (hx : IsVariableTimeRelaxedAdmissible (fun _ _ ↦ F) {e | B e = b}
      a T hT x (scaleRelaxedControl T hT ρ))
    (hopt : ∀ a' T' (hT' : 0 < T') (y : ControlTime T' →ᵇ E)
      (σ : RelaxedControl (ControlTime T') U (horizonProbability T' hT')),
      IsVariableTimeRelaxedAdmissible (fun _ _ ↦ F) {e | B e = b} a' T' hT' y σ →
        variableTimeCost (fun _ _ ↦ L) g a T hT x (scaleRelaxedControl T hT ρ) ≤
          variableTimeCost (fun _ _ ↦ L) g a' T' hT' y σ)
    (Dg : Endpoints →L[ℝ] ℝ)
    (hg : HasFDerivAt (Function.uncurry g) Dg
      ((a, x (timeZero T hT.le)), (a + T, x (timeEnd T hT.le)))) :
    ∃ (c α : ℝ) (p : E →L[ℝ] ℝ),
      0 ≤ c ∧ ¬ (c = 0 ∧ p = 0) ∧
      (∀ u, α ≤ c * L u - p (F u)) ∧
      (∀ᵐ t ∂(horizonProbability T hT).toMeasure,
        (∫ u, c * L u - p (F u) ∂(scaleRelaxedControl T hT ρ).kernel t) = α) ∧
      α = sInf (Set.range (fun u ↦ c * L u - p (F u))) ∧
      (∀ e ∈ B.ker, α * e.1.1 + p e.1.2 - α * e.2.1 - p e.2.2 - c * Dg e = 0) := by
  let mF := fun (σ : UnitOccupation U) ↦ ∫ z, F z.2 ∂σ.measure
  let mL := fun (σ : UnitOccupation U) ↦ ∫ z, L z.2 ∂σ.measure
  let x₀ := x (timeZero T hT.le)
  let z₀ := liftedPoint F L a x₀ T ρ
  let S := liftedDomain F L
  let J := fun (z : Lift) ↦ (Function.uncurry g) (liftedEndpoint z) + liftedRunningCost z
  have he (a' : ℝ) (y₀ : E) (d : ℝ) (σ : UnitOccupation U) :
      liftedEndpoint (liftedPoint F L a' y₀ d σ) = timeEndpoints a' y₀ d (mF σ) :=
    liftedEndpoint_liftedPoint hF hL a' y₀ d σ
  have hC (a' : ℝ) (y₀ : E) (d : ℝ) (σ : UnitOccupation U) :
      liftedRunningCost (liftedPoint F L a' y₀ d σ) = d * mL σ :=
    liftedRunningCost_liftedPoint hF hL a' y₀ d σ
  have hxterminal := trajectory_terminal_eq_moment hF hT hx.1
  have hnom : liftedEndpoint z₀ =
      ((a, x (timeZero T hT.le)), (a + T, x (timeEnd T hT.le))) := by
    rw [hxterminal]
    exact he a x₀ T ρ
  have hD : HasFDerivAt J (Dg.comp liftedEndpoint + liftedRunningCost) z₀ := by
    rw [← hnom] at hg
    have he' : HasFDerivAt (⇑(liftedEndpoint (E := E))) liftedEndpoint z₀ :=
      (liftedEndpoint (E := E)).hasFDerivAt
    have hc' : HasFDerivAt (⇑(liftedRunningCost (E := E))) liftedRunningCost z₀ :=
      (liftedRunningCost (E := E)).hasFDerivAt
    have hJ : J = (Function.uncurry g ∘ liftedEndpoint) + ⇑liftedRunningCost := by
      funext z
      rfl
    rw [hJ]
    exact (hg.comp z₀ he').add hc'
  have hJnom : J z₀ = variableTimeCost (fun _ _ ↦ L) g a T hT x
      (scaleRelaxedControl T hT ρ) := by
    unfold J variableTimeCost
    rw [hnom, hC a x₀ T ρ, integral_scaleRelaxedControl]
    rfl
  have hJmin : ∀ z ∈ S, B (liftedEndpoint z) = B (liftedEndpoint z₀) → J z₀ ≤ J z := by
    rintro z ⟨a', y₀, d, hd, σ, rfl⟩ hBz
    let σ' := scaleRelaxedControl d hd σ
    let y := autonomousPath σ' hF y₀
    have hy₀ : y (timeZero d hd.le) = y₀ := autonomousPath_initial σ' hF y₀
    have hy₁ : y (timeEnd d hd.le) = y₀ + d • mF σ := by
      unfold y σ'
      rw [autonomousPath_terminal, integral_scaleRelaxedControl]
    have hadm : IsVariableTimeRelaxedAdmissible (fun _ _ ↦ F) {e | B e = b} a' d hd y σ' := by
      unfold IsVariableTimeRelaxedAdmissible
      rw [hy₀, hy₁]
      refine ⟨autonomousPath_isRelaxedTrajectory σ' hF y₀, ?_⟩
      change B (timeEndpoints a' y₀ d (mF σ)) = b
      rw [← he a' y₀ d σ, hBz, hnom]
      exact hx.2
    have hJ : J (liftedPoint F L a' y₀ d σ) = variableTimeCost (fun _ _ ↦ L) g a' d hd y σ' := by
      unfold J variableTimeCost
      rw [he a' y₀ d σ, hC a' y₀ d σ, hy₀, hy₁]
      unfold σ'
      rw [integral_scaleRelaxedControl]
      rfl
    rw [hJnom, hJ]
    exact hopt a' d hd y σ' hadm
  obtain ⟨c, b₁, hc, hne, hsep⟩ :=
    exists_convexEqualityMultiplier (convex_liftedDomain hF hL) ⟨a,x₀,T,hT,ρ,rfl⟩
      (B.comp liftedEndpoint) hD hJmin
  let P := c • Dg + b₁.comp B
  have hraw (a' : ℝ) (y₀ : E) (d : ℝ) (hd : 0 < d) (σ : UnitOccupation U) :
      0 ≤ P (timeEndpoints a' y₀ d (mF σ) - timeEndpoints a x₀ T (mF ρ)) +
        c * (d * mL σ - T * mL ρ) := by
    have h := hsep (liftedPoint F L a' y₀ d σ) ⟨a',y₀,d,hd,σ,rfl⟩
    change 0 ≤ c * (Dg (liftedEndpoint (liftedPoint F L a' y₀ d σ - z₀)) +
        liftedRunningCost (liftedPoint F L a' y₀ d σ - z₀)) +
      b₁ (B (liftedEndpoint (liftedPoint F L a' y₀ d σ - z₀))) at h
    rw [map_sub liftedEndpoint, map_sub liftedRunningCost,
      he a' y₀ d σ, he a x₀ T ρ, hC a' y₀ d σ, hC a x₀ T ρ] at h
    unfold P
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    linarith
  have hdiag' (t : ℝ) (v : E) : 0 ≤ P ((t,v), (t,v)) := by
    have h := hraw (a + t) (x₀ + v) T hT ρ
    have heq : timeEndpoints (a + t) (x₀ + v) T (mF ρ) - timeEndpoints a x₀ T (mF ρ) =
        ((t,v), (t,v)) := by
      ext <;> simp only [timeEndpoints, Prod.fst_sub, Prod.snd_sub] <;> abel
    simpa only [heq, sub_self, mul_zero, add_zero] using h
  have hdiag (t : ℝ) (v : E) : P ((t,v), (t,v)) = 0 := by
    have hn := hdiag' (-t) (-v)
    change 0 ≤ P (-((t,v), (t,v))) at hn
    rw [map_neg] at hn
    linarith [hdiag' t v]
  let α := -P ((0,0), (1,0))
  let p := -(P.comp ((ContinuousLinearMap.inr ℝ (ℝ × E) (ℝ × E)).comp
    (ContinuousLinearMap.inr ℝ ℝ E)))
  have hp (t : ℝ) (v : E) : P ((0,0),(t,v)) = -α * t - p v := by
    have heq : (((0,0),(t,v)) : Endpoints) =
        t • (((0,0),(1,0)) : Endpoints) + ((0,0),(0,v)) := by ext <;> simp
    rw [heq,map_add,map_smul]
    change t * P ((0,0),(1,0)) + P ((0,0),(0,v)) = _
    change _ = -(-P ((0,0),(1,0))) * t - (-P ((0,0),(0,v)))
    ring
  have hP (e : Endpoints) : P e =
      α * e.1.1 + p e.1.2 - α * e.2.1 - p e.2.2 := by
    have heq : e = (e.1,e.1) + ((0,0), e.2-e.1) := by ext <;> simp
    nth_rw 1 [heq]
    rw [map_add, hdiag e.1.1 e.1.2]
    change 0 + P ((0,0), (e.2.1-e.1.1,e.2.2-e.1.2)) = _
    rw [hp, map_sub]
    ring
  have hduration (d : ℝ) (hd : 0 < d) :
      0 ≤ (d - T) * (c * mL ρ - α - p (mF ρ)) := by
    calc
      0 ≤ P (timeEndpoints a x₀ d (mF ρ) - timeEndpoints a x₀ T (mF ρ)) +
          c * (d * mL ρ - T * mL ρ) := hraw a x₀ d hd ρ
      _ = _ := by
        rw [map_sub, hP, hP]
        simp only [timeEndpoints, map_add, map_smul, smul_eq_mul]
        ring
  have hconst : c * mL ρ - p (mF ρ) = α := by
    have hp' := hduration (T+1) (by linarith)
    have hm' := hduration (T/2) (by linarith)
    have h₁ := (mul_nonneg_iff_of_pos_left (show T + 1 - T > 0 by linarith)).mp hp'
    have h₂ : c * mL ρ - α - p (mF ρ) ≤ 0 := by
      by_contra! hpos
      exact (not_lt_of_ge hm') (mul_neg_of_neg_of_pos (by linarith) hpos)
    linarith
  have hpoint (u : U) : α ≤ c * L u - p (F u) := by
    let σ : UnitOccupation U := RelaxedControl.ofControl
      (horizonProbability 1 zero_lt_one) (fun _ ↦ u) measurable_const
    have hFσ : mF σ = F u := occupationIntegral_constantControl F hF u
    have hLσ : mL σ = L u := occupationIntegral_constantControl L hL u
    have h :
        0 ≤ T * ((c * L u - p (F u)) - (c * mL ρ - p (mF ρ))) := by
      calc
        0 ≤ P (timeEndpoints a x₀ T (mF σ) - timeEndpoints a x₀ T (mF ρ)) +
            c * (T * mL σ - T * mL ρ) := hraw a x₀ T hT σ
        _ = _ := by
          rw [map_sub, hP, hP, hFσ, hLσ]
          simp only [timeEndpoints, map_add, map_smul, smul_eq_mul]
          ring
    rw [hconst] at h
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hT).mp h)
  let H := fun u ↦ c * L u - p (F u)
  have hH : Continuous H :=
    (continuous_const.mul hL).sub (p.continuous.comp hF)
  let ρ' := scaleRelaxedControl T hT ρ
  have hiH := occupationIntegrable_of_continuous ρ' hH
  have hHavg : (∫ z, H z.2 ∂ρ'.measure) = α := by
    have hiL := occupationIntegrable_of_continuous ρ' hL
    have hiF := occupationIntegrable_of_continuous ρ' hF
    change (∫ z, c * L z.2 - p (F z.2) ∂ρ'.measure) = _
    rw [integral_sub (hiL.const_mul _) (p.integrable_comp hiF), integral_const_mul,
      p.integral_comp_comm hiF]
    unfold ρ'
    rw [integral_scaleRelaxedControl, integral_scaleRelaxedControl]
    exact hconst
  have haz : ∀ᵐ z ∂ρ'.measure, H z.2 = α := by
    have h := (integral_eq_zero_iff_of_nonneg
      (fun z : ControlTime T × U ↦ sub_nonneg.mpr (hpoint z.2))
      (hiH.sub (integrable_const α))).mp (by
        rw [integral_sub hiH (integrable_const α), hHavg, integral_const]
        simp [Measure.real])
    filter_upwards [h] with z hz
    exact sub_eq_zero.mp hz
  have hker : ∀ᵐ t ∂(horizonProbability T hT).toMeasure,
      ∫ u, H u ∂ρ'.kernel t = α := by
    have hk : ∀ᵐ z ∂(horizonProbability T hT).toMeasure ⊗ₘ ρ'.kernel, H z.2 = α := by
      rwa [ρ'.disintegrate]
    filter_upwards [Measure.ae_ae_of_ae_compProd hk] with t ht
    have heq : H =ᵐ[ρ'.kernel t] fun _ ↦ α := ht
    rw [integral_congr_ae heq, integral_const]
    simp [Measure.real]
  have hmin : α = sInf (Set.range H) := by
    obtain ⟨u, -, hu, hleast⟩ :=
      isCompact_univ.exists_sInf_image_eq_and_le (univ_nonempty : (univ : Set U).Nonempty)
        hH.continuousOn
    rw [← image_univ, hu]
    refine le_antisymm (hpoint u) ?_
    have h := integral_mono (integrable_const (H u)) hiH (fun z ↦ hleast z.2 (mem_univ _))
    simpa [Measure.real, hHavg] using h
  refine ⟨c, α, p, hc, ?_, hpoint, hker, hmin, ?_⟩
  · rintro ⟨hc₀, hp₀⟩
    apply hne
    refine ⟨hc₀, ?_⟩
    have hα₀ : α = 0 := by simpa [hc₀, hp₀] using hconst.symm
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨e, rfl⟩ := hB w
    have heq := hP e
    simpa [P, hc₀, hα₀, hp₀] using heq
  · intro e he
    have hBe : B e = 0 := he
    have heq := hP e
    simp only [P, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, hBe,
      map_zero, add_zero] at heq
    linarith

end PMP

end OptimalControl

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.OptimalControl.ContinuousTime.OrdinaryNonlinearPathConstraintPMP
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Ordinary controls preserve an inward first variation after repairing a curved endpoint. -/

open Set Filter MeasureTheory OptimalControl ContinuousLinearMap DynamicalSystems
open scoped Topology Interval

namespace DynamicalSystemsTest.OrdinaryComparisonEndpointRepair

private abbrev E := ℝ × ℝ
private abbrev Time := ControlTime 1
private abbrev Path := C(Time, E)
private def box : Set E := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
private abbrev U := box

local instance : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
local instance : Nonempty U := ⟨⟨(0, 0), by norm_num [box]⟩⟩

private def velocity (_ : E) (u : U) : E := (u : E)
private def finish : Time := ⟨1, zero_le_one, le_rfl⟩

private noncomputable def ray : E →L[ℝ] Path := by
  let r : E →ₗ[ℝ] Path :=
    { toFun := fun x ↦ ⟨fun t ↦ (t : ℝ) • x, continuous_subtype_val.smul continuous_const⟩
      map_add' := by
        intro x y
        apply ContinuousMap.ext
        intro t
        exact smul_add (t : ℝ) x y
      map_smul' := by
        intro c x
        apply ContinuousMap.ext
        intro t
        change (t : ℝ) • (c • x) = c • ((t : ℝ) • x)
        rw [smul_smul, smul_smul, mul_comm] }
  exact r.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg x)).mpr
    intro t
    change ‖(t : ℝ) • x‖ ≤ ‖x‖
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg x) t.2.2

private theorem ray_apply (x : E) (t : Time) : ray x t = (t : ℝ) • x := rfl
private theorem ray_finish (x : E) : ray x finish = x := one_smul ℝ x
private theorem ray_norm (x : E) : ‖ray x‖ ≤ ‖x‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg x)).mpr
  intro t
  rw [ray_apply, norm_smul, Real.norm_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (norm_nonneg x) t.2.2

private theorem ray_ordinary {x : E} (hx : x ∈ box) :
    ray x ∈ ordinaryComparisonPaths one_pos velocity 0 := by
  let u (_ : Time) : U := ⟨x, hx⟩
  let ν := horizonProbability 1 one_pos
  let ρ := RelaxedControl.ofControl ν u measurable_const
  have hF : Continuous (Function.uncurry velocity) := continuous_subtype_val.comp continuous_snd
  refine ⟨u, measurable_const, (isRelaxedTrajectory_iff_caratheodory one_pos hF ρ (ray x) 0).mpr ?_⟩
  intro t ht
  change ray x (projIcc 0 1 zero_le_one t) = 0 + ∫ s in 0..t,
    ∫ w, velocity (ray x (projIcc 0 1 zero_le_one s)) w ∂ρ.kernel (projIcc 0 1 zero_le_one s)
  rw [ray_apply, projIcc_of_mem zero_le_one ht, zero_add]
  have he := ae_horizonProbability_clamp one_pos (RelaxedControl.kernel_ofControl_ae_dirac
    (ν := ν) u measurable_const)
  have hI : (∫ s in 0..t, ∫ w, velocity (ray x (projIcc 0 1 zero_le_one s)) w
      ∂ρ.kernel (projIcc 0 1 zero_le_one s)) = ∫ _s in 0..t, x := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc le_rfl ht.2)) he]
      with s hs
    simp only [velocity, ρ, hs, integral_dirac, u]
  rw [hI, intervalIntegral.integral_const, sub_zero]

private noncomputable def d : Path := ray (-1, 0)
private noncomputable def correction : ℝ →L[ℝ] Path := ray.comp (inr ℝ ℝ ℝ)
private noncomputable def solve : (ℝ × ℝ) →L[ℝ] Path := pathCorrectionDerivative d correction

private theorem solve_apply (s y : ℝ) : solve (s, y) = ray (-s, y) := by
  rw [solve, pathCorrectionDerivative_apply]
  change s • ray (-1, 0) + ray (0, y) = _
  rw [← map_smul, ← map_add]
  congr 1
  ext <;> simp

private noncomputable def xEnd : Path →L[ℝ] ℝ :=
  (fst ℝ ℝ ℝ).comp (ContinuousMap.evalCLM ℝ (M := E) finish)
private noncomputable def yEnd : Path →L[ℝ] ℝ :=
  (snd ℝ ℝ ℝ).comp (ContinuousMap.evalCLM ℝ (M := E) finish)
private noncomputable def endpoint (z : Path) : ℝ := yEnd z - (xEnd z) ^ 2

private theorem endpoint_deriv : HasFDerivAt endpoint yEnd (0 : Path) := by
  have he := yEnd.hasFDerivAt.sub ((xEnd.hasFDerivAt (x := (0 : Path))).pow 2)
  change HasFDerivAt ((yEnd : Path → ℝ) - (fun z : Path ↦ (xEnd z) ^ 2)) yEnd (0 : Path)
  simpa using he

private theorem correction_cert :
    HasOrdinaryPathCorrection (ordinaryComparisonPaths one_pos velocity 0) 0 d correction := by
  refine ⟨solve, 1, map_zero _, one_pos, solve.hasFDerivAt, fun η hη ↦ ?_⟩
  have hsmall : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, s < min (1 / 4) (η / 2) :=
    (eventually_lt_nhds (lt_min (by norm_num) (half_pos hη))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with s hs hpos
  have hs₀ : 0 < s := hpos
  have hs₁ : s < 1 / 4 := hs.trans_le (min_le_left _ _)
  have hsη : s < η / 2 := hs.trans_le (min_le_right _ _)
  let z (y : Metric.closedBall (0 : ℝ) (1 * s)) := ray (-s, (y : ℝ) + 2 * s ^ 2)
  have hzc : Continuous z := ray.continuous.comp
    (continuous_const.prodMk (continuous_subtype_val.add continuous_const))
  refine ⟨z, hzc, fun y ↦ ⟨?_, ?_⟩⟩
  · apply ray_ordinary
    have hy : |(y : ℝ)| ≤ s := by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp y.2
    have herr : 2 * s ^ 2 ≤ s := by nlinarith [mul_nonneg hs₀.le (show 0 ≤ 1 - 2 * s by linarith)]
    have hb := abs_le.mp hy
    change -s ∈ Icc (-1 : ℝ) 1 ∧ (y : ℝ) + 2 * s ^ 2 ∈ Icc (-1 : ℝ) 1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [sq_nonneg s], by linarith⟩⟩
  · rw [solve_apply]
    change ‖ray (-s, (y : ℝ) + 2 * s ^ 2) - ray (-s, (y : ℝ))‖ ≤ η * s
    rw [← map_sub]
    have h : (-s, (y : ℝ) + 2 * s ^ 2) - (-s, (y : ℝ)) = ((0, 2 * s ^ 2) : E) := by ext <;> simp
    rw [h]
    apply (ray_norm _).trans
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hsη.le hs₀.le]

/-- The family contains actual ordinary trajectories with a quadratic endpoint defect.
Exact repair preserves their inward first variation for the equality `y(1) = x(1)^2`. -/
theorem exact_ordinary_curved_endpoint_firstOrder :
    ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0,
      ∃ z ∈ ordinaryComparisonPaths one_pos velocity 0, endpoint z = 0 ∧
        (z finish).1 < 0 ∧ ‖z - s • d‖ ≤ ε * s := by
  have hHd : yEnd d = 0 := by change (ray (-1, 0) finish).2 = 0; rw [ray_finish]
  have hR : yEnd.comp correction = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro q
    change (ray (0, q) finish).2 = q
    rw [ray_finish]
  obtain ⟨u, r, hbase, hr, hdiff, hfam⟩ := correction_cert
  have hHd' : HasFDerivAt endpoint yEnd (u 0) := hbase.symm ▸ endpoint_deriv
  have hHc' : ∃ ρ > 0, ContinuousOn endpoint (Metric.ball (u 0) ρ) := by
    rw [hbase]
    exact ⟨1, one_pos, (yEnd.continuous.sub (xEnd.continuous.pow 2)).continuousOn⟩
  have he := exists_ordinary_comparison_firstOrder_of_ballApprox hdiff
    (fun s y ↦ pathCorrectionDerivative_apply d correction (s, y)) hHd' hHc' hHd hR hr hfam
  have hzero : endpoint (0 : Path) = 0 := by simp [endpoint]
  intro ε hε
  have hε' : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  filter_upwards [he _ hε', self_mem_nhdsWithin] with s hs hpos
  obtain ⟨z, hz, hzH, hfirst⟩ := hs
  rw [hbase, hzero] at hzH
  rw [hbase, sub_zero] at hfirst
  have hnorm := (ContinuousMap.norm_coe_le_norm (z - s • d) finish).trans hfirst
  have hx : ‖((z - s • d) finish).1‖ ≤ min ε (1 / 2) * s := (le_max_left _ _).trans hnorm
  rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, d, ray_finish] at hx
  change |(z finish).1 - s * (-1)| ≤ min ε (1 / 2) * s at hx
  have hs₀ : 0 < s := hpos
  have hhalf := mul_le_mul_of_nonneg_right (min_le_right ε (1 / 2)) hs₀.le
  have hinward : (z finish).1 < 0 := by linarith [(abs_le.mp hx).2]
  exact ⟨z, hz, hzH, hinward,
    hfirst.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hs₀.le)⟩

/-- The repaired comparisons also give the inward first-order cost inequality for
minimizing `-x(1)` under the terminal state bound `x(1) ≤ 0`. -/
theorem repaired_ordinary_inward_cost_nonneg : 0 ≤ (-xEnd) d := by
  let κ : C(Unit, Time) := ContinuousMap.const _ finish
  let g (q : Unit × E) : ℝ := q.2.1
  let Dg (_ : Unit × E) : E →L[ℝ] ℝ := fst ℝ ℝ ℝ
  have hg : Continuous g := continuous_snd.fst
  let G := pathReadout κ g hg
  let DG := pathReadoutDerivative κ Dg continuous_const (0 : Path)
  let S := {z | z ∈ ordinaryComparisonPaths one_pos velocity 0 ∧ endpoint z = 0}
  have hG : HasFDerivAt G DG (0 : Path) :=
    (hasStrictFDerivAt_pathReadout κ g Dg hg continuous_const
      (fun _ _ ↦ (fst ℝ ℝ ℝ).hasFDerivAt) (0 : Path)).hasFDerivAt
  have hsafe : G (0 : Path) ≤ 0 := fun _ ↦ le_rfl
  have hopt : IsLocalMinOn (fun z ↦ (-xEnd) z) {z | z ∈ S ∧ G z ≤ 0} (0 : Path) := by
    apply IsMinOn.isLocalMinOn
    intro z hz
    have hb : (z finish).1 ≤ 0 := hz.2 ()
    change (-xEnd) 0 ≤ (-xEnd) z
    rw [map_zero, neg_apply]
    exact neg_nonneg.mpr hb
  have hslack (q : Unit) : G (0 : Path) q + DG d q ≤ -(1 : ℝ) := by
    rw [pathReadoutDerivative_apply]
    change 0 + (ray (-1, 0) finish).1 ≤ -1
    rw [ray_finish, zero_add]
  have ha (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0,
      ∃ z ∈ S, ‖z - (0 : Path) - s • d‖ ≤ ε * s := by
    filter_upwards [exact_ordinary_curved_endpoint_firstOrder ε hε] with s hs
    obtain ⟨z, hz, he, _, hfirst⟩ := hs
    exact ⟨z, ⟨hz, he⟩, by simpa only [sub_zero] using hfirst⟩
  exact costDerivative_nonneg_of_uniformInward_ordinaryApproximations
    (-xEnd).hasFDerivAt hG hsafe hopt one_pos hslack ha

#print axioms exact_ordinary_curved_endpoint_firstOrder
#print axioms repaired_ordinary_inward_cost_nonneg

end DynamicalSystemsTest.OrdinaryComparisonEndpointRepair

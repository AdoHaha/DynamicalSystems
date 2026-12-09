/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Multipliers for finite comparison families

The quadratic endpoint penalty derives a normalized Fritz John multiplier from
actual constrained optimality on a convex parameter set. Compactness of the
normalized multiplier set then makes the same multiplier work across all
comparison directions, including when the cost weight vanishes.
-/

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace EndpointFamily

variable {V E : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Joint Fritz John multipliers for an equality-constrained minimum on a compact
convex parameter set. Quadratic penalization of the endpoint error permits a
zero cost multiplier and requires no rank condition on the equality derivative. -/
theorem exists_normalized_multiplier
    {S : Set V} {v₀ : V} {J : V → ℝ} {C : V → E}
    {DJ : V → V →L[ℝ] ℝ} {DC : V → V →L[ℝ] E}
    (hS : IsCompact S) (hconv : Convex ℝ S) (hv₀ : v₀ ∈ S)
    (hopt : ∀ v ∈ S, C v = C v₀ → J v₀ ≤ J v)
    (hJ : ∀ v ∈ S, HasFDerivAt J (DJ v) v)
    (hC : ∀ v ∈ S, HasFDerivAt C (DC v) v)
    (hDJ : ContinuousWithinAt DJ S v₀) (hDC : ContinuousWithinAt DC S v₀) :
    ∃ w : ℝ × E, ‖w‖ = 1 ∧ 0 ≤ w.1 ∧
      ∀ v ∈ S, 0 ≤ w.1 * DJ v₀ (v - v₀) + ⟪w.2, DC v₀ (v - v₀)⟫ := by
  let k (n : ℕ) : ℝ := n + 1
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  let P (n : ℕ) (v : V) :=
    J v + ‖v - v₀‖ ^ 2 + k n / 2 * ‖C v - C v₀‖ ^ 2
  have hJc : ContinuousOn J S := fun v hv ↦ (hJ v hv).continuousAt.continuousWithinAt
  have hCc : ContinuousOn C S := fun v hv ↦ (hC v hv).continuousAt.continuousWithinAt
  have hPc (n : ℕ) : ContinuousOn (P n) S := by
    exact (hJc.add ((continuous_id.sub continuous_const).continuousOn.norm.pow 2)).add
      (continuousOn_const.mul ((hCc.sub continuousOn_const).norm.pow 2))
  choose z hzS hzmin using fun n ↦ hS.exists_isMinOn ⟨v₀, hv₀⟩ (hPc n)
  have hzle (n : ℕ) : P n (z n) ≤ J v₀ := by
    simpa [P] using hzmin n hv₀
  obtain ⟨vmin, hvminS, hvmin⟩ := hS.exists_isMinOn ⟨v₀, hv₀⟩ hJc
  have hbound (n : ℕ) : k n / 2 * ‖C (z n) - C v₀‖ ^ 2 ≤ J v₀ - J vmin := by
    have h := hzle n
    dsimp [P] at h
    have hjle : J vmin ≤ J (z n) := hvmin (hzS n)
    linarith only [h, hjle, sq_nonneg ‖z n - v₀‖]
  let raw (n : ℕ) : ℝ × E := (1, k n • (C (z n) - C v₀))
  have hraw (n : ℕ) : 0 < ‖raw n‖ := by
    apply norm_pos_iff.mpr
    intro he
    have := congrArg Prod.fst he
    simp [raw] at this
  let w (n : ℕ) := ‖raw n‖⁻¹ • raw n
  have hws (n : ℕ) : w n ∈ Metric.sphere (0 : ℝ × E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hraw n)), inv_mul_cancel₀ (hraw n).ne']
  have hprod : IsCompact (S ×ˢ Metric.sphere (0 : ℝ × E) 1) :=
    hS.prod (isCompact_sphere _ _)
  obtain ⟨⟨a, m⟩, ⟨haS, hmS⟩, φ, hφ, hlim⟩ :=
    hprod.tendsto_subseq (x := fun n ↦ (z n, w n)) (fun n ↦ ⟨hzS n, hws n⟩)
  have hza : Tendsto (fun n ↦ z (φ n)) atTop (𝓝 a) :=
    hlim.fst_nhds
  have hwm : Tendsto (fun n ↦ w (φ n)) atTop (𝓝 m) :=
    hlim.snd_nhds
  have hCs : Tendsto (fun n ↦ C (z (φ n))) atTop (𝓝 (C a)) :=
    (hC a haS).continuousAt.tendsto.comp hza
  have hsmall : Tendsto (fun n ↦ (J v₀ - J vmin) / (k (φ n) / 2)) atTop (𝓝 0) := by
    have hk' : Tendsto (fun n ↦ k (φ n) / 2) atTop atTop := by
      have hkn : Tendsto k atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      exact Tendsto.atTop_div_const (by norm_num) (hkn.comp hφ.tendsto_atTop)
    exact tendsto_const_nhds.div_atTop hk'
  have hCa : C a = C v₀ := by
    have hsq' : Tendsto (fun n ↦ ‖C (z (φ n)) - C v₀‖ ^ 2) atTop
        (𝓝 (‖C a - C v₀‖ ^ 2)) := (hCs.sub tendsto_const_nhds).norm.pow 2
    have hz : ‖C a - C v₀‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto' hsq' hsmall fun n ↦ by
      apply (le_div_iff₀ (by positivity : 0 < k (φ n) / 2)).2
      simpa [mul_comm] using hbound (φ n)
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (C a - C v₀)]))
  have ha : a = v₀ := by
    have hcont : Tendsto (fun n ↦ J (z (φ n)) + ‖z (φ n) - v₀‖ ^ 2)
        atTop (𝓝 (J a + ‖a - v₀‖ ^ 2)) :=
      (((hJ a haS).continuousAt.tendsto.comp hza)).add ((hza.sub tendsto_const_nhds).norm.pow 2)
    have hcost : J a + ‖a - v₀‖ ^ 2 ≤ J v₀ := le_of_tendsto' hcont fun n ↦ by
      have h := hzle (φ n)
      dsimp [P] at h
      linarith [mul_nonneg (show 0 ≤ k (φ n) / 2 by positivity)
        (sq_nonneg ‖C (z (φ n)) - C v₀‖)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [hopt a haS hCa]))
  have hza₀ : Tendsto (fun n ↦ z (φ n)) atTop (𝓝 v₀) := ha ▸ hza
  have hzwithin : Tendsto (fun n ↦ z (φ n)) atTop (𝓝[S] v₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hza₀, Eventually.of_forall fun n ↦ hzS (φ n)⟩
  have hw1 (n : ℕ) : (w n).1 = ‖raw n‖⁻¹ := by simp [w, raw]
  have hm₁ : 0 ≤ m.1 := ge_of_tendsto' hwm.fst_nhds fun n ↦ by
    rw [hw1]
    exact inv_nonneg.mpr (hraw _).le
  refine ⟨m, mem_sphere_zero_iff_norm.mp hmS, hm₁, fun v hv ↦ ?_⟩
  have htend : Tendsto (fun n ↦
      (w (φ n)).1 * DJ (z (φ n)) (v - z (φ n)) +
      ⟪(w (φ n)).2, DC (z (φ n)) (v - z (φ n))⟫ +
      2 * (w (φ n)).1 * ⟪z (φ n) - v₀, v - z (φ n)⟫) atTop
      (𝓝 (m.1 * DJ v₀ (v - v₀) + ⟪m.2, DC v₀ (v - v₀)⟫)) := by
    have hd : Tendsto (fun n ↦ v - z (φ n)) atTop (𝓝 (v - v₀)) :=
      tendsto_const_nhds.sub hza₀
    have hj : Tendsto (fun n ↦ DJ (z (φ n)) (v - z (φ n))) atTop (𝓝 (DJ v₀ (v - v₀))) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _
        |>.comp ((Filter.Tendsto.comp hDJ hzwithin).prodMk_nhds hd)
    have hc : Tendsto (fun n ↦ DC (z (φ n)) (v - z (φ n))) atTop (𝓝 (DC v₀ (v - v₀))) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (F := E)).continuous.tendsto _
        |>.comp ((Filter.Tendsto.comp hDC hzwithin).prodMk_nhds hd)
    have hcore := (hwm.fst_nhds.mul hj).add (hwm.snd_nhds.inner hc)
    have htwo : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have hdisp : Tendsto (fun n ↦ z (φ n) - v₀) atTop (𝓝 (v₀ - v₀)) :=
      hza₀.sub tendsto_const_nhds
    have herr := (htwo.mul hwm.fst_nhds).mul (hdisp.inner hd)
    simpa using hcore.add herr
  apply ge_of_tendsto' htend
  intro i
  let n := φ i
  have hpn :
      HasFDerivAt (P n)
        (DJ (z n) + (2 : ℝ) • innerSL ℝ (z n - v₀) +
          (k n / 2) • ((2 : ℝ) • innerSL ℝ (C (z n) - C v₀)).comp (DC (z n))) (z n) := by
    have hnorm := (hasStrictFDerivAt_norm_sq (z n - v₀)).hasFDerivAt.comp (z n)
      ((hasFDerivAt_id (z n)).sub_const v₀)
    rw [ContinuousLinearMap.comp_id] at hnorm
    have hcost := (hasStrictFDerivAt_norm_sq (C (z n) - C v₀)).hasFDerivAt.comp (z n)
      ((hC (z n) (hzS n)).sub_const (C v₀))
    convert ((hJ (z n) (hzS n)).add hnorm).add (hcost.const_smul (k n / 2)) using 1
    · rfl
    · simp [two_smul]
  have hsign := (hzmin n).isLocalMinOn.hasFDerivWithinAt_nonneg
    hpn.hasFDerivWithinAt (sub_mem_posTangentConeAt_of_openSegment_subset
      ((openSegment_subset_segment ℝ _ _).trans (hconv.segment_subset (hzS n) hv)))
  have hscaled := mul_nonneg (inv_nonneg.mpr (hraw n).le) hsign
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul] at hscaled
  change 0 ≤ (w n).1 * DJ (z n) (v - z n) + ⟪(w n).2, DC (z n) (v - z n)⟫ +
    2 * (w n).1 * ⟪z n - v₀, v - z n⟫
  rw [hw1]
  change 0 ≤ ‖raw n‖⁻¹ * DJ (z n) (v - z n) +
    ⟪‖raw n‖⁻¹ • (k n • (C (z n) - C v₀)), DC (z n) (v - z n)⟫ +
    2 * ‖raw n‖⁻¹ * ⟪z n - v₀, v - z n⟫
  simp only [real_inner_smul_left]
  convert hscaled using 1
  ring


section FiniteFamilies

variable {ι : Type*} [DecidableEq ι]

/-- The nonnegative comparison weights whose sum is at most one. The remaining
weight is assigned to the reference competitor. -/
noncomputable def comparisonSimplex (I : Finset ι) : Set (EuclideanSpace ℝ I) :=
  convexHull ℝ (insert 0 (range (fun i : I ↦ EuclideanSpace.single i 1)))

/-- Use a single multiplier for all comparison directions. Each finite list
has its own actual cost and endpoint map, and its own parameter dimension.
Optimality and differentiability are local at the reference parameters.
The derivatives at zero must give the stated directional values. -/
theorem exists_common_normalized_multiplier
    (costVariation : ι → ℝ) (endpointVariation : ι → E)
    (families : ∀ I : Finset ι, ∃
      (J : EuclideanSpace ℝ I → ℝ) (C : EuclideanSpace ℝ I → E)
      (DJ : EuclideanSpace ℝ I → EuclideanSpace ℝ I →L[ℝ] ℝ)
      (DC : EuclideanSpace ℝ I → EuclideanSpace ℝ I →L[ℝ] E),
      (∀ᶠ v in 𝓝 0, v ∈ comparisonSimplex I → C v = C 0 → J 0 ≤ J v) ∧
      (∀ᶠ v in 𝓝 0, HasFDerivAt J (DJ v) v ∧ HasFDerivAt C (DC v) v) ∧
      ContinuousAt DJ 0 ∧ ContinuousAt DC 0 ∧
      (∀ i : I, DJ 0 (EuclideanSpace.single i 1) = costVariation i) ∧
      (∀ i : I, DC 0 (EuclideanSpace.single i 1) = endpointVariation i)) :
    ∃ w : ℝ × E, ‖w‖ = 1 ∧ 0 ≤ w.1 ∧
      ∀ i, 0 ≤ w.1 * costVariation i + ⟪w.2, endpointVariation i⟫ := by
  let S := Metric.sphere (0 : ℝ × E) 1 ∩ {w : ℝ × E | 0 ≤ w.1}
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const continuous_fst)
  let H (i : ι) := {w : ℝ × E | 0 ≤ w.1 * costVariation i + ⟪w.2, endpointVariation i⟫}
  have hH (i : ι) : IsClosed (H i) := isClosed_le continuous_const
    ((continuous_fst.mul continuous_const).add (continuous_snd.inner continuous_const))
  obtain ⟨w, hwS, hwH⟩ := hS.inter_iInter_nonempty H hH fun I ↦ by
    obtain ⟨J, C, DJ, DC, hopt, hdiff, hDJ, hDC, hj, hc⟩ := families I
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hopt.and hdiff)
    let δ := min (r / 2) 1
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    have hδ₁ : δ ≤ 1 := min_le_right _ _
    have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
    let K := comparisonSimplex I ∩ Metric.closedBall 0 δ
    have hK : IsCompact K :=
      (((finite_range _).insert 0).isCompact_convexHull ℝ).inter_right
        Metric.isClosed_closedBall
    have hconvK : Convex ℝ K := (convex_convexHull ℝ _).inter (convex_closedBall _ _)
    have hzero : (0 : EuclideanSpace ℝ I) ∈ K :=
      ⟨subset_convexHull ℝ _ (mem_insert _ _), Metric.mem_closedBall_self hδ.le⟩
    have hlocal (v : EuclideanSpace ℝ I) (hv : v ∈ K) :=
      hball v (Metric.closedBall_subset_ball hδr hv.2)
    obtain ⟨m, hm, hm₁, hmI⟩ := exists_normalized_multiplier hK hconvK hzero
      (fun v hv ↦ (hlocal v hv).1 hv.1) (fun v hv ↦ (hlocal v hv).2.1)
      (fun v hv ↦ (hlocal v hv).2.2) hDJ.continuousWithinAt hDC.continuousWithinAt
    refine ⟨m, ⟨mem_sphere_zero_iff_norm.mpr hm, hm₁⟩, ?_⟩
    simp only [mem_iInter]
    intro i hi
    let e := EuclideanSpace.single (⟨i, hi⟩ : I) (1 : ℝ)
    have he : e ∈ comparisonSimplex I :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self (⟨i, hi⟩ : I)))
    have hseg : δ • e ∈ segment ℝ (0 : EuclideanSpace ℝ I) e := by
      exact ⟨1 - δ, δ, sub_nonneg.mpr hδ₁, hδ.le, by ring, by simp⟩
    have hmem : δ • e ∈ K :=
      ⟨(convex_convexHull ℝ _).segment_subset hzero.1 he hseg,
        by simp [e, norm_smul, abs_of_nonneg hδ.le]⟩
    have hd := hmI _ hmem
    simp only [sub_zero, map_smul, smul_eq_mul, real_inner_smul_right] at hd
    change 0 ≤ m.1 * (δ * DJ 0 (EuclideanSpace.single ⟨i, hi⟩ 1)) +
      δ * ⟪m.2, DC 0 (EuclideanSpace.single ⟨i, hi⟩ 1)⟫ at hd
    rw [hj, hc] at hd
    exact nonneg_of_mul_nonneg_left (by nlinarith only [hd]) hδ
  refine ⟨w, mem_sphere_zero_iff_norm.mp hwS.1, hwS.2, ?_⟩
  exact mem_iInter.mp hwH

end FiniteFamilies

end EndpointFamily

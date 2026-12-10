/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.ClockPMPAlgebra
public import DynamicalSystems.OptimalControl.ContinuousTime.CompactRelaxedField
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Transform the unit-interval physical covector to the original time
variable, including the conditional law of the rescaled occupation measure. -/

public section

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Interval

namespace OptimalControl

private theorem absolutelyContinuousOnInterval_reindex {Y : Type*} [PseudoMetricSpace Y]
    {p : ℝ → Y} {a d : ℝ} (hd : 0 < d) (hp : AbsolutelyContinuousOnInterval p 0 1) :
    AbsolutelyContinuousOnInterval (fun t ↦ p ((t - a) / d)) a (a + d) := by
  let g (t : ℝ) := (t - a) / d
  let e := OrderEmbedding.ofStrictMono g (fun x y h ↦
    (div_lt_div_iff_of_pos_right hd).mpr (sub_lt_sub_right h a))
  have hg (t : ℝ) (ht : t ∈ Icc a (a + d)) : g t ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_one hd).mpr (by linarith [ht.2])⟩
  have hd' (t s : ℝ) : dist (g t) (g s) = dist t s / d := by
    simp only [g, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hd]
    ring_nf
  rw [absolutelyContinuousOnInterval_iff] at hp ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hp ε hε
  refine ⟨δ * d, mul_pos hδ hd, ?_⟩
  intro E hE hlen
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ (g (E.2 i).1, g (E.2 i).2))
  have hE' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 := by
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨h₁, h₂⟩ := hE.1 i hi
      rw [uIcc_of_le (le_add_of_nonneg_right hd.le)] at h₁ h₂
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact ⟨hg _ h₁, hg _ h₂⟩
    · intro i hi j hj hij
      apply disjoint_left.mpr
      intro z hzi hzj
      let x : ℝ := a + d * z
      have hx : g x = z := by dsimp [g, x]; field_simp; ring
      have hxI (k : ℕ) (hz : z ∈ uIoc (g (E.2 k).1) (g (E.2 k).2)) :
          x ∈ uIoc (E.2 k).1 (E.2 k).2 := by
        have hh := e.preimage_uIoc (E.2 k).1 (E.2 k).2
        rw [← hh]
        exact show g x ∈ uIoc (g (E.2 k).1) (g (E.2 k).2) by rwa [hx]
      exact disjoint_left.mp (hE.2 hi hj hij) (hxI i hzi) (hxI j hzj)
  apply hbound E' hE'
  change (∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2)) < δ
  simp_rw [hd']
  rw [← Finset.sum_div]
  exact (div_lt_iff₀ hd).mpr hlen

private theorem ae_reindex {a d : ℝ} (hd : 0 < d) {p : ℝ → Prop}
    (hp : ∀ᵐ s ∂volume, p s) : ∀ᵐ t ∂volume, p ((t - a) / d) := by
  have hm : Measure.QuasiMeasurePreserving (fun z : ℝ ↦ d⁻¹ * z) volume volume := by
    refine ⟨continuous_const.mul continuous_id |>.measurable, ?_⟩
    rw [Real.map_volume_mul_left (inv_ne_zero hd.ne')]
    exact fun s hs ↦ by simp [Measure.smul_apply, hs]
  apply ((hm.comp (measurePreserving_sub_right volume a).quasiMeasurePreserving).ae hp).mono
  intro t ht
  simpa only [Function.comp_apply, div_eq_inv_mul] using ht


variable {E M U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Nonempty U]

local notation "Dual" => E →L[ℝ] ℝ
local notation "PhysicalEndpoints" => (ℝ × E) × (ℝ × E)

set_option maxHeartbeats 450000 in
-- Simultaneous reindexing keeps the endpoint, state, and kernel conventions aligned.
/-- Transfer all the conditions of the normalized-time variable-terminal-time
PMP to the original physical interval, using the law belonging to the actual
physical occupation measure. -/
theorem variableTimeRelaxedPMP_reindex
    (a d : ℝ) (hd : 0 < d) (x : ControlTime d →ᵇ E)
    (ρ : RelaxedControl (ControlTime 1) U (horizonProbability 1 zero_lt_one))
    (F : (ℝ × E) → U → E) (DF : (ℝ × E) → U → (ℝ × E) →L[ℝ] E)
    (L : (ℝ × E) → U → ℝ) (DL : (ℝ × E) → U → (ℝ × E) →L[ℝ] ℝ)
    (DG : PhysicalEndpoints →L[ℝ] M) (dg : PhysicalEndpoints →L[ℝ] ℝ)
    (c : ℝ) (p : ℝ → Dual) (hp : AbsolutelyContinuousOnInterval p 0 1)
    (hder :
      let proj := projIcc (0 : ℝ) 1 zero_le_one
      let xn := fun s ↦ normalizeControlPath d hd x (proj s)
      ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → HasDerivAt p
        (d • ∫ u, controlHamiltonianStateDerivative c DL DF
          (a + d * s, xn s) (p s) u ∂ρ.kernel (proj s)) s)
    (hmin :
      let proj := projIcc (0 : ℝ) 1 zero_le_one
      let xn := fun s ↦ normalizeControlPath d hd x (proj s)
      ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ∀ u,
        (∫ v, controlHamiltonian c L F ((a + d * s, xn s), p s) v ∂ρ.kernel (proj s)) ≤
          controlHamiltonian c L F ((a + d * s, xn s), p s) u)
    (htan :
      let xn := fun s ↦ normalizeControlPath d hd x (projIcc (0 : ℝ) 1 zero_le_one s)
      let m := fun s ↦ sInf (range (controlHamiltonian c L F ((a + d * s, xn s), p s)))
      ∀ η ∈ DG.ker, m 0 * η.1.1 + p 0 η.1.2 - m 1 * η.2.1 - p 1 η.2.2 - c * dg η = 0)
    (hnt : ¬ (c = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, p s = 0)) :
    let P := fun t ↦ p ((t - a) / d)
    let X := fun t ↦ x (projIcc (0 : ℝ) d hd.le (t - a))
    let σ := scaleRelaxedControl d hd ρ
    let μ := fun t ↦ σ.kernel (projIcc (0 : ℝ) d hd.le (t - a))
    AbsolutelyContinuousOnInterval P a (a + d) ∧
      (∀ᵐ t : ℝ, t ∈ Icc a (a + d) → HasDerivAt P
        (∫ u, controlHamiltonianStateDerivative c DL DF (t, X t) (P t) u ∂μ t) t) ∧
      (∀ᵐ t : ℝ, t ∈ Icc a (a + d) → ∀ u,
        (∫ v, controlHamiltonian c L F ((t, X t), P t) v ∂μ t) ≤
          controlHamiltonian c L F ((t, X t), P t) u) ∧
      (let m := fun t ↦ sInf (range (controlHamiltonian c L F ((t, X t), P t)))
       ∀ η ∈ DG.ker, m a * η.1.1 + P a η.1.2 - m (a + d) * η.2.1 -
         P (a + d) η.2.2 - c * dg η = 0) ∧
      ¬ (c = 0 ∧ ∀ t ∈ Icc a (a + d), P t = 0) := by
  let n (t : ℝ) := (t - a) / d
  let P (t : ℝ) := p (n t)
  let proj := projIcc (0 : ℝ) 1 zero_le_one
  let elapsed (t : ℝ) := projIcc (0 : ℝ) d hd.le (t - a)
  let X (t : ℝ) := x (elapsed t)
  let xn (s : ℝ) := normalizeControlPath d hd x (proj s)
  let σ := scaleRelaxedControl d hd ρ
  let μ (t : ℝ) := σ.kernel (elapsed t)
  have hn (t : ℝ) (ht : t ∈ Icc a (a + d)) : n t ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_one hd).mpr (by linarith [ht.2])⟩
  have hn' (t : ℝ) : a + d * n t = t := by dsimp [n]; field_simp; ring
  have he (t : ℝ) (ht : t ∈ Icc a (a + d)) :
      (scaleControlTime d hd).symm (elapsed t) = proj (n t) := by
    have hτ : t - a ∈ Icc 0 d := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    change (scaleControlTime d hd).symm (projIcc 0 d hd.le (t - a)) =
      projIcc 0 1 zero_le_one (n t)
    rw [projIcc_of_mem hd.le hτ, projIcc_of_mem zero_le_one (hn t ht)]
    apply Subtype.ext
    rfl
  have hX (t : ℝ) (ht : t ∈ Icc a (a + d)) : xn (n t) = X t := by
    change x (scaleControlTime d hd (proj (n t))) = x (elapsed t)
    rw [← he t ht, Homeomorph.apply_symm_apply]
  have hkernel := RelaxedControl.kernel_reindexTime_ae (scaleControlTime d hd).toMeasurableEquiv
    (map_horizonProbability_scale d hd) ρ
  have hker₀ : ∀ᵐ t : ℝ, t ∈ Icc 0 d →
      σ.kernel (projIcc 0 d hd.le t) =
        ρ.kernel ((scaleControlTime d hd).symm (projIcc 0 d hd.le t)) := by
    have hcl := ae_horizonProbability_clamp hd hkernel
    have hc := (ae_restrict_iff' measurableSet_Ioc).mp hcl
    filter_upwards [hc, (Ioc_ae_eq_Icc : Ioc (0 : ℝ) d =ᵐ[volume] Icc 0 d)] with t h he ht
    exact h (he.mpr ht)
  have hker : ∀ᵐ t : ℝ, t ∈ Icc a (a + d) → μ t = ρ.kernel (proj (n t)) := by
    have htr := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hker₀
    filter_upwards [htr] with t ht htI
    rw [← he t htI]
    exact ht ⟨sub_nonneg.mpr htI.1, by linarith [htI.2]⟩
  refine ⟨absolutelyContinuousOnInterval_reindex hd hp, ?_, ?_, ?_, ?_⟩
  · have hd₀ := ae_reindex (a := a) hd hder
    filter_upwards [hd₀, hker] with t ht hk htI
    have hnd : HasDerivAt n d⁻¹ t := by
      simpa only [n, id_eq, one_div] using ((hasDerivAt_id t).sub_const a).div_const d
    have hh := (ht (hn t htI)).scomp t hnd
    change HasDerivAt P (d⁻¹ • (d • ∫ u,
      controlHamiltonianStateDerivative c DL DF (a + d * n t, xn (n t)) (P t) u
        ∂ρ.kernel (proj (n t)))) t at hh
    simpa only [smul_smul, inv_mul_cancel₀ hd.ne', one_smul, hn', hX t htI, ← hk htI] using hh
  · have hm₀ := ae_reindex (a := a) hd hmin
    filter_upwards [hm₀, hker] with t ht hk htI u
    have hh := ht (hn t htI) u
    change (∫ v, controlHamiltonian c L F ((a + d * n t, xn (n t)), P t) v
      ∂ρ.kernel (proj (n t))) ≤
        controlHamiltonian c L F ((a + d * n t, xn (n t)), P t) u at hh
    simpa only [hn', hX t htI, ← hk htI] using hh
  · have h₀ : n a = 0 := by simp [n]
    have h₁ : n (a + d) = 1 := by simp [n, hd.ne']
    have hg₀ := hX a (left_mem_Icc.mpr (le_add_of_nonneg_right hd.le))
    have hg₁ := hX (a + d) (right_mem_Icc.mpr (le_add_of_nonneg_right hd.le))
    rw [h₀] at hg₀
    rw [h₁] at hg₁
    dsimp only
    intro η hη
    have hh := htan η hη
    change sInf (range (controlHamiltonian c L F ((a + d * 0, xn 0), p 0))) * η.1.1 +
      p 0 η.1.2 - sInf (range (controlHamiltonian c L F ((a + d * 1, xn 1), p 1))) * η.2.1 -
        p 1 η.2.2 - c * dg η = 0 at hh
    change sInf (range (controlHamiltonian c L F ((a, X a), p (n a)))) * η.1.1 +
      p (n a) η.1.2 - sInf (range (controlHamiltonian c L F ((a + d, X (a + d)), p (n (a + d))))) *
        η.2.1 - p (n (a + d)) η.2.2 - c * dg η = 0
    simpa only [h₀, h₁, hg₀, hg₁, mul_zero, add_zero, mul_one] using hh
  · rintro ⟨hc, hzero⟩
    apply hnt
    refine ⟨hc, fun s hs ↦ ?_⟩
    have ht : a + d * s ∈ Icc a (a + d) := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg hd.le hs.1), ?_⟩
      have h := mul_le_mul_of_nonneg_left hs.2 hd.le
      linarith
    have hh : p (n (a + d * s)) = 0 := hzero _ ht
    have hnInv : n (a + d * s) = s := by dsimp [n]; field_simp; ring
    rwa [hnInv] at hh

end OptimalControl

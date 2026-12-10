/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.SignedMixtureMayerComparison
public import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory.PointwiseFirstVariation

/-!
# Actual signed control mixtures under nominal differentiability

Bounded pointwise spatial derivatives on a tube suffice for continuous signed
mixture trajectories and ordinary first variations at the reference mixture.
-/

public section

open Set Filter MeasureTheory ContinuousLinearMap DynamicalSystems
open scoped Interval Topology NNReal

namespace OptimalControl

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ}

set_option maxHeartbeats 650000 in
-- The integrability and operator bounds use finite sums of continuous linear maps.
/-- Actual signed mixtures with affine initial variation have a continuous
solution family and a nominal derivative under integrable pointwise bounds.
Only the reference state derivative along the reference arc needs a supplied
integrability proof. -/
theorem exists_signedMixture_nominalInitialFirstVariation (hab : a ≤ b) (I : Finset K)
    (J : EuclideanSpace ℝ I →L[ℝ] E)
    (γ : C(Icc a b, E)) (F : ℝ → E → E) (V : K → ℝ → E → E)
    (DF : ℝ → E → E →L[ℝ] E) (DV : K → ℝ → E → E →L[ℝ] E)
    (hsol : IsCaratheodorySolutionOn (fun s ↦ γ (projIcc a b hab s)) F a
      (γ ⟨a, left_mem_Icc.mpr hab⟩) (Icc a b))
    (hF : ∀ w : C(Icc a b, E),
      IntervalIntegrable (fun s ↦ F s (w (projIcc a b hab s))) volume a b)
    (hV : ∀ (i : I) (w : C(Icc a b, E)),
      IntervalIntegrable (fun s ↦ V i s (w (projIcc a b hab s))) volume a b)
    (hDF : IntervalIntegrable (fun s ↦ DF s (γ (projIcc a b hab s))) volume a b)
    (r : ℝ) (hr : 0 < r) (B : ℝ → ℝ) (hB : IntervalIntegrable B volume a b)
    (hder : ∀ᵐ s ∂volume.restrict (Ioc a b),
      let W := Metric.ball (γ (projIcc a b hab s)) r
      (∀ x ∈ W, HasFDerivAt (F s) (DF s x) x ∧ ‖DF s x‖ ≤ B s) ∧
      ∀ i : I, ∀ x ∈ W, HasFDerivAt (V i s) (DV i s x) x ∧ ‖DV i s x‖ ≤ B s ∧ ‖V i s x‖ ≤ B s) :
    let x₀ := γ ⟨a, left_mem_Icc.mpr hab⟩
    ∃ (solve : EuclideanSpace ℝ I → C(Icc a b, E))
      (Dsolve : EuclideanSpace ℝ I →L[ℝ] C(Icc a b, E)),
      solve 0 = γ ∧ HasFDerivAt solve Dsolve 0 ∧
      (∃ ρ > 0, ContinuousOn solve (Metric.ball 0 ρ)) ∧
      (∀ᶠ θ in 𝓝 0, IsCaratheodorySolutionOn (fun t ↦ solve θ (projIcc a b hab t))
        (fun s x ↦ signedMixtureDynamics I F V s (θ, x)) a (x₀ + J θ) (Icc a b)) ∧
      ∀ (η : EuclideanSpace ℝ I) (t : Icc a b),
        Dsolve η t = J η + ∫ s in a..(t : ℝ), DF s (γ (projIcc a b hab s))
          (Dsolve η (projIcc a b hab s)) +
          ∑ i : I, EuclideanSpace.proj i η • V i s (γ (projIcc a b hab s)) := by
  classical
  intro x₀
  let Z := EuclideanSpace ℝ I
  let p₁ : Z × E →L[ℝ] Z := fst ℝ Z E
  let p₂ : Z × E →L[ℝ] E := snd ℝ Z E
  let π (i : I) : Z →L[ℝ] ℝ := EuclideanSpace.proj i
  let proj := projIcc a b hab
  let f := signedMixtureDynamics I F V
  let A (s : ℝ) := signedMixtureDerivative I V DF DV s (0, γ (proj s))
  let c : ℝ := ‖p₂‖ + ∑ i : I, (‖π i‖ * r * ‖p₂‖ + ‖(π i).comp p₁‖)
  have hc : 0 ≤ c := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦
    add_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hr.le) (norm_nonneg _)) (norm_nonneg _))
  have hfi (q : C(Icc a b, Z × E)) :
      IntervalIntegrable (fun s ↦ f s (q (proj s))) volume a b := by
    let q₂ : C(Icc a b, E) := ⟨fun t ↦ (q t).2, continuous_snd.comp q.continuous⟩
    have hs (i : I) : IntervalIntegrable
        (fun s ↦ π i (q (proj s)).1 • V i s (q₂ (proj s))) volume a b :=
      (hV i q₂).continuousOn_smul ((π i).continuous.comp
        (continuous_fst.comp (q.continuous.comp continuous_projIcc))).continuousOn
    have hsum := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) Finset.univ
      (f := fun (i : I) s ↦ π i (q (proj s)).1 • V i s (q₂ (proj s))) (fun i _ ↦ hs i)
    have he := (hF q₂).add hsum
    simpa only [f, signedMixtureDynamics, Finset.sum_apply, π, q₂, ContinuousMap.coe_mk] using he
  have hAi : IntervalIntegrable A volume a b := by
    let comp : (E →L[ℝ] E) →L[ℝ] (Z × E →L[ℝ] E) := (compL ℝ (Z × E) E E).flip p₂
    have hbase := intervalIntegrable_iff.2 (comp.integrable_comp hDF.def')
    have hs (i : I) : IntervalIntegrable
        (fun s ↦ ((π i).comp p₁).smulRight (V i s (γ (proj s)))) volume a b :=
      intervalIntegrable_iff.2
        ((smulRightL ℝ (Z × E) E ((π i).comp p₁)).integrable_comp (hV i γ).def')
    have hsum := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) Finset.univ
      (f := fun (i : I) s ↦ ((π i).comp p₁).smulRight (V i s (γ (proj s)))) (fun i _ ↦ hs i)
    have hh := hbase.add hsum
    convert hh using 1
    ext1 s
    simp only [A, signedMixtureDerivative, map_zero, zero_smul, zero_add, Finset.sum_apply]
    rfl
  have hlocal : ∀ᵐ s ∂volume.restrict (Ioc a b),
      ∀ p ∈ Metric.ball ((0 : Z), γ (proj s)) r,
        HasFDerivAt (f s) (signedMixtureDerivative I V DF DV s p) p ∧
        ‖signedMixtureDerivative I V DF DV s p‖ ≤ c * ‖B s‖ := by
    filter_upwards [hder] with s hs
    let x₀ := γ (proj s)
    let W := Metric.ball x₀ r
    let N := Metric.ball ((0 : Z), x₀) r
    have hdist {p : Z × E} (hp : p ∈ N) : max (dist p.1 0) (dist p.2 x₀) < r := by
      change dist p ((0 : Z), x₀) < r at hp
      rwa [Prod.dist_eq] at hp
    have hmem {p : Z × E} (hp : p ∈ N) : p.2 ∈ W := (max_lt_iff.mp (hdist hp)).2
    have hθ {p : Z × E} (hp : p ∈ N) : ‖p.1‖ ≤ r :=
      le_of_lt (by simpa only [dist_zero_right] using (max_lt_iff.mp (hdist hp)).1)
    intro p hp
    constructor
    · have hi (i : I) : HasFDerivAt (fun q : Z × E ↦ π i q.1 • V i s q.2)
          (π i p.1 • (DV i s p.2).comp p₂ + ((π i).comp p₁).smulRight (V i s p.2)) p :=
        ((π i).hasFDerivAt.comp p p₁.hasFDerivAt).smul
          (((hs.2 i p.2 (hmem hp)).1).comp p p₂.hasFDerivAt)
      simp only [f, signedMixtureDerivative]
      exact ((hs.1 p.2 (hmem hp)).1.comp p p₂.hasFDerivAt).add
        (HasFDerivAt.fun_sum fun i _ ↦ hi i)
    · have hmain : ‖(DF s p.2).comp p₂‖ ≤ ‖p₂‖ * B s := by
        calc
          _ ≤ ‖DF s p.2‖ * ‖p₂‖ := opNorm_comp_le _ _
          _ ≤ B s * ‖p₂‖ := mul_le_mul_of_nonneg_right (hs.1 p.2 (hmem hp)).2 (norm_nonneg _)
          _ = _ := mul_comm _ _
      have hterm (i : I) : ‖π i p.1 • (DV i s p.2).comp p₂ +
          ((π i).comp p₁).smulRight (V i s p.2)‖ ≤
          (‖π i‖ * r * ‖p₂‖ + ‖(π i).comp p₁‖) * B s := by
        have hπ := (π i).le_opNorm p.1
        have hp' := hs.2 i p.2 (hmem hp)
        have h₁ : ‖π i p.1‖ ≤ ‖π i‖ * r :=
          hπ.trans (mul_le_mul_of_nonneg_left (hθ hp) (norm_nonneg _))
        have h₂ : ‖(DV i s p.2).comp p₂‖ ≤ B s * ‖p₂‖ :=
          (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hp'.2.1 (norm_nonneg _))
        calc
          _ ≤ ‖π i p.1 • (DV i s p.2).comp p₂‖ +
                ‖((π i).comp p₁).smulRight (V i s p.2)‖ := norm_add_le _ _
          _ = ‖π i p.1‖ * ‖(DV i s p.2).comp p₂‖ +
                ‖(π i).comp p₁‖ * ‖V i s p.2‖ := by rw [norm_smul, norm_smulRight_apply]
          _ ≤ (‖π i‖ * r) * (B s * ‖p₂‖) + ‖(π i).comp p₁‖ * B s :=
            add_le_add (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hr.le))
              (mul_le_mul_of_nonneg_left hp'.2.2 (norm_nonneg _))
          _ = _ := by ring
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self (B s)) hc)
      change ‖(DF s p.2).comp p₂ + ∑ i : I, _‖ ≤ c * B s
      calc
        _ ≤ ‖(DF s p.2).comp p₂‖ + ∑ i : I, _ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
        _ ≤ ‖p₂‖ * B s + ∑ i : I, (‖π i‖ * r * ‖p₂‖ + ‖(π i).comp p₁‖) * B s :=
          add_le_add hmain (Finset.sum_le_sum fun i _ ↦ hterm i)
        _ = _ := by dsimp only [c]; rw [add_mul, Finset.sum_mul]
  have hnom : ∀ᵐ s ∂volume.restrict (Ioc a b), HasFDerivAt (f s) (A s) (0, γ (proj s)) :=
    hlocal.mono fun s hs ↦ (hs _ (Metric.mem_ball_self hr)).1
  have hLip : ∀ᵐ s ∂volume.restrict (Ioc a b),
      ∀ p ∈ Metric.ball ((0 : Z), γ (proj s)) r,
        ∀ q ∈ Metric.ball ((0 : Z), γ (proj s)) r,
          ‖f s p - f s q‖ ≤ (c * ‖B s‖) * ‖p - q‖ := by
    filter_upwards [hlocal] with s hs
    let N := Metric.ball ((0 : Z), γ (proj s)) r
    let L : ℝ≥0 := Real.nnabs (c * ‖B s‖)
    have hL : (L : ℝ) = c * ‖B s‖ := by
      rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg hc (norm_nonneg _))]
    have hLip : LipschitzOnWith L (f s) N := by
      apply (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
        (fun x hx ↦ (hs x hx).1.hasFDerivWithinAt)
      intro x hx
      rw [← NNReal.coe_le_coe, coe_nnnorm, hL]
      exact (hs x hx).2
    intro p hp q hq
    simpa only [dist_eq_norm, hL] using hLip.dist_le_mul p hp q hq
  let initial (θ : Z) := x₀ + J θ
  have hInit : HasFDerivAt initial J 0 := J.hasFDerivAt.const_add x₀
  have hInitc : Continuous initial := continuous_const.add J.continuous
  have hRef : IsCaratheodorySolutionOn (fun t ↦ γ (proj t))
      (fun s x ↦ f s (0, x)) a (initial 0) (Icc a b) := by
    intro t ht
    have he (s : ℝ) : f s (0, γ (proj s)) = F s (γ (proj s)) := by simp [f, signedMixtureDynamics]
    change γ (proj t) = initial 0 + ∫ s in a..t, f s (0, γ (proj s))
    simpa only [initial, map_zero, add_zero, he] using hsol t ht
  obtain ⟨solve, Dsolve, hbase, hdiff, hcont, hactual, hlin⟩ :=
    exists_caratheodorySolution_pointwiseFirstVariation_of_localLip hab f hfi 0 γ A hAi
      initial J hInit ⟨1, zero_lt_one, hInitc.continuousOn⟩ hRef hnom (hB.norm.const_mul c)
      (fun s ↦ mul_nonneg hc (norm_nonneg _)) hr hLip
  refine ⟨solve, Dsolve, hbase, hdiff, hcont, hactual, fun η t ↦ ?_⟩
  rw [hlin η t]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp [A, signedMixtureDerivative, proj]

end OptimalControl

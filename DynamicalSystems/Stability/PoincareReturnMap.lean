/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Stability.PeriodicLinearStability
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.LinearAlgebra.Charpoly.Basic
import DynamicalSystems.Linear.Stabilization

/-!
# Poincaré return maps and transverse contraction

The equation for a crossing of an affine section is solved by the implicit
function theorem. The return-time derivative removes the component along the
orbit velocity, leaving the monodromy projected to the tangent of the section.
A strict transverse spectral bound gives a local contracting iterate.
-/

@[expose] public noncomputable section

open Filter Set Function
open scoped Topology ContDiff NNReal

namespace Poincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Projection to the tangent of the section, along the normalized orbit velocity. -/
def sectionProjection (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 1) : E →L[ℝ] ℓ.ker :=
  (ContinuousLinearMap.id ℝ E - ℓ.smulRight v).codRestrict ℓ.ker fun x ↦ by
    change ℓ (x - ℓ x • v) = 0
    simp [hv]

@[simp]
theorem sectionProjection_coe (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 1) (x : E) :
    ↑(sectionProjection ℓ v hv x) = x - ℓ x • v := rfl

@[simp]
theorem sectionProjection_velocity (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 1) :
    sectionProjection ℓ v hv v = 0 := by
  apply Subtype.ext
  simp [hv]

/-- The state derivative over one period projected along the orbit to the section. -/
def transverseOperator (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 1) (M : E →L[ℝ] E) :
    ℓ.ker →L[ℝ] ℓ.ker := (sectionProjection ℓ v hv).comp (M.comp ℓ.ker.subtypeL)

private def sectionCoordinates (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 1) :
    E ≃ₗ[ℝ] ℝ × ℓ.ker where
  toFun x := (ℓ x, sectionProjection ℓ v hv x)
  invFun p := p.1 • v + (p.2 : E)
  left_inv x := by
    change ℓ x • v + (sectionProjection ℓ v hv x : E) = x
    rw [sectionProjection_coe]
    abel
  right_inv := by
    rintro ⟨r, z⟩
    have hz : ℓ z = 0 := z.property
    have he : ℓ (r • v + z) = r := by simp [hv, hz]
    apply Prod.ext he
    apply Subtype.ext
    change (sectionProjection ℓ v hv (r • v + z) : E) = (z : E)
    rw [sectionProjection_coe, he]
    abel
  map_add' x y := by simp
  map_smul' r x := by simp

private theorem charpoly_real_identity : LinearMap.charpoly (1 : ℝ →ₗ[ℝ] ℝ) =
    Polynomial.X - 1 := by rw [LinearMap.charpoly_one, Module.finrank_self, pow_one]

/-- The neutral velocity contributes one factor `X - 1`; the remaining factors
are exactly the characteristic polynomial of the projected operator on the section. -/
theorem charpoly_eq_neutral_mul_transverse [FiniteDimensional ℝ E]
    (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 1) (M : E →L[ℝ] E) (hM : M v = v) :
    M.toLinearMap.charpoly =
      (Polynomial.X - 1) * (transverseOperator ℓ v hv M).toLinearMap.charpoly := by
  let e := sectionCoordinates ℓ v hv
  let D := (transverseOperator ℓ v hv M).toLinearMap
  let k := (ℓ.comp (M.comp ℓ.ker.subtypeL)).toLinearMap
  have he : e.conj M.toLinearMap =
      LinearMap.prod ((1 : ℝ →ₗ[ℝ] ℝ).comp (LinearMap.fst ℝ ℝ ℓ.ker) +
        k.comp (LinearMap.snd ℝ ℝ ℓ.ker)) (D.comp (LinearMap.snd ℝ ℝ ℓ.ker)) := by
    apply LinearMap.ext
    rintro ⟨r, z⟩
    change (ℓ (M (r • v + z)), sectionProjection ℓ v hv (M (r • v + z))) = (r + ℓ (M z), D z)
    simp [map_add, map_smul, hM, hv, D, transverseOperator]
  rw [← LinearEquiv.charpoly_conj e M.toLinearMap, he,
    LinearMap.charpoly_prodMap_of_lower_zero, charpoly_real_identity]

/-- The normalized velocity and spatial derivative determine the joint derivative
of a smooth flow at its crossing point. -/
theorem hasStrictFDerivAt_flow_joint (Φ : Flow ℝ E) {x : E} {T : ℝ} {M : E →L[ℝ] E} {v : E}
    (hc : ContDiffAt ℝ 1 (fun p : E × ℝ ↦ Φ p.2 p.1) (x, T))
    (hy : HasFDerivAt (Φ T) M x) (ht : HasDerivAt (fun t ↦ Φ t x) v T) :
    HasStrictFDerivAt (fun p : E × ℝ ↦ Φ p.2 p.1)
      (M.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight v)
      (x, T) := by
  let F : E × ℝ → E := fun p ↦ Φ p.2 p.1
  let A := fderiv ℝ F (x, T)
  have hA : HasStrictFDerivAt F A (x, T) := hc.hasStrictFDerivAt one_ne_zero
  have hyA : A.comp (ContinuousLinearMap.inl ℝ E ℝ) = M := by
    have h₁ : HasFDerivAt (fun y ↦ (y, T)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
      simpa only [ContinuousLinearMap.inl, id_eq] using
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const T x)
    have hcomp : HasFDerivAt (Φ T) (A.comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
      by simpa only [F, Function.comp_def] using hA.hasFDerivAt.comp x h₁
    exact hcomp.unique hy
  have htA : ∀ s : ℝ, A (0, s) = s • v := by
    have h₂ : HasFDerivAt (fun t ↦ (x, t)) (ContinuousLinearMap.inr ℝ E ℝ) T := by
      simpa only [ContinuousLinearMap.inr, id_eq] using
        (hasFDerivAt_const x T).prodMk (hasFDerivAt_id T)
    have hcomp : HasFDerivAt (Φ · x) (A.comp (ContinuousLinearMap.inr ℝ E ℝ)) T :=
      by simpa only [F, Function.comp_def] using hA.hasFDerivAt.comp T h₂
    have he := hcomp.unique ht.hasFDerivAt
    intro s
    exact congrArg (fun L : ℝ →L[ℝ] E ↦ L s) he
  apply hA.congr_fderiv
  apply ContinuousLinearMap.ext
  rintro ⟨y, s⟩
  have hsplit : A (y, s) = A (y, 0) + A (0, s) := by
    rw [← map_add]
    simp
  rw [hsplit, htA]
  have he := congrArg (fun L : E →L[ℝ] E ↦ L y) hyA
  simpa using he

variable [CompleteSpace E]

/-- Build the actual crossing time and the fixed-point return map on an affine section.
The spatial derivative `M` over the period enters only through its projection along
`v`, because the derivative of the crossing time accounts for motion in direction `v`. -/
theorem exists_affine_return_map (Φ : Flow ℝ E) (x : E) (T : ℝ) (M : E →L[ℝ] E)
    (ℓ : E →L[ℝ] ℝ) (v : E) (hℓ : ℓ v = 1) (hx : Φ T x = x)
    (hΦ : HasStrictFDerivAt (fun p : E × ℝ ↦ Φ p.2 p.1)
      (M.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight v)
      (x, T)) :
    ∃ (τ : E → ℝ) (P : ℓ.ker → ℓ.ker), τ x = T ∧
      HasStrictFDerivAt τ (-(ℓ.comp M)) x ∧
      (∀ᶠ y in 𝓝 x, ℓ (Φ (τ y) y - x) = 0) ∧
      P 0 = 0 ∧ HasStrictFDerivAt P (transverseOperator ℓ v hℓ M) 0 ∧
      ∀ᶠ z : ℓ.ker in 𝓝 (0 : ℓ.ker),
        Φ (τ (x + (z : E))) (x + (z : E)) = x + (P z : E) := by
  let F : E × ℝ → E := fun p ↦ Φ p.2 p.1
  let D := M.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight v
  let g : E × ℝ → ℝ := fun p ↦ ℓ (F p - x)
  let A := ℓ.comp D
  have hg : HasStrictFDerivAt g A (x, T) :=
    (ℓ.hasStrictFDerivAt.comp (x, T) (hΦ.sub (hasStrictFDerivAt_const _ _))).congr_fderiv
      (by simp [A, D])
  have hg₀ : g (x, T) = 0 := by simp [g, F, hx]
  have hright : A.comp (ContinuousLinearMap.inr ℝ E ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro s
    simp [A, D, hℓ]
  have hleft : A.comp (ContinuousLinearMap.inl ℝ E ℝ) = ℓ.comp M := by
    ext y
    simp [A, D]
  have hinv : (A.comp (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible := by
    rw [hright]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  let τ := hg.implicitFunctionOfProdDomain hinv
  have hτ₀ : τ x = T := by
    exact (hg.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  have hτD : HasStrictFDerivAt τ (-(ℓ.comp M)) x := by
    have ht := hg.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
    simpa only [hright, hleft, ContinuousLinearMap.inverse_id,
      ContinuousLinearMap.id_comp] using ht
  have hτhit : ∀ᶠ y in 𝓝 x, ℓ (Φ (τ y) y - x) = 0 := by
    have ht := hg.eventually_apply_implicitFunctionOfProdDomain hinv
    rw [hg₀] at ht
    exact ht
  let h : ℓ.ker → E := fun z ↦ x + (z : E)
  let P (z : ℓ.ker) := sectionProjection ℓ v hℓ (Φ (τ (h z)) (h z) - x)
  have hh : HasStrictFDerivAt h ℓ.ker.subtypeL 0 :=
    ℓ.ker.subtypeL.hasStrictFDerivAt.const_add x
  have hh₀ : h 0 = x := by simp [h]
  have hτh : HasStrictFDerivAt (τ ∘ h) ((-(ℓ.comp M)).comp ℓ.ker.subtypeL) 0 :=
    (show HasStrictFDerivAt τ (-(ℓ.comp M)) (h 0) by simpa only [hh₀] using hτD).comp 0 hh
  let J := ℓ.ker.subtypeL.prod ((-(ℓ.comp M)).comp ℓ.ker.subtypeL)
  have hJ : HasStrictFDerivAt (fun z ↦ (h z, τ (h z))) J 0 := hh.prodMk hτh
  have hF : HasStrictFDerivAt F D (h 0, τ (h 0)) := by simpa only [hh₀, hτ₀] using hΦ
  have hFD : HasStrictFDerivAt (fun z ↦ Φ (τ (h z)) (h z) - x) (D.comp J) 0 :=
    (hF.comp 0 hJ).sub_const x
  have hPD : HasStrictFDerivAt P (transverseOperator ℓ v hℓ M) 0 := by
    apply ((sectionProjection ℓ v hℓ).hasStrictFDerivAt.comp 0 hFD).congr_fderiv
    ext z
    simp [J, D, transverseOperator]
  refine ⟨τ, P, hτ₀, hτD, hτhit, by simp [P, hh₀, hτ₀, hx], hPD, ?_⟩
  have hto : Tendsto h (𝓝 0) (𝓝 x) := by simpa only [hh₀] using hh.continuousAt.tendsto
  filter_upwards [hto.eventually hτhit] with z hz
  change Φ (τ (h z)) (h z) = x +
    (sectionProjection ℓ v hℓ (Φ (τ (h z)) (h z) - x) : E)
  rw [sectionProjection_coe, hz, zero_smul, sub_zero]
  abel

section Contraction

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Power decay of the linearization gives an actual contracting iterate on
an arbitrarily small neighborhood of a nonlinear fixed point. -/
theorem exists_contracting_iterate {P : H → H} {D : H →L[ℝ] H}
    (h₀ : P 0 = 0) (hPD : HasStrictFDerivAt P D 0)
    (hpow : Tendsto (fun n : ℕ ↦ D ^ n) atTop (𝓝 0))
    {U : Set H} (hU : U ∈ 𝓝 (0 : H)) :
    ∃ (n : ℕ) (r : ℝ) (c : ℝ≥0), 0 < n ∧ 0 < r ∧ c < 1 ∧ Metric.ball 0 r ⊆ U ∧
      MapsTo P^[n] (Metric.ball 0 r) (Metric.ball 0 r) ∧
      LipschitzOnWith c P^[n] (Metric.ball 0 r) ∧
      ∀ y ∈ Metric.ball 0 r, ∀ k : ℕ, ‖(P^[n])^[k] y‖ ≤ (c : ℝ) ^ k * ‖y‖ := by
  have hnorm : Tendsto (fun n : ℕ ↦ ‖D ^ n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using
      (continuous_norm.tendsto (0 : H →L[ℝ] H)).comp hpow
  obtain ⟨n, hn, hDn⟩ := (eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_order.1 hnorm).2 (1 : ℝ) zero_lt_one) |>.exists
  have hn₀ : 0 < n := hn
  have hDnn : ‖D ^ n‖₊ < 1 := hDn
  obtain ⟨c, hcD, hc⟩ := exists_between hDnn
  obtain ⟨s, hs, hlip⟩ :=
    (hPD.iterate h₀ n).exists_lipschitzOnWith_of_nnnorm_lt c hcD
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hs)
  have hballs : Metric.ball (0 : H) r ⊆ s := fun _ hz ↦ (hball hz).2
  have hzero : (P^[n]) 0 = 0 := Function.iterate_fixed h₀ n
  have hnormP (y : H) (hy : y ∈ Metric.ball (0 : H) r) :
      ‖(P^[n]) y‖ ≤ c * ‖y‖ := by
    have h := (lipschitzOnWith_iff_norm_sub_le.mp hlip) (hballs hy)
      (hballs (Metric.mem_ball_self hr))
    simpa only [hzero, sub_zero] using h
  have hmaps : MapsTo P^[n] (Metric.ball 0 r) (Metric.ball 0 r) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    exact ((hnormP y (by simpa only [Metric.mem_ball, dist_zero_right] using hy)).trans
      (mul_le_of_le_one_left (norm_nonneg y) hc.le)).trans_lt hy
  refine ⟨n, r, c, hn₀, hr, hc, fun y hy ↦ (hball hy).1, hmaps, hlip.mono hballs, ?_⟩
  intro y hy k
  induction k with
  | zero => simp
  | succ k ih =>
    have hyk : (P^[n])^[k] y ∈ Metric.ball (0 : H) r := (hmaps.iterate k) hy
    rw [Function.iterate_succ_apply', pow_succ']
    exact (hnormP _ hyk).trans (by rw [mul_assoc]; gcongr)

end Contraction

end Poincare

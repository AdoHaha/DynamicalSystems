/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.CAREExistence
public import DynamicalSystems.OptimalControl.DiscreteRiccatiDetectability

/-!
# Stabilizing continuous Riccati solutions for a detectable state cost

With a semidefinite state cost, a bad closed-loop mode in the Lyapunov equation
would have zero state cost and zero control effort. That mode would also be an
undetected open-loop mode. This gives the stability certificate for the Kleinman
policy improvements and for their limit.
-/

@[expose] public section

open Matrix DiscreteLQR
open scoped Matrix MatrixOrder ComplexOrder TensorProduct

namespace ContinuousRiccati

variable {n m : ℕ}

private theorem complexify_add {i j : Type*} (A B : Matrix i j ℝ) :
    complexify (A + B) = complexify A + complexify B :=
  Matrix.map_add _ (map_add (algebraMap ℝ ℂ)) _ _

private theorem complexify_sub {i j : Type*} (A B : Matrix i j ℝ) :
    complexify (A - B) = complexify A - complexify B :=
  Matrix.map_sub _ (map_sub (algebraMap ℝ ℂ)) _ _

private theorem complexify_mul {i j k : Type*} [Fintype j]
    (A : Matrix i j ℝ) (B : Matrix j k ℝ) : complexify (A * B) = complexify A * complexify B :=
  Matrix.map_mul (f := algebraMap ℝ ℂ)

private theorem complexify_neg {i j : Type*} (A : Matrix i j ℝ) :
    complexify (-A) = -complexify A := Matrix.map_neg _ (map_neg (algebraMap ℝ ℂ)) _

/-- The state weighting detects all open-loop modes in the closed right half-plane. -/
def IsStateCostDetectable (A Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (z : ℂ) (v : Fin n → ℂ), 0 ≤ z.re →
    complexify A *ᵥ v = z • v → complexify Q *ᵥ v = 0 → v = 0

/-- The matrix mode condition is the existing output-injection detectability condition
with readout `Q`. For a semidefinite weight, the kernel of this readout is the
zero-cost subspace. -/
theorem isStateCostDetectable_iff {A Q : Matrix (Fin n) (Fin n) ℝ} :
    IsStateCostDetectable A Q ↔ (Matrix.toLin' Q).IsDetectable (Matrix.toLin' A) := by
  let b := Pi.basisFun ℝ (Fin n)
  let e := (b.baseChange ℂ).equivFun
  have hcoords (M : Matrix (Fin n) (Fin n) ℝ) (x : ℂ ⊗[ℝ] (Fin n → ℝ)) :
      e ((Matrix.toLin' M).baseChange ℂ x) = complexify M *ᵥ e x := by
    have h := LinearMap.congr_fun (LinearMap.baseChange_repr_comp_gen b (Matrix.toLin' M)) x
    simpa [e, b, complexify, Matrix.toLin'_apply] using h
  constructor
  · intro h
    apply LinearMap.isDetectable_of_unobservableEigenvalues_hurwitz
    rintro z ⟨x, hx, hAx, hQx⟩
    by_contra! hz
    have hzero := h z (e x) hz (by rw [← hcoords A, hAx, map_smul])
      (by rw [← hcoords Q, hQx, map_zero])
    exact hx (e.map_eq_zero_iff.mp hzero)
  · intro h z v hz hAv hQv
    by_contra hv
    let x := e.symm v
    have hex : e x = v := e.apply_symm_apply v
    have hxo : LinearMap.IsUnobservableEigenvalue (Matrix.toLin' Q) (Matrix.toLin' A) z := by
      refine ⟨x, ?_, e.injective ?_, e.injective ?_⟩
      · intro hx
        rw [← hex, hx, map_zero] at hv
        exact hv rfl
      · rw [hcoords A, map_smul, hex, hAv]
      · rw [hcoords Q, map_zero, hex, hQv]
    exact not_lt_of_ge hz
      (LinearMap.isDetectable_converse_of_unobservableEigenvalue _ _ h hxo)

/-- Semidefinite storage and a detectable state cost force the plant with feedback
`K` to be Hurwitz. A further semidefinite dissipation term is allowed, as in the
policy-improvement gap. -/
theorem isHurwitz_of_detectable_lyapunov
    {A Q P W : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) (hW : W.PosSemidef)
    (hdet : IsStateCostDetectable A Q)
    (he : (A - B * K)ᵀ * P + P * (A - B * K) = -(policyCost Q R K + W)) :
    (A - B * K).IsHurwitz := by
  intro z hz
  let D := A - B * K
  let Dc := complexify D
  let Pc := complexify P
  let Qc := complexify Q
  let Rc := complexify R
  let Kc := complexify K
  let Wc := complexify W
  have hroot : ((Matrix.toLin' Dc).charpoly).IsRoot z := by
    change ((Matrix.toLin' Dc).charpoly).eval z = 0
    rw [Matrix.charpoly_toLin', show Dc = complexify D from rfl, Matrix.charpoly_map,
      ← Matrix.charpoly_toLin']
    exact hz
  have hEigen : Module.End.HasEigenvalue (Matrix.toLin' Dc) z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hroot
  obtain ⟨v, hv⟩ := hEigen.exists_hasEigenvector
  have heig : Dc *ᵥ v = z • v := by simpa using hv.apply_eq_smul
  have hPc := complexify_posSemidef hP
  have hQc := complexify_posSemidef hQ
  have hRc := complexify_posDef hR
  have hWc := complexify_posSemidef hW
  have hec : Dcᴴ * Pc + Pc * Dc = -(Qc + Kcᴴ * Rc * Kc + Wc) := by
    change Dᵀ * P + P * D = -(Q + Kᵀ * R * K + W) at he
    have h := congrArg (fun M ↦ complexify M) he
    simpa only [Dc, Pc, Qc, Rc, Kc, Wc, complexify_add, complexify_mul,
      complexify_neg, complexify_transpose] using h
  let qP := star v ⬝ᵥ Pc *ᵥ v
  let qQ := star v ⬝ᵥ Qc *ᵥ v
  let qR := star (Kc *ᵥ v) ⬝ᵥ Rc *ᵥ (Kc *ᵥ v)
  let qW := star v ⬝ᵥ Wc *ᵥ v
  have hquad₁ : ∀ F : Matrix (Fin n) (Fin n) ℂ,
      star v ⬝ᵥ (Fᴴ * Pc) *ᵥ v = star (F *ᵥ v) ⬝ᵥ Pc *ᵥ v := by
    intro F
    rw [← mulVec_mulVec, dotProduct_mulVec (star v) Fᴴ, ← star_mulVec]
  have hquad₂ : star v ⬝ᵥ (Kcᴴ * Rc * Kc) *ᵥ v = qR := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star v) Kcᴴ, ← star_mulVec]
  have hquad : (star z) * qP + z * qP = -(qQ + qR + qW) := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ star v ⬝ᵥ M *ᵥ v) hec
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_neg,
      hquad₁, hquad₂] at h
    rw [← mulVec_mulVec, heig, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul] at h
    exact h
  have hPr := Complex.nonneg_iff.mp (hPc.dotProduct_mulVec_nonneg v)
  have hQr := Complex.nonneg_iff.mp (hQc.dotProduct_mulVec_nonneg v)
  have hRr := Complex.nonneg_iff.mp (hRc.posSemidef.dotProduct_mulVec_nonneg (Kc *ᵥ v))
  have hWr := Complex.nonneg_iff.mp (hWc.dotProduct_mulVec_nonneg v)
  have hre : 2 * z.re * qP.re = -(qQ.re + qR.re + qW.re) := by
    have h := congrArg Complex.re hquad
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.mul_re, Complex.neg_re] at h
    linarith
  by_contra! hzn
  have hl : 0 ≤ 2 * z.re * qP.re := mul_nonneg (by positivity) hPr.1
  have hq : qQ.re = 0 := by linarith [hQr.1, hRr.1, hWr.1]
  have hr : qR.re = 0 := by linarith [hQr.1, hRr.1, hWr.1]
  have hQzero : Qc *ᵥ v = 0 := hQc.dotProduct_mulVec_zero_iff.mp
    (Complex.ext hq hQr.2.symm)
  have hKzero : Kc *ᵥ v = 0 := by
    by_contra hne
    exact not_lt_of_ge (le_of_eq (Complex.ext hr hRr.2.symm))
      (hRc.dotProduct_mulVec_pos hne)
  have hAeig : complexify A *ᵥ v = z • v := by
    simpa only [Dc, D, complexify_sub, complexify_mul, sub_mulVec, ← mulVec_mulVec,
      show complexify K *ᵥ v = 0 from hKzero, mulVec_zero, sub_zero] using heig
  exact hv.2 (hdet z v hzn hAeig hQzero)

/-- A Hurwitz matrix has a positive semidefinite Lyapunov solution for any
positive semidefinite forcing. Subtract the strict solutions for `S + I` and `I`. -/
theorem exists_psd_lyapunov_solution {D S : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsHurwitz) (hS : S.PosSemidef) :
    ∃ P, P.PosSemidef ∧ Dᵀ * P + P * D = -S := by
  obtain ⟨P₁, hP₁, he₁⟩ := matrix_lyapunov_equation_solution D (S + 1) hD
    (by simpa only [add_comm S 1] using Matrix.PosDef.one.add_posSemidef hS)
  obtain ⟨P₂, hP₂, he₂⟩ := matrix_lyapunov_equation_solution D 1 hD Matrix.PosDef.one
  have he : Dᵀ * (P₁ - P₂) + (P₁ - P₂) * D = -S := by
    calc Dᵀ * (P₁ - P₂) + (P₁ - P₂) * D
      _ = (Dᵀ * P₁ + P₁ * D) - (Dᵀ * P₂ + P₂ * D) := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        abel
      _ = -S := by rw [he₁, he₂]; abel
  exact ⟨_, posSemidef_of_lyapunov_of_isHurwitz hD
    (hP₁.isHermitian.sub hP₂.isHermitian) hS he, he⟩

section Iteration

variable {A Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {R : Matrix (Fin m) (Fin m) ℝ}

private theorem policyCost_posSemidef (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (K : Matrix (Fin m) (Fin n) ℝ) : (policyCost Q R K).PosSemidef := by
  exact hQ.add (by simpa using hR.conjTranspose_mul_mul_same K)

variable [Invertible R]

private theorem exists_improved_psd_policy_evaluation
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hdet : IsStateCostDetectable A Q)
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hEval : IsPolicyEvaluation A B Q R K P) :
    let G := continuousLQRGain B R P
    ∃ U, U.PosSemidef ∧ U ≤ P ∧ IsPolicyEvaluation A B Q R G U := by
  let G := continuousLQRGain B R P
  let D := A - B * G
  let W := (K - G)ᵀ * R * (K - G)
  have hW : W.PosSemidef := by
    simpa [W] using hR.posSemidef.conjTranspose_mul_mul_same (K - G)
  have he : Dᵀ * P + P * D = -(policyCost Q R G + W) :=
    policy_improvement_identity (by simpa using hP.isHermitian.eq)
      (by simpa using hR.isHermitian.eq) hEval
  have hD := isHurwitz_of_detectable_lyapunov hP hQ hR hW hdet he
  obtain ⟨U, hU, hUeq⟩ := exists_psd_lyapunov_solution hD
    (policyCost_posSemidef hQ hR.posSemidef G)
  have hdiff : Dᵀ * (P - U) + (P - U) * D = -W := by
    calc Dᵀ * (P - U) + (P - U) * D
      _ = (Dᵀ * P + P * D) - (Dᵀ * U + U * D) := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        abel
      _ = -W := by rw [he, hUeq]; abel
  exact ⟨U, hU, Matrix.le_iff.mpr (posSemidef_of_lyapunov_of_isHurwitz hD
    (hP.isHermitian.sub hU.isHermitian) hW hdiff), hUeq⟩

/-- Hurwitz feedback and detectability give a stabilizing continuous Riccati solution
with positive semidefinite state cost. The limit comes from decreasing Kleinman
policy evaluations. -/
theorem exists_stabilizing_care_of_detectable_feedback
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hdet : IsStateCostDetectable A Q)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (hK₀ : (A - B * K₀).IsHurwitz) :
    ∃ P, P.PosSemidef ∧ care A B Q R P ∧ (A - B * continuousLQRGain B R P).IsHurwitz := by
  obtain ⟨P₀, hP₀, hEval₀⟩ := exists_psd_lyapunov_solution hK₀
    (policyCost_posSemidef hQ hR.posSemidef K₀)
  obtain ⟨P, hP, hEval⟩ := exists_limit_policy_evaluation hP₀ hEval₀
    (fun hP hEval ↦ exists_improved_psd_policy_evaluation hQ hR hdet hP hEval)
  have hclosed : (A - B * continuousLQRGain B R P).IsHurwitz :=
    isHurwitz_of_detectable_lyapunov (W := 0) hP hQ hR Matrix.PosSemidef.zero hdet
      (by simpa only [add_zero, IsPolicyEvaluation] using hEval)
  exact ⟨P, hP, care_of_policy_evaluation hP.isHermitian hR.isHermitian hEval, hclosed⟩

omit [Invertible R] in
/-- Stabilizability and detectability of a positive semidefinite state weight give
an algebraic Riccati solution with Hurwitz optimal feedback. -/
theorem exists_stabilizing_care_of_stabilizable_detectable
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hAB : (Matrix.toLin' A).IsStabilizable (Matrix.toLin' B))
    (hdet : (Matrix.toLin' Q).IsDetectable (Matrix.toLin' A)) :
    ∃ P, P.PosSemidef ∧ care A B Q R P ∧ (A - B * (R⁻¹ * Bᵀ * P)).IsHurwitz := by
  let _ : Invertible R := hR.isUnit.invertible
  obtain ⟨F, hF⟩ := hAB
  let K := -(LinearMap.toMatrix' F)
  have hK : Matrix.IsHurwitz (A - B * K) := by
    change LinearMap.IsHurwitz (Matrix.toLin' (A - B * -(LinearMap.toMatrix' F)))
    rw [map_sub, Matrix.toLin'_mul, map_neg, Matrix.toLin'_toMatrix',
      LinearMap.comp_neg, sub_neg_eq_add]
    exact hF
  obtain ⟨P, hP, hCare, hClosed⟩ := exists_stabilizing_care_of_detectable_feedback
    hQ hR (isStateCostDetectable_iff.mpr hdet) K hK
  exact ⟨P, hP, hCare, by simpa only [continuousLQRGain_eq_inv] using hClosed⟩

end Iteration

end ContinuousRiccati

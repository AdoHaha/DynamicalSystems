/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.RiccatiExistence
public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Stabilizing DARE under a detectability condition

The Lyapunov identity at a positive semidefinite DARE solution turns every
nondecaying closed-loop eigenmode into an open-loop mode invisible to the
state cost. The complex PBH detectability condition excludes such modes.
-/

@[expose] public noncomputable section

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator

namespace DiscreteLQR

/-- Embed the entries of a real matrix in the complex field. -/
abbrev complexify {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ :=
  A.map (algebraMap ℝ ℂ)

private theorem complexify_add {m n : Type*} (A B : Matrix m n ℝ) :
    complexify (A + B) = complexify A + complexify B := by
  ext i j
  simp [complexify]

private theorem complexify_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    complexify (A * B) = complexify A * complexify B :=
  Matrix.map_mul (f := algebraMap ℝ ℂ)

theorem complexify_transpose {m n : Type*} (A : Matrix m n ℝ) :
    complexify Aᵀ = (complexify A)ᴴ := by
  ext i j
  simp [complexify, conjTranspose_apply]

theorem complexify_posSemidef {n : Type*} [Finite n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : (complexify A).PosSemidef := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have he : complexify (star S * S) = (complexify S)ᴴ * complexify S := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    calc
      complexify (Sᵀ * S) = complexify Sᵀ * complexify S := Matrix.map_mul
      _ = (complexify S)ᴴ * complexify S := by rw [complexify_transpose]
  rw [hS, he]
  exact posSemidef_conjTranspose_mul_self _

theorem complexify_posDef {n : Type*} [Finite n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : (complexify A).PosDef := by
  classical
  let _ := Fintype.ofFinite n
  exact (complexify_posSemidef hA.posSemidef).posDef_iff_isUnit.mpr
    (hA.isUnit.map ((algebraMap ℝ ℂ).mapMatrix (m := n)))

/-- The state weighting detects all open-loop eigenmodes on or outside the unit circle.
For positive semidefinite state weighting this tests its exact zero-cost subspace. -/
def IsStateCostDetectable {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (z : ℂ) (v : Fin n → ℂ), 1 ≤ ‖z‖ →
    complexify A *ᵥ v = z • v → complexify Q *ᵥ v = 0 → v = 0

private theorem quad_conjTranspose_mul {n m : Type*} [Fintype n] [Fintype m]
    (F : Matrix m n ℂ) (P : Matrix m m ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (Fᴴ * P * F) *ᵥ v = star (F *ᵥ v) ⬝ᵥ P *ᵥ (F *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star v) Fᴴ, ← star_mulVec]

/-- A detectable state penalty and strictly positive control penalty turn a
semidefinite closed-loop dissipation identity into strict spectral contraction. -/
theorem spectralRadius_lt_one_of_detectable_dissipation
    {n m : ℕ} {A Q P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : IsStateCostDetectable A Q)
    (hl : P = (A + B * K)ᵀ * P * (A + B * K) + Q + Kᵀ * R * K) :
    spectralRadius ℂ (complexify (A + B * K)) < 1 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have hzero : complexify (A + B * K) = 0 := Subsingleton.elim _ _
    simp [hzero]
  let F := complexify (A + B * K)
  apply spectrum.spectralRadius_lt_of_forall_lt F (r := 1)
  intro z hz
  by_contra! hzn
  have hz₁ : 1 ≤ ‖z‖ := hzn
  have hs : z ∈ spectrum ℂ F.toLin' := by simpa using hz
  obtain ⟨v, hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hs).exists_hasEigenvector
  have heig : F *ᵥ v = z • v := by simpa using hv.apply_eq_smul
  let Pc := complexify P
  let Qc := complexify Q
  let Rc := complexify R
  let Kc := complexify K
  have hPc : Pc.PosSemidef := complexify_posSemidef hP
  have hQc : Qc.PosSemidef := complexify_posSemidef hQ
  have hRc : Rc.PosDef := complexify_posDef hR
  have hlc : Pc = Fᴴ * Pc * F + Qc + Kcᴴ * Rc * Kc := by
    have hm := congrArg (fun N ↦ complexify N) hl
    simpa only [Pc, Qc, Rc, Kc, F, complexify_add, complexify_mul, complexify_transpose] using hm
  let qP := star v ⬝ᵥ Pc *ᵥ v
  let qQ := star v ⬝ᵥ Qc *ᵥ v
  let qR := star (Kc *ᵥ v) ⬝ᵥ Rc *ᵥ (Kc *ᵥ v)
  have he : qP = ((‖z‖ ^ 2 : ℝ) : ℂ) * qP + qQ + qR := by
    have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ ↦ star v ⬝ᵥ N *ᵥ v) hlc
    simp only [Matrix.add_mulVec, dotProduct_add, quad_conjTranspose_mul] at h
    change qP = star (F *ᵥ v) ⬝ᵥ Pc *ᵥ (F *ᵥ v) + qQ + qR at h
    rw [heig, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at h
    change qP = (star z * z) * qP + qQ + qR at h
    rw [show star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.star_def, Complex.ofReal_pow]
      exact Complex.conj_mul' z] at h
    exact h
  have hp₀ := Complex.nonneg_iff.mp (hPc.dotProduct_mulVec_nonneg v)
  have hq₀ := Complex.nonneg_iff.mp (hQc.dotProduct_mulVec_nonneg v)
  have hr₀ := Complex.nonneg_iff.mp (hRc.posSemidef.dotProduct_mulVec_nonneg (Kc *ᵥ v))
  have hre : qP.re = ‖z‖ ^ 2 * qP.re + qQ.re + qR.re := by
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] using congrArg Complex.re he
  have hznonneg : 0 ≤ (‖z‖ ^ 2 - 1) * qP.re :=
    mul_nonneg (by nlinarith) hp₀.1
  have hqre : qQ.re = 0 := by
    have hh : 0 ≤ qQ.re := hq₀.1
    have hj : 0 ≤ qR.re := hr₀.1
    linarith
  have hrre : qR.re = 0 := by
    have hh : 0 ≤ qR.re := hr₀.1
    linarith
  have hQzero : Qc *ᵥ v = 0 := hQc.dotProduct_mulVec_zero_iff.mp
    (Complex.ext hqre hq₀.2.symm)
  have hKzero : Kc *ᵥ v = 0 := by
    by_contra hne
    exact not_lt_of_ge (le_of_eq (Complex.ext hrre hr₀.2.symm))
      (hRc.dotProduct_mulVec_pos hne)
  have hAeig : complexify A *ᵥ v = z • v := by
    simpa only [F, complexify_add, complexify_mul, add_mulVec, ← mulVec_mulVec,
      show complexify K *ᵥ v = 0 from hKzero, mulVec_zero, add_zero] using heig
  exact hv.2 (hdet z v hz₁ hAeig hQzero)

/-- Schur stabilizability and detectability of the state weighting give a
stabilizing DARE solution, even for a singular state penalty. The result is the
limit of the zero-terminal-cost Riccati sequence. -/
theorem exists_stabilizing_dare_of_detectable_schur_feedback
    {n m : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : IsStateCostDetectable A Q) (K : Matrix (Fin m) (Fin n) ℝ)
    (hstab : spectralRadius ℂ (complexify (A + B * K)) < 1) :
    ∃ P, P.PosSemidef ∧ dare A B Q R P ∧ Tendsto (iterate A B Q R) atTop (𝓝 P) ∧
      spectralRadius ℂ (complexify (A + B * gain A B R P)) < 1 ∧
      Tendsto (fun k : ℕ ↦ (A + B * gain A B R P) ^ k) atTop (𝓝 0) := by
  obtain ⟨P, hP, hD, hlim⟩ := exists_dare_of_stabilizing_feedback hQ hR K
    (tendsto_realMatrix_pow_zero_of_spectralRadius_lt_one _ hstab)
  have hclosed := spectralRadius_lt_one_of_detectable_dissipation hP hQ hR hdet
    (dare_gain_lyapunov hR hP hD)
  exact ⟨P, hP, hD, hlim, hclosed, tendsto_realMatrix_pow_zero_of_spectralRadius_lt_one _ hclosed⟩

end DiscreteLQR

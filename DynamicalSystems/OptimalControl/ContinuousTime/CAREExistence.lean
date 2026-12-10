/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.ContinuousTime.LinearQuadratic
public import DynamicalSystems.Linear.LyapunovEquation
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import DynamicalSystems.OptimalControl.RiccatiExistence

/-!
# Continuous-time Riccati policy iteration

A stabilizing feedback admits a Lyapunov evaluation. The exact policy
improvement identity yields a stronger Lyapunov certificate for the
feedback computed from that evaluation.

Reference: D. L. Kleinman, *On an iterative technique for Riccati equation
computations*, IEEE Transactions on Automatic Control 13 (1968), 114–115.
-/

@[expose] public section

open Matrix Filter Topology
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace ContinuousRiccati

variable {n m : ℕ}

/-- The state weighting under the policy `u = -K x` in the continuous LQR problem. -/
def policyCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q + Kᵀ * R * K

/-- Evaluation of a fixed feedback policy by its continuous Lyapunov equation. -/
def IsPolicyEvaluation (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (A - B * K)ᵀ * P + P * (A - B * K) = -policyCost Q R K

section Algebra

variable {A Q P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {R : Matrix (Fin m) (Fin m) ℝ} [Invertible R]

/-- The exact policy-improvement gap is the squared difference of the gains in
the control penalty. The assumption is the old policy's Lyapunov equation. -/
theorem policy_improvement_identity
    {K : Matrix (Fin m) (Fin n) ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (he : IsPolicyEvaluation A B Q R K P) :
    (A - B * continuousLQRGain B R P)ᵀ * P + P * (A - B * continuousLQRGain B R P) =
      -(policyCost Q R (continuousLQRGain B R P) +
        (K - continuousLQRGain B R P)ᵀ * R * (K - continuousLQRGain B R P)) := by
  let G := continuousLQRGain B R P
  change (A - B * G)ᵀ * P + P * (A - B * G) =
    -(policyCost Q R G + (K - G)ᵀ * R * (K - G))
  have hRG : R * G = Bᵀ * P := by
    change R * (⅟R * Bᵀ * P) = _
    rw [← Matrix.mul_assoc R (⅟R * Bᵀ) P, ← Matrix.mul_assoc R (⅟R) Bᵀ,
      mul_invOf_self, Matrix.one_mul]
  have hGR : Gᵀ * R = P * B := by
    have h := congrArg Matrix.transpose hRG
    simpa only [transpose_mul, hP, hR, transpose_transpose] using h
  have he' : (A - B * K)ᵀ * P + P * (A - B * K) =
      -(Q + Kᵀ * R * K) := he
  have hPB (F : Matrix (Fin m) (Fin n) ℝ) : P * (B * F) = Gᵀ * (R * F) := by
    simp only [← Matrix.mul_assoc, hGR]
  simp only [policyCost, transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, ← hRG, hPB] at he' ⊢
  apply eq_of_sub_eq_zero
  have h := sub_eq_zero.mpr he'
  convert h using 1
  abel

end Algebra

/-- A real Lyapunov equation with a semidefinite storage and strictly positive
dissipation rules out every closed-right-half-plane eigenvalue. -/
theorem isHurwitz_of_strict_lyapunov {D P S : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hS : S.PosDef) (hEq : Dᵀ * P + P * D = -S) :
    Matrix.IsHurwitz D := by
  intro lam hroot
  let Dc := D.map (algebraMap ℝ ℂ)
  have hc : ((Matrix.toLin' Dc).charpoly).IsRoot lam := by
    change ((Matrix.toLin' Dc).charpoly).eval lam = 0
    rw [Matrix.charpoly_toLin']
    dsimp only [Dc]
    rw [Matrix.charpoly_map, ← Matrix.charpoly_toLin']
    exact hroot
  have hEigen := (Module.End.hasEigenvalue_iff_isRoot_charpoly (Matrix.toLin' Dc) lam).2 hc
  obtain ⟨z, hz⟩ := hEigen.exists_hasEigenvector
  obtain ⟨hzEig, hz0⟩ := Module.End.hasEigenvector_iff.mp hz
  have he : Dc *ᵥ z = lam • z := Module.End.mem_eigenspace_iff.mp hzEig
  let u := fun i ↦ (z i).re
  let v := fun i ↦ (z i).im
  have hu : D *ᵥ u = lam.re • u - lam.im • v := by
    funext j
    have hj := congrArg Complex.re (congrFun he j)
    simpa [Dc, u, v, Matrix.mulVec, dotProduct, Complex.mul_re] using hj
  have hv : D *ᵥ v = lam.re • v + lam.im • u := by
    funext j
    have hj := congrArg Complex.im (congrFun he j)
    simpa [Dc, u, v, Matrix.mulVec, dotProduct, Complex.mul_im, mul_comm] using hj
  have hne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    apply hz0
    ext j
    apply Complex.ext
    · simpa [u] using congrFun h.1 j
    · simpa [v] using congrFun h.2 j
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hsymm := quadForm_dotProduct_symm P hPt u v
  have huEq := matrix_lyapunov_equation_quadratic_form hEq u
  have hvEq := matrix_lyapunov_equation_quadratic_form hEq v
  rw [hu] at huEq
  rw [hv] at hvEq
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at huEq hvEq
  have hnon (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg x
  have hQnon (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
    simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg x
  have hQpos : 0 < (u ⬝ᵥ (S *ᵥ u)) + (v ⬝ᵥ (S *ᵥ v)) := by
    rcases hne with hn | hn
    · exact add_pos_of_pos_of_nonneg
        (by simpa only [star_trivial] using hS.dotProduct_mulVec_pos hn) (hQnon v)
    · exact add_pos_of_nonneg_of_pos (hQnon u)
        (by simpa only [star_trivial] using hS.dotProduct_mulVec_pos hn)
  by_contra! hlam
  have hh : 0 ≤ 2 * lam.re * (u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v)) :=
    mul_nonneg (by positivity) (add_nonneg (hnon u) (hnon v))
  linarith [hsymm, huEq, hvEq, hh, hQpos]

/-- The Lyapunov equation for a Hurwitz generator preserves positivity in the
reverse direction. Along the decaying state trajectory the candidate storage
is nonincreasing and converges to zero. -/
theorem posSemidef_of_lyapunov_of_isHurwitz {D P S : Matrix (Fin n) (Fin n) ℝ}
    (hD : Matrix.IsHurwitz D) (hP : P.IsHermitian) (hS : S.PosSemidef)
    (hEq : Dᵀ * P + P * D = -S) :
    P.PosSemidef := by
  let X := EuclideanSpace ℝ (Fin n)
  let e : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] (X →L[ℝ] X) :=
    Matrix.toEuclideanCLM
  let A := e D
  let H := e P
  let Q := e S
  have hA : LinearMap.IsHurwitz A.toLinearMap := by
    have hc : A.toLinearMap.charpoly = (Matrix.toLin' D).charpoly := by
      change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) D).toLinearMap.charpoly = _
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin D,
        Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin,
        Matrix.charpoly_toLin']
    intro z hz
    exact hD z (by rwa [← hc])
  have hOp : A.adjoint * H + H * A = -Q := by
    have h := congrArg e hEq
    simp only [map_add, map_mul, map_neg] at h
    have ht : e Dᵀ = A.adjoint := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
        map_star, ContinuousLinearMap.star_eq_adjoint]
    rwa [ht] at h
  have hpos : ∀ z : X, 0 ≤ inner ℝ z (Q z) := by
    intro z
    change 0 ≤ inner ℝ z (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S z)
    rw [Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg z.ofLp
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hP
  intro x
  let w : X := WithLp.toLp 2 x
  let y (t : ℝ) : X := NormedSpace.exp (t • A) w
  let V (t : ℝ) := inner ℝ (y t) (H (y t))
  have hV (t : ℝ) : HasDerivAt V (-inner ℝ (y t) (Q (y t))) t := by
    have hy : HasDerivAt y (A (y t)) t := by
      have h := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t w)
      rw [map_zero, add_zero] at h
      exact h
    have hHy : HasDerivAt (fun s ↦ H (y s)) (H (A (y t))) t :=
      H.hasFDerivAt.comp_hasDerivAt t hy
    have hd := hy.inner ℝ hHy
    have hi := congrArg (fun M : X →L[ℝ] X ↦ inner ℝ (y t) (M (y t))) hOp
    change inner ℝ (y t) (A.adjoint (H (y t)) + H (A (y t))) =
      inner ℝ (y t) (-Q (y t)) at hi
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, inner_neg_right] at hi
    rw [add_comm] at hd
    exact hi ▸ hd
  have hanti : Antitone V :=
    antitone_of_deriv_nonpos (fun t ↦ (hV t).differentiableAt) fun t ↦ by
      rw [(hV t).deriv]
      exact neg_nonpos.mpr (hpos _)
  have hy0 : Tendsto y atTop (𝓝 0) := by
    have hy := LinearMap.tendsto_exp_of_isHurwitz A.toLinearMap hA w
    rw [show A.toLinearMap.toContinuousLinearMap = A from rfl] at hy
    exact hy
  have hHy0 : Tendsto (H ∘ y) atTop (𝓝 0) := by
    simpa using (H.continuous.tendsto (0 : X)).comp hy0
  have hlim : Tendsto V atTop (𝓝 (0 : ℝ)) := by
    simpa only [V, Function.comp_def, inner_zero_left] using (hy0.inner (𝕜 := ℝ) hHy0)
  have hlo : 0 ≤ V 0 := hanti.le_of_tendsto hlim 0
  have hy_zero : y 0 = w := by
    change NormedSpace.exp ((0 : ℝ) • A) w = w
    rw [show (0 : ℝ) • A = (0 : X →L[ℝ] X) from zero_smul ℝ A,
      NormedSpace.exp_zero]
    rfl
  change 0 ≤ inner ℝ (y 0) (H (y 0)) at hlo
  rw [hy_zero] at hlo
  change 0 ≤ inner ℝ w (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P w) at hlo
  rw [Matrix.inner_toEuclideanCLM] at hlo
  simpa only [w, WithLp.ofLp_toLp, star_trivial] using hlo

section Iteration

variable {A Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {R : Matrix (Fin m) (Fin m) ℝ} [Invertible R]

omit [Invertible R] in
private theorem policyCost_posDef (hQ : Q.PosDef) (hR : R.PosSemidef)
    (K : Matrix (Fin m) (Fin n) ℝ) : (policyCost Q R K).PosDef := by
  exact hQ.add_posSemidef (by simpa using hR.conjTranspose_mul_mul_same K)

/-- The improved policy is stabilizing, and re-evaluating its closed loop
reduces the value matrix in Loewner order. -/
theorem exists_improved_policy_evaluation
    (hQ : Q.PosDef) (hR : R.PosDef) {K : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hEval : IsPolicyEvaluation A B Q R K P) :
    let G := continuousLQRGain B R P
    (A - B * G).IsHurwitz ∧
      ∃ U, U.PosDef ∧ U ≤ P ∧ IsPolicyEvaluation A B Q R G U := by
  let G := continuousLQRGain B R P
  let D := A - B * G
  let W := (K - G)ᵀ * R * (K - G)
  have hW : W.PosSemidef := by
    simpa [W] using hR.posSemidef.conjTranspose_mul_mul_same (K - G)
  have hcost : (policyCost Q R G).PosDef := policyCost_posDef hQ hR.posSemidef G
  have he : Dᵀ * P + P * D = -(policyCost Q R G + W) :=
    policy_improvement_identity (by simpa using hP.isHermitian.eq)
      (by simpa using hR.isHermitian.eq) hEval
  have hD := isHurwitz_of_strict_lyapunov hP.posSemidef (hcost.add_posSemidef hW) he
  obtain ⟨U, hU, hUeq⟩ := matrix_lyapunov_equation_solution D _ hD hcost
  have hdiff : Dᵀ * (P - U) + (P - U) * D = -W := by
    calc Dᵀ * (P - U) + (P - U) * D
      _ = (Dᵀ * P + P * D) - (Dᵀ * U + U * D) := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        abel
      _ = -W := by rw [he, hUeq]; abel
  have hle : U ≤ P := Matrix.le_iff.mpr
    (posSemidef_of_lyapunov_of_isHurwitz hD
      (hP.isHermitian.sub hU.isHermitian) hW hdiff)
  exact ⟨hD, U, hU, hle, hUeq⟩

/-- A policy evaluation at its own Riccati gain solves the CARE. -/
theorem care_of_policy_evaluation
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (hR : R.IsHermitian)
    (he : IsPolicyEvaluation A B Q R (continuousLQRGain B R P) P) :
    care A B Q R P := by
  let K := continuousLQRGain B R P
  have hRK : R * K = Bᵀ * P := by
    change R * (⅟R * Bᵀ * P) = _
    rw [← Matrix.mul_assoc R (⅟R * Bᵀ) P, ← Matrix.mul_assoc R (⅟R) Bᵀ,
      mul_invOf_self, Matrix.one_mul]
  have hKtR : Kᵀ * R = P * B := by
    have h := congrArg Matrix.transpose hRK
    simpa only [transpose_mul, transpose_transpose, show Rᵀ = R by simpa using hR.eq,
      show Pᵀ = P by simpa using hP.eq] using h
  have he' : (A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K) := he
  rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Kᵀ Bᵀ P,
    ← hRK, ← Matrix.mul_assoc Kᵀ R K, hKtR, ← Matrix.mul_assoc P B K] at he'
  have hprod : P * B * K = P * B * R⁻¹ * Bᵀ * P := by
    rw [show K = R⁻¹ * Bᵀ * P from continuousLQRGain_eq_inv B R P]
    simp only [Matrix.mul_assoc]
  unfold care
  rw [← hprod]
  have h := sub_eq_zero.mpr he'
  convert h using 1
  abel

private theorem posDef_of_strict_evaluation
    {D P S : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hS : S.PosDef)
    (he : Dᵀ * P + P * D = -S) : P.PosDef := by
  rw [posDef_iff_posSemidef_and_mulVec_injective]
  refine ⟨hP, (Matrix.mulVecLin P).ker_eq_bot.mp ?_⟩
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  by_contra hn
  change P *ᵥ x = 0 at hx
  have h1 := matrix_lyapunov_equation_quadratic_form he x
  have hs : Pᵀ = P := by simpa using hP.isHermitian.eq
  rw [quadForm_dotProduct_symm P hs x (D *ᵥ x), hx] at h1
  have h2 := hS.dotProduct_mulVec_pos hn
  simp only [star_trivial] at h2
  simp only [dotProduct_zero, add_zero, zero_eq_neg] at h1
  linarith

/-- Decreasing positive semidefinite policy evaluations converge to a policy evaluation
at the Riccati gain. This separates the limit argument from the stability certificate used
for individual policy improvements. -/
theorem exists_limit_policy_evaluation
    {K₀ : Matrix (Fin m) (Fin n) ℝ} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hP₀ : P₀.PosSemidef) (hEval₀ : IsPolicyEvaluation A B Q R K₀ P₀)
    (improve : ∀ {K P}, P.PosSemidef → IsPolicyEvaluation A B Q R K P →
      ∃ U, U.PosSemidef ∧ U ≤ P ∧ IsPolicyEvaluation A B Q R (continuousLQRGain B R P) U) :
    ∃ L, L.PosSemidef ∧ IsPolicyEvaluation A B Q R (continuousLQRGain B R L) L := by
  classical
  let Data := {z : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ //
    z.2.PosSemidef ∧ IsPolicyEvaluation A B Q R z.1 z.2}
  let choice (z : Data) :=
    improve z.property.1 z.property.2
  let next (z : Data) : Data := ⟨(continuousLQRGain B R z.val.2, Classical.choose (choice z)),
    (Classical.choose_spec (choice z)).1, (Classical.choose_spec (choice z)).2.2⟩
  let seq : ℕ → Data := Nat.rec ⟨(K₀, P₀), hP₀, hEval₀⟩ fun _ z ↦ next z
  let P (k : ℕ) := (seq k).val.2
  let K (k : ℕ) := (seq k).val.1
  have hP (k : ℕ) : (P k).PosSemidef := (seq k).property.1
  have he (k : ℕ) : IsPolicyEvaluation A B Q R (K k) (P k) := (seq k).property.2
  have hgain (k : ℕ) : K (k + 1) = continuousLQRGain B R (P k) := rfl
  have hsucc (k : ℕ) : P (k + 1) ≤ P k := (Classical.choose_spec (choice (seq k))).2.1
  have hanti : Antitone P := antitone_nat_of_succ_le hsucc
  let W (k : ℕ) := P 0 - P k
  have hmono : Monotone W := fun _ _ hab ↦ sub_le_sub_left (hanti hab) _
  have hW : ∀ k, (W k).PosSemidef := fun k ↦ Matrix.le_iff.mp
    (hanti (Nat.zero_le k))
  have hbound : ∀ k, W k ≤ P 0 := fun k ↦ sub_le_self _ (hP k).nonneg
  obtain ⟨S, _, hS⟩ := DiscreteLQR.tendsto_of_monotone_psd_bounded hmono hW (hP 0) hbound
  let L := P 0 - S
  have hlim : Tendsto P atTop (𝓝 L) := by
    have hh := (tendsto_const_nhds (x := P 0)).sub hS
    refine hh.congr fun k ↦ ?_
    change P 0 - (P 0 - P k) = P k
    abel
  have hL : L.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hlim
    (Eventually.of_forall hP)
  have hshift : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop := by
    exact tendsto_atTop.2 fun i ↦ eventually_atTop.2 ⟨i, fun k hk ↦ hk.trans (Nat.le_succ k)⟩
  have hshiftP := hlim.comp hshift
  let G := continuousLQRGain B R L
  have hc : Continuous (continuousLQRGain B R) :=
    continuous_const.matrix_mul continuous_id
  have hlimK : Tendsto (fun k ↦ K (k + 1)) atTop (𝓝 G) := by
    exact ((hc.tendsto L).comp hlim).congr fun k ↦ (hgain k).symm
  let plant (G' : Matrix (Fin m) (Fin n) ℝ) := A - B * G'
  have hplant : Continuous plant := continuous_const.sub
    (continuous_const.matrix_mul continuous_id)
  let eval (z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) :=
    (plant z.2)ᵀ * z.1 + z.1 * plant z.2
  have hcEval : Continuous eval := by
    have hcPlant : Continuous
        (fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦ plant z.2) :=
      hplant.comp continuous_snd
    exact (hcPlant.matrix_transpose.matrix_mul continuous_fst).add
      (continuous_fst.matrix_mul hcPlant)
  have hcCost : Continuous (fun G' ↦ -policyCost Q R G') := by
    unfold policyCost
    exact (continuous_const.add
      ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)).neg
  have hleft := (hcEval.tendsto (L, G)).comp (hshiftP.prodMk_nhds hlimK)
  have hright := (hcCost.tendsto G).comp hlimK
  have hEval : IsPolicyEvaluation A B Q R G L :=
    tendsto_nhds_unique (hleft.congr fun k ↦ he (k + 1)) hright
  exact ⟨L, hL, hEval⟩

/-- Positive definite state and input costs and a Hurwitz feedback yield a
positive definite stabilizing solution of the continuous algebraic Riccati
equation. Repeated Lyapunov evaluation gives the convergent Kleinman sequence. -/
theorem exists_stabilizing_care_of_feedback
    (hQ : Q.PosDef) (hR : R.PosDef)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (hK₀ : (A - B * K₀).IsHurwitz) :
    ∃ P, P.PosDef ∧ care A B Q R P ∧ (A - B * continuousLQRGain B R P).IsHurwitz := by
  obtain ⟨P₀, hP₀, hEval₀⟩ :=
    matrix_lyapunov_equation_solution (A - B * K₀) _ hK₀
      (policyCost_posDef hQ hR.posSemidef K₀)
  obtain ⟨L, hL, hEval⟩ := exists_limit_policy_evaluation hP₀.posSemidef hEval₀ (by
    intro K P hP he
    have hpos := posDef_of_strict_evaluation hP (policyCost_posDef hQ hR.posSemidef K) he
    obtain ⟨U, hU, hle, hnew⟩ := (exists_improved_policy_evaluation hQ hR hpos he).2
    exact ⟨U, hU.posSemidef, hle, hnew⟩)
  have hpositive := policyCost_posDef hQ hR.posSemidef (continuousLQRGain B R L)
  exact ⟨L, posDef_of_strict_evaluation hL hpositive hEval,
    care_of_policy_evaluation hL.isHermitian hR.isHermitian hEval,
    isHurwitz_of_strict_lyapunov hL hpositive hEval⟩

omit [Invertible R] in
/-- Stabilizability and strictly positive LQR weights give a stabilizing CARE solution. -/
theorem exists_stabilizing_care_of_stabilizable
    (hQ : Q.PosDef) (hR : R.PosDef) (hAB : (Matrix.toLin' A).IsStabilizable (Matrix.toLin' B)) :
    ∃ P, P.PosDef ∧ care A B Q R P ∧ (A - B * (R⁻¹ * Bᵀ * P)).IsHurwitz := by
  let _ : Invertible R := hR.isUnit.invertible
  obtain ⟨F, hF⟩ := hAB
  let K := -(LinearMap.toMatrix' F)
  have hK : Matrix.IsHurwitz (A - B * K) := by
    change LinearMap.IsHurwitz (Matrix.toLin' (A - B * -(LinearMap.toMatrix' F)))
    rw [map_sub, Matrix.toLin'_mul, map_neg, Matrix.toLin'_toMatrix',
      LinearMap.comp_neg, sub_neg_eq_add]
    exact hF
  obtain ⟨P, hP, hCare, hClosed⟩ := exists_stabilizing_care_of_feedback hQ hR K hK
  exact ⟨P, hP, hCare, by simpa only [continuousLQRGain_eq_inv] using hClosed⟩

end Iteration

end ContinuousRiccati

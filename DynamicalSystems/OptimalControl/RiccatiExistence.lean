/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.OptimalControl.LQR
public import DynamicalSystems.Stability.PeriodicLinearStability
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Existence for the discrete algebraic Riccati equation

The finite-horizon sequence starts from zero terminal cost. A one-step Bellman
identity makes the sequence monotone in the positive-semidefinite matrix order.
A stabilizing feedback supplies a quadratic upper bound from a single finite
block of its powers, and the monotone limit solves the DARE.
-/

@[expose] public section

open Matrix Filter
open scoped Matrix MatrixOrder Topology

namespace DiscreteLQR

variable {n m : ℕ}
variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
variable (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
variable (P : Matrix (Fin n) (Fin n) ℝ)

/-- The backward one-step update for the discrete Riccati equation. -/
noncomputable def step : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q

variable {A B Q R P}

private theorem gram_posDef (hR : R.PosDef) (hP : P.PosSemidef) :
    (R + Bᵀ * P * B).PosDef :=
  hR.add_posSemidef (by simpa using hP.conjTranspose_mul_mul_same B)

private theorem transpose_eq_of_isHermitian {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsHermitian) : Sᵀ = S := by simpa using hS.eq

private theorem dotProduct_transpose_mulVec {k l : ℕ} (T : Matrix (Fin k) (Fin l) ℝ)
    (x : Fin l → ℝ) (y : Fin k → ℝ) : x ⬝ᵥ (Tᵀ *ᵥ y) = (T *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem quadForm_mulVec_rect {k l : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (T : Matrix (Fin k) (Fin l) ℝ) (x : Fin l → ℝ) :
    quadForm S (T *ᵥ x) = quadForm (Tᵀ * S * T) x := by
  simp only [quadForm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_mulVec, Matrix.vecMul_transpose]

private theorem quadForm_add_vec {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsHermitian) (x y : Fin k → ℝ) :
    quadForm S (x + y) = quadForm S x + 2 * (y ⬝ᵥ (S *ᵥ x)) + quadForm S y := by
  have hsymm : S.IsSymm := transpose_eq_of_isHermitian hS
  have he := hsymm.dotProduct_mulVec_comm (x := x) (y := y)
  simp only [quadForm, Matrix.mulVec_add, add_dotProduct, dotProduct_add, he]
  ring

private theorem step_isHermitian
    (hQ : Q.IsHermitian) (hR : R.IsHermitian) (hP : P.IsHermitian) :
    (step A B Q R P).IsHermitian := by
  have hPt := transpose_eq_of_isHermitian hP
  have hQt := transpose_eq_of_isHermitian hQ
  have hRt := transpose_eq_of_isHermitian hR
  change _ᴴ = _
  rw [conjTranspose_eq_transpose_of_trivial]
  unfold step
  simp only [transpose_add, transpose_sub, transpose_mul, transpose_nonsing_inv,
    transpose_transpose, hPt, hQt, hRt, Matrix.mul_assoc]

/-- Bellman's exact one-step cost gap for any terminal PSD matrix and any input. -/
theorem bellman_gap (hR : R.PosDef) (hP : P.PosSemidef)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    let S := R + Bᵀ * P * B
    let d := (Bᵀ * P * A) *ᵥ x
    quadForm Q x + quadForm R u + quadForm P (A *ᵥ x + B *ᵥ u) =
      quadForm (step A B Q R P) x + quadForm S (u + S⁻¹ *ᵥ d) := by
  dsimp only
  let S := R + Bᵀ * P * B
  let D := Bᵀ * P * A
  let d := D *ᵥ x
  let a := A *ᵥ x
  let b := B *ᵥ u
  let v := S⁻¹ *ᵥ d
  change quadForm Q x + quadForm R u + quadForm P (a + b) =
    quadForm (step A B Q R P) x + quadForm S (u + v)
  have hS : S.PosDef := gram_posDef hR hP
  have hPv : (B *ᵥ u) ⬝ᵥ (P *ᵥ a) = u ⬝ᵥ d := by
    simp only [D, d, a, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  have hSv : S *ᵥ v = d := by
    rw [show v = S⁻¹ *ᵥ d from rfl, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp hS.isUnit), one_mulVec]
  have hterm : quadForm S v = quadForm S⁻¹ d := by
    rw [quadForm, hSv, dotProduct_comm]
    rfl
  have hQa : quadForm P a = quadForm (Aᵀ * P * A) x := quadForm_mulVec P A x
  have hQb : quadForm P b = quadForm (Bᵀ * P * B) u := quadForm_mulVec_rect P B u
  have hcross : Aᵀ * P * B * S⁻¹ * D = Dᵀ * S⁻¹ * D := by
    simp [D, transpose_eq_of_isHermitian hP.isHermitian, Matrix.mul_assoc]
  have hQd : quadForm (Aᵀ * P * B * S⁻¹ * D) x = quadForm S⁻¹ d := by
    rw [hcross, quadForm_mulVec_rect]
  have hsymm : S.IsSymm := transpose_eq_of_isHermitian hS.isHermitian
  have hvcomm := hsymm.dotProduct_mulVec_comm (x := v) (y := u)
  have hstep : quadForm (step A B Q R P) x =
      quadForm (Aᵀ * P * A) x - quadForm S⁻¹ d + quadForm Q x := by
    exact (quadForm_add _ _ x).trans (by rw [quadForm_sub, hQd])
  rw [quadForm_add_vec hP.isHermitian, quadForm_add_vec hS.isHermitian,
    hvcomm, hSv, hterm, hQa, hQb, show b ⬝ᵥ (P *ᵥ a) = u ⬝ᵥ d from hPv, hstep]
  rw [show quadForm S u = quadForm R u + quadForm (Bᵀ * P * B) u from quadForm_add _ _ u]
  ring

/-- For every state, the one-step Riccati value is the achieved minimum over inputs. -/
theorem step_min (hR : R.PosDef) (hP : P.PosSemidef) (x : Fin n → ℝ) :
    (∀ u : Fin m → ℝ, quadForm (step A B Q R P) x ≤
      quadForm Q x + quadForm R u + quadForm P (A *ᵥ x + B *ᵥ u)) ∧
    ∃ u : Fin m → ℝ, quadForm (step A B Q R P) x =
      quadForm Q x + quadForm R u + quadForm P (A *ᵥ x + B *ᵥ u) := by
  constructor
  · intro u
    rw [bellman_gap hR hP x u]
    exact le_add_of_nonneg_right (quadForm_nonneg (gram_posDef (B := B) hR hP).posSemidef _)
  · let v := (R + Bᵀ * P * B)⁻¹ *ᵥ ((Bᵀ * P * A) *ᵥ x)
    refine ⟨-v, ?_⟩
    rw [bellman_gap hR hP x (-v)]
    change _ = _ + quadForm (R + Bᵀ * P * B) (-v + v)
    simp

private theorem le_iff_quadForm {T U : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsHermitian) (hU : U.IsHermitian) :
    T ≤ U ↔ ∀ x, quadForm T x ≤ quadForm U x := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  simp only [hU.sub hT, true_and, star_trivial]
  change (∀ x, 0 ≤ quadForm (U - T) x) ↔ _
  simp only [quadForm_sub, sub_nonneg]

/-- Every PSD terminal matrix gives a PSD predecessor when both losses are nonnegative. -/
theorem step_posSemidef (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (step A B Q R P).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (step_isHermitian hQ.isHermitian hR.isHermitian hP.isHermitian) fun x ↦ ?_
  rw [star_trivial, ← quadForm]
  obtain ⟨u, hu⟩ := (step_min (A := A) (B := B) (Q := Q) hR hP x).2
  rw [hu]
  exact add_nonneg (add_nonneg (quadForm_nonneg hQ _) (quadForm_nonneg hR.posSemidef _))
    (quadForm_nonneg hP _)

/-- Increasing the terminal PSD value increases the one-step Riccati value. -/
theorem step_mono {T : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hP : P.PosSemidef) (hT : T.PosSemidef) (hle : P ≤ T) :
    step A B Q R P ≤ step A B Q R T := by
  apply (le_iff_quadForm (step_isHermitian hQ.isHermitian hR.isHermitian hP.isHermitian)
    (step_isHermitian hQ.isHermitian hR.isHermitian hT.isHermitian)).2
  intro x
  obtain ⟨u, hu⟩ := (step_min (A := A) (B := B) (Q := Q) hR hT x).2
  rw [hu]
  exact ((step_min hR hP x).1 u).trans
    (by gcongr; exact (le_iff_quadForm hP.isHermitian hT.isHermitian).1 hle _)

/-- Evaluating a fixed linear feedback gives a matrix upper bound for the step. -/
theorem step_le_feedback (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    step A B Q R P ≤ Q + Kᵀ * R * K + (A + B * K)ᵀ * P * (A + B * K) := by
  apply (le_iff_quadForm (step_posSemidef hQ hR hP).isHermitian
    ((hQ.add (by simpa using hR.posSemidef.conjTranspose_mul_mul_same K)).add
      (by simpa using hP.conjTranspose_mul_mul_same (A + B * K))).isHermitian).2
  intro x
  rw [quadForm_add, quadForm_add, ← quadForm_mulVec_rect, ← quadForm_mulVec,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  exact (step_min hR hP x).1 _

/-- Finite-horizon Riccati iteration with zero terminal cost. -/
noncomputable def iterate (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 0
  | k + 1 => step A B Q R (iterate A B Q R k)

theorem iterate_posSemidef (hQ : Q.PosSemidef) (hR : R.PosDef) (k : ℕ) :
    (iterate A B Q R k).PosSemidef := by
  induction k with
  | zero => exact PosSemidef.zero
  | succ k ih => exact step_posSemidef hQ hR ih

theorem iterate_mono (hQ : Q.PosSemidef) (hR : R.PosDef) :
    Monotone (iterate A B Q R) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact (iterate_posSemidef hQ hR 1).nonneg
  | succ k ih =>
    exact step_mono hQ hR (iterate_posSemidef hQ hR k) (iterate_posSemidef hQ hR k.succ) ih

private theorem entry_eq_polarization (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : T.IsHermitian) (i j : Fin n) :
    let ei : Fin n → ℝ := Pi.single i 1
    let ej : Fin n → ℝ := Pi.single j 1
    T i j = (quadForm T (ei + ej) - quadForm T ei - quadForm T ej) / 2 := by
  dsimp only
  rw [quadForm_add_vec hT]
  have hs : Pi.single j (1 : ℝ) ⬝ᵥ (T *ᵥ Pi.single i 1) = T i j := by
    rw [single_dotProduct, one_mul, mulVec_single_one, col_apply]
    exact congrFun (congrFun (transpose_eq_of_isHermitian hT) i) j
  rw [hs]
  ring

private theorem tendsto_of_quadForm {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ k, (W k).IsHermitian) (hT : T.IsHermitian)
    (hlim : ∀ x, Tendsto (fun k ↦ quadForm (W k) x) atTop (𝓝 (quadForm T x))) :
    Tendsto W atTop (𝓝 T) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  rw [entry_eq_polarization T hT]
  exact ((((hlim (Pi.single i 1 + Pi.single j 1)).sub (hlim (Pi.single i 1))).sub
    (hlim (Pi.single j 1))).div_const 2).congr
      fun k ↦ (entry_eq_polarization (W k) (hW k) i j).symm

/-- A monotone PSD sequence with a PSD Loewner upper bound has a PSD limit.
Finitely many polarization identities reconstruct entries from scalar monotone limits. -/
theorem tendsto_of_monotone_psd_bounded
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : Monotone W)
    (hpsd : ∀ k, (W k).PosSemidef) {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef)
    (hbound : ∀ k, W k ≤ U) :
    ∃ P, P.PosSemidef ∧ Tendsto W atTop (𝓝 P) := by
  let J (x : Fin n → ℝ) : ℝ := ⨆ k, quadForm (W k) x
  have ht (x : Fin n → ℝ) : Tendsto (fun k ↦ quadForm (W k) x) atTop (𝓝 (J x)) :=
    tendsto_atTop_ciSup
      (fun a b hab ↦ (le_iff_quadForm (hpsd a).isHermitian (hpsd b).isHermitian).mp
        (hW hab) x)
      ⟨quadForm U x, fun y hy ↦ by
        obtain ⟨k, rfl⟩ := hy
        exact (le_iff_quadForm (hpsd k).isHermitian hU.isHermitian).mp (hbound k) x⟩
  let P : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    (J (Pi.single i 1 + Pi.single j 1) - J (Pi.single i 1) - J (Pi.single j 1)) / 2
  have hlim : Tendsto W atTop (𝓝 P) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hh := (((ht (Pi.single i 1 + Pi.single j 1)).sub (ht (Pi.single i 1))).sub
      (ht (Pi.single j 1))).div_const 2
    exact hh.congr fun k ↦ (entry_eq_polarization (W k) (hpsd k).isHermitian i j).symm
  exact ⟨P, Matrix.posSemidef_is_closed.mem_of_tendsto hlim
    (Eventually.of_forall hpsd), hlim⟩

private theorem continuousAt_step (hR : R.PosDef) (hP : P.PosSemidef) :
    ContinuousAt (step A B Q R) P := by
  let S := fun T : Matrix (Fin n) (Fin n) ℝ ↦ R + Bᵀ * T * B
  have hS : Continuous S := by unfold S; fun_prop
  have hdet : (S P).det ≠ 0 :=
    (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det (S P)).mp (gram_posDef hR hP).isUnit))
  have hi : ContinuousAt (fun T ↦ (S T)⁻¹) P :=
    (continuousAt_matrix_inv (S P) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet)).comp hS.continuousAt
  have hA₁ : Continuous (fun T : Matrix (Fin n) (Fin n) ℝ ↦ Aᵀ * T * A) := by fun_prop
  have hA₂ : Continuous (fun T : Matrix (Fin n) (Fin n) ℝ ↦ Aᵀ * T * B) := by fun_prop
  have hA₃ : Continuous (fun T : Matrix (Fin n) (Fin n) ℝ ↦ Bᵀ * T * A) := by fun_prop
  have hmul₁ : Continuous fun p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ ↦
      p.1 * p.2 := continuous_fst.matrix_mul continuous_snd
  have hmul₂ : Continuous fun p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
      p.1 * p.2 := continuous_fst.matrix_mul continuous_snd
  have hc₁ := hmul₁.continuousAt.comp (hA₂.continuousAt.prodMk hi)
  have hc₂ := hmul₂.continuousAt.comp (hc₁.prodMk hA₃.continuousAt)
  exact (hA₁.continuousAt.sub hc₂).add continuousAt_const

/-- A common quadratic upper bound for the finite-horizon matrices gives a PSD
DARE solution as the limit of their zero-terminal-cost iteration. -/
theorem exists_dare_of_iterate_bounded (hQ : Q.PosSemidef) (hR : R.PosDef)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef)
    (hbound : ∀ k, iterate A B Q R k ≤ U) :
    ∃ P, P.PosSemidef ∧ dare A B Q R P ∧ Tendsto (iterate A B Q R) atTop (𝓝 P) := by
  obtain ⟨P, hP, hlim⟩ := tendsto_of_monotone_psd_bounded
    (iterate_mono hQ hR) (iterate_posSemidef hQ hR) hU hbound
  have hshift : Tendsto (fun k ↦ iterate A B Q R (k + 1)) atTop (𝓝 P) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hupdate : Tendsto (fun k ↦ iterate A B Q R (k + 1)) atTop (𝓝 (step A B Q R P)) :=
    (continuousAt_step hR hP).tendsto.comp hlim
  exact ⟨P, hP, tendsto_nhds_unique hshift hupdate, hlim⟩

/-- A feasible feedback-policy Lyapunov upper bound gives a DARE solution.
The bound may be a strict supersolution and need not solve a Riccati equation. -/
theorem exists_dare_of_feedback_bound (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K : Matrix (Fin m) (Fin n) ℝ) {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef)
    (hbound : Q + Kᵀ * R * K + (A + B * K)ᵀ * U * (A + B * K) ≤ U) :
    ∃ P, P.PosSemidef ∧ dare A B Q R P ∧ Tendsto (iterate A B Q R) atTop (𝓝 P) := by
  apply exists_dare_of_iterate_bounded hQ hR hU
  have hself : step A B Q R U ≤ U := (step_le_feedback hQ hR hU K).trans hbound
  intro k
  induction k with
  | zero => exact hU.nonneg
  | succ k ih =>
    exact (step_mono hQ hR (iterate_posSemidef hQ hR k) hU ih).trans hself

/-- The state feedback selected by minimization of the one-step cost. -/
noncomputable def gain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  -(R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A)

/-- The DARE Lyapunov equality written with the total-inverse feedback gain. -/
theorem dare_gain_lyapunov (hR : R.PosDef) (hP : P.PosSemidef) (h : dare A B Q R P) :
    let K := gain A B R P
    P = (A + B * K)ᵀ * P * (A + B * K) + Q + Kᵀ * R * K := by
  let _ := invertibleOfIsUnitDet (R + Bᵀ * P * B)
    ((isUnit_iff_isUnit_det _).mp (gram_posDef (B := B) hR hP).isUnit)
  simpa only [lqrOptimalGain, gain, invOf_eq_nonsing_inv] using
    lqr_lyapunov_decrease A B Q R P h

/-- Once the zero-initialized Riccati sequence tends to a stabilizing solution, the same
limit holds from every PSD start. The fixed-point feedback gives a decaying upper bound. -/
theorem tendsto_step_iterate_of_stabilizing_dare
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) (hD : dare A B Q R P)
    (hzero : Tendsto (iterate A B Q R) atTop (𝓝 P))
    (hstab : Tendsto (fun k : ℕ ↦ (A + B * gain A B R P) ^ k) atTop (𝓝 0))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    Tendsto (fun k ↦ (step A B Q R)^[k] S) atTop (𝓝 P) := by
  let W (k : ℕ) := (step A B Q R)^[k] S
  let K := gain A B R P
  let M := A + B * K
  let U (k : ℕ) := P + (M ^ k)ᵀ * S * M ^ k
  have hW (k : ℕ) : (W k).PosSemidef := by
    induction k with
    | zero => exact hS
    | succ k ih =>
      simp only [W, Function.iterate_succ_apply']
      exact step_posSemidef hQ hR ih
  have hU (k : ℕ) : (U k).PosSemidef :=
    hP.add (by simpa using hS.conjTranspose_mul_mul_same (M ^ k))
  have hlo (k : ℕ) : iterate A B Q R k ≤ W k := by
    induction k with
    | zero => exact hS.nonneg
    | succ k ih =>
      simp only [iterate, W, Function.iterate_succ_apply']
      exact step_mono hQ hR (iterate_posSemidef hQ hR k) (hW k) ih
  have hBell : Mᵀ * P * M + Q + Kᵀ * R * K = P :=
    (dare_gain_lyapunov hR hP hD).symm
  have hhi (k : ℕ) : W k ≤ U k := by
    induction k with
    | zero =>
      simpa [W, U] using (le_add_of_nonneg_left hP.nonneg : S ≤ P + S)
    | succ k ih =>
      simp only [W, Function.iterate_succ_apply']
      refine (step_mono hQ hR (hW k) (hU k) ih).trans
        ((step_le_feedback hQ hR (hU k) K).trans ?_)
      apply le_of_eq
      change Q + Kᵀ * R * K + Mᵀ * (P + (M ^ k)ᵀ * S * M ^ k) * M =
        P + (M ^ (k + 1))ᵀ * S * M ^ (k + 1)
      calc
        _ = (Mᵀ * P * M + Q + Kᵀ * R * K) + (M ^ (k + 1))ᵀ * S * M ^ (k + 1) := by
          simp only [pow_succ, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          abel
        _ = _ := by rw [hBell]
  have hulim : Tendsto U atTop (𝓝 P) := by
    have hc : Continuous (fun T : Matrix (Fin n) (Fin n) ℝ ↦ P + Tᵀ * S * T) :=
      continuous_const.add
        ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)
    simpa [Function.comp_def, U, M] using (hc.tendsto 0).comp hstab
  apply tendsto_of_quadForm (fun k ↦ (hW k).isHermitian) hP.isHermitian
  intro x
  have hc : Continuous (fun T : Matrix (Fin n) (Fin n) ℝ ↦ quadForm T x) := by
    unfold quadForm
    exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact ((hc.tendsto P).comp hzero).squeeze ((hc.tendsto P).comp hulim)
    (fun k ↦ (le_iff_quadForm (iterate_posSemidef hQ hR k).isHermitian (hW k).isHermitian).mp
      (hlo k) x)
    (fun k ↦ (le_iff_quadForm (hW k).isHermitian (hU k).isHermitian).mp (hhi k) x)

/-- If the state cost is positive definite, a PSD DARE solution yields a
strict Lyapunov inequality for its optimal feedback gain. -/
theorem dare_gain_strictLyapunov (hQ : Q.PosDef) (hR : R.PosDef)
    (hP : P.PosSemidef) (h : dare A B Q R P) :
    P.PosDef ∧ (P - (A + B * gain A B R P)ᵀ * P * (A + B * gain A B R P)).PosDef := by
  let K := gain A B R P
  change P.PosDef ∧ (P - (A + B * K)ᵀ * P * (A + B * K)).PosDef
  have hl := dare_gain_lyapunov hR hP h
  change P = (A + B * K)ᵀ * P * (A + B * K) + Q + Kᵀ * R * K at hl
  have hrk : (Kᵀ * R * K).PosSemidef := by
    simpa using hR.posSemidef.conjTranspose_mul_mul_same K
  have hmk : ((A + B * K)ᵀ * P * (A + B * K)).PosSemidef := by
    simpa using hP.conjTranspose_mul_mul_same (A + B * K)
  constructor
  · rw [hl]
    exact (hQ.posSemidef_add hmk).add_posSemidef hrk
  · have heq : P - (A + B * K)ᵀ * P * (A + B * K) = Q + Kᵀ * R * K := by
      nth_rw 1 [hl]
      abel
    rw [heq]
    exact hQ.add_posSemidef hrk

section Feedback

open scoped Matrix.Norms.Operator

private theorem quadForm_upper (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm M x ≤ (n : ℝ) * ‖M‖ * ‖x‖ ^ 2 := by
  have h (i : Fin n) : x i * (M *ᵥ x) i ≤ ‖x‖ * (‖M‖ * ‖x‖) := by
    calc
      _ ≤ ‖x i * (M *ᵥ x) i‖ := Real.le_norm_self _
      _ ≤ _ := by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm x i)
          ((norm_le_pi_norm (M *ᵥ x) i).trans (linfty_opNorm_mulVec M x))
          (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ∑ _i : Fin n, ‖x‖ * (‖M‖ * ‖x‖) := Finset.sum_le_sum fun i _ ↦ h i
    _ = _ := by simp; ring

private theorem norm_sq_le_quadForm_one (x : Fin n → ℝ) :
    ‖x‖ ^ 2 ≤ quadForm (1 : Matrix (Fin n) (Fin n) ℝ) x := by
  have hn : 0 ≤ quadForm (1 : Matrix (Fin n) (Fin n) ℝ) x :=
    quadForm_nonneg PosSemidef.one x
  have h : ‖x‖ ≤ Real.sqrt (quadForm (1 : Matrix (Fin n) (Fin n) ℝ) x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    have hi : x i * x i ≤ quadForm (1 : Matrix (Fin n) (Fin n) ℝ) x := by
      simp only [quadForm, one_mulVec, dotProduct]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
    rw [← Real.sq_sqrt hn] at hi
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by simpa [sq] using hi)
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [Real.sq_sqrt hn] at this

private theorem feedbackGramian_telescope (M : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    let W := ∑ k ∈ Finset.range N, (M ^ k)ᵀ * M ^ k
    W - Mᵀ * W * M = 1 - (M ^ N)ᵀ * M ^ N := by
  dsimp only
  induction N with
  | zero => simp
  | succ k ih =>
    let S := ∑ j ∈ Finset.range k, (M ^ j)ᵀ * M ^ j
    rw [Finset.sum_range_succ, Matrix.mul_add, Matrix.add_mul]
    change S + (M ^ k)ᵀ * M ^ k - (Mᵀ * S * M + Mᵀ * ((M ^ k)ᵀ * M ^ k) * M) = _
    have hs : Mᵀ * ((M ^ k)ᵀ * M ^ k) * M = (M ^ (k + 1))ᵀ * M ^ (k + 1) := by
      rw [pow_succ, transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hs, show S + (M ^ k)ᵀ * M ^ k -
      (Mᵀ * S * M + (M ^ (k + 1))ᵀ * M ^ (k + 1)) =
      (S - Mᵀ * S * M) + ((M ^ k)ᵀ * M ^ k - (M ^ (k + 1))ᵀ * M ^ (k + 1)) by abel,
      show S - Mᵀ * S * M = 1 - (M ^ k)ᵀ * M ^ k from ih]
    abel

/-- A feedback whose closed-loop matrix powers tend to zero has an explicit
quadratic policy-cost upper bound. The proof uses a finite block whose final
transition is small, so no Riccati solution or infinite sum is an input. -/
theorem exists_feedback_bound_of_tendsto_pow (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (hstab : Tendsto (fun k : ℕ ↦ (A + B * K) ^ k) atTop (𝓝 0)) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, U.PosSemidef ∧
      Q + Kᵀ * R * K + (A + B * K)ᵀ * U * (A + B * K) ≤ U := by
  let M := A + B * K
  let QK := Q + Kᵀ * R * K
  have hQK : QK.PosSemidef := hQ.add (by simpa using hR.conjTranspose_mul_mul_same K)
  have he : 0 < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
  have hn : Tendsto (fun k : ℕ ↦ ‖M ^ k‖) atTop (𝓝 0) := by
    simpa [M] using hstab.norm
  obtain ⟨N, hN⟩ := (hn.eventually_lt_const he).exists
  have hN' : ‖M ^ N‖ * (2 * ((n : ℝ) + 1)) < 1 :=
    (lt_div_iff₀ (by positivity)).mp hN
  have hN₁ : ‖M ^ N‖ ≤ 1 := by
    have := mul_nonneg (norm_nonneg (M ^ N)) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hN₂ : (n : ℝ) * ‖M ^ N‖ ^ 2 ≤ 1 / 2 := by
    calc
      _ ≤ (n : ℝ) * ‖M ^ N‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [mul_nonneg (norm_nonneg (M ^ N)) (sub_nonneg.mpr hN₁)]
      _ ≤ 1 / 2 := by linarith [norm_nonneg (M ^ N)]
  let W := ∑ k ∈ Finset.range N, (M ^ k)ᵀ * M ^ k
  let s : ℝ := 2 * (n : ℝ) * ‖QK‖
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hW : W.PosSemidef := by
    exact posSemidef_sum _ fun k _ ↦ by
      have hOne : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := PosSemidef.one
      simpa using hOne.conjTranspose_mul_mul_same (M ^ k)
  have hU : (s • W).PosSemidef := hW.smul hs
  refine ⟨s • W, hU, ?_⟩
  change QK + Mᵀ * (s • W) * M ≤ s • W
  have hL : (QK + Mᵀ * (s • W) * M).PosSemidef :=
    hQK.add (by simpa using hU.conjTranspose_mul_mul_same M)
  apply (le_iff_quadForm hL.isHermitian hU.isHermitian).2
  intro x
  have hterm : quadForm (1 : Matrix (Fin n) (Fin n) ℝ) (M ^ N *ᵥ x) ≤ ‖x‖ ^ 2 / 2 := by
    calc
      _ ≤ (n : ℝ) * ‖M ^ N *ᵥ x‖ ^ 2 := by
        let y := M ^ N *ᵥ x
        rw [quadForm, one_mulVec]
        calc
          _ ≤ ∑ _i : Fin n, ‖y‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            rw [← sq, ← sq_abs (y i), ← Real.norm_eq_abs]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
          _ = _ := by simp [y]
      _ ≤ (n : ℝ) * (‖M ^ N‖ * ‖x‖) ^ 2 := by
        gcongr
        exact linfty_opNorm_mulVec _ _
      _ = ((n : ℝ) * ‖M ^ N‖ ^ 2) * ‖x‖ ^ 2 := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hN₂ (sq_nonneg ‖x‖)]
  have heq : quadForm W x - quadForm W (M *ᵥ x) =
      quadForm (1 : Matrix (Fin n) (Fin n) ℝ) x -
        quadForm (1 : Matrix (Fin n) (Fin n) ℝ) (M ^ N *ᵥ x) := by
    rw [quadForm_mulVec, ← quadForm_sub, quadForm_mulVec, ← quadForm_sub,
      mul_one, feedbackGramian_telescope M N]
  have hbound : ‖x‖ ^ 2 / 2 ≤ quadForm W x - quadForm W (M *ᵥ x) := by
    linarith [norm_sq_le_quadForm_one x]
  have hc : quadForm QK x ≤ s * (quadForm W x - quadForm W (M *ᵥ x)) := by
    calc
      _ ≤ (n : ℝ) * ‖QK‖ * ‖x‖ ^ 2 := quadForm_upper _ _
      _ = s * (‖x‖ ^ 2 / 2) := by dsimp [s]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound hs
  rw [quadForm_add, ← quadForm_mulVec, quadForm_smul_left, quadForm_smul_left]
  linarith

end Feedback

/-- A stabilizing feedback in the matrix-power sense gives a PSD DARE
solution and convergence of the zero-terminal-cost finite-horizon sequence. -/
theorem exists_dare_of_stabilizing_feedback (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (hstab : Tendsto (fun k : ℕ ↦ (A + B * K) ^ k) atTop (𝓝 0)) :
    ∃ P, P.PosSemidef ∧ dare A B Q R P ∧ Tendsto (iterate A B Q R) atTop (𝓝 P) := by
  obtain ⟨U, hU, hbound⟩ := exists_feedback_bound_of_tendsto_pow hQ hR.posSemidef K hstab
  exact exists_dare_of_feedback_bound hQ hR K hU hbound

/-- A strict quadratic Lyapunov inequality forces the matrix powers to vanish. -/
theorem tendsto_pow_zero_of_strictLyapunov {M P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (h : (P - Mᵀ * P * M).PosDef) :
    Tendsto (fun k : ℕ ↦ M ^ k) atTop (𝓝 0) := by
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨c, hc, hc₁, hr⟩ := exists_factor hP hP h hn
    obtain ⟨a, ha, hnorm⟩ := exists_coercive_quadForm hP hn
    have hvec (x : Fin n → ℝ) : Tendsto (fun k : ℕ ↦ M ^ k *ᵥ x) atTop (𝓝 0) := by
      have hquad (k : ℕ) : ‖M ^ k *ᵥ x‖ ^ 2 ≤ c ^ k * (quadForm P x / a) := by
        have hprod := (hnorm (M ^ k *ᵥ x)).trans (quadForm_pow_mulVec_le hc hr k x)
        rw [← mul_div_assoc]
        apply (le_div_iff₀ ha).2
        simpa [mul_comm] using hprod
      have hm : Tendsto (fun k : ℕ ↦ Real.sqrt (c ^ k * (quadForm P x / a))) atTop (𝓝 0) := by
        have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc₁).mul_const (quadForm P x / a)
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hm
      exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg (pow_nonneg hc k)
        (div_nonneg (quadForm_nonneg hP.posSemidef x) ha.le))).2 (hquad k)
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hj := ((continuous_apply i).tendsto (0 : Fin n → ℝ)).comp (hvec (Pi.single j 1))
    simpa [Function.comp_def, mulVec_single_one, col_apply] using hj
  · have he : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    exact (he.false i).elim

/-- Positive definite state and control costs yield a stabilizing DARE solution
whenever the plant has some feedback with vanishing closed-loop powers. -/
theorem exists_stabilizing_dare_of_posDef (hQ : Q.PosDef) (hR : R.PosDef)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (hstab : Tendsto (fun k : ℕ ↦ (A + B * K) ^ k) atTop (𝓝 0)) :
    ∃ P, P.PosDef ∧ dare A B Q R P ∧ Tendsto (iterate A B Q R) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ ↦ (A + B * gain A B R P) ^ k) atTop (𝓝 0) := by
  obtain ⟨P, hP, hD, hlim⟩ := exists_dare_of_stabilizing_feedback hQ.posSemidef hR K hstab
  obtain ⟨hP', hdec⟩ := dare_gain_strictLyapunov hQ hR hP hD
  exact ⟨P, hP', hD, hlim, tendsto_pow_zero_of_strictLyapunov hP' hdec⟩

/-- A Schur feedback in the complex spectrum gives a stabilizing DARE solution
for positive definite state and control costs. -/
theorem exists_stabilizing_dare_of_schur_feedback (hQ : Q.PosDef) (hR : R.PosDef)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (hstab : spectralRadius ℂ (RingHom.mapMatrix (algebraMap ℝ ℂ) (A + B * K)) < 1) :
    ∃ P, P.PosDef ∧ dare A B Q R P ∧ Tendsto (iterate A B Q R) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ ↦ (A + B * gain A B R P) ^ k) atTop (𝓝 0) :=
  exists_stabilizing_dare_of_posDef hQ hR K
    (tendsto_realMatrix_pow_zero_of_spectralRadius_lt_one _ hstab)

/-- A PSD solution of the DARE lies below every PSD solution whose optimal
feedback powers vanish. The proof compares their Bellman identities along the
latter feedback and takes the infinite-horizon limit. -/
theorem dare_le_stabilizing {T : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hT : T.PosSemidef)
    (hDP : dare A B Q R P) (hDT : dare A B Q R T)
    (hstab : Tendsto (fun k : ℕ ↦ (A + B * gain A B R T) ^ k) atTop (𝓝 0)) :
    P ≤ T := by
  let K := gain A B R T
  let M := A + B * K
  have hBell (x : Fin n → ℝ) :
      quadForm T x = quadForm Q x + quadForm R (K *ᵥ x) + quadForm T (M *ᵥ x) := by
    have H := dare_gain_lyapunov hR hT hDT
    change T = Mᵀ * T * M + Q + Kᵀ * R * K at H
    conv_lhs => rw [H]
    rw [quadForm_add, quadForm_add, ← quadForm_mulVec, ← quadForm_mulVec_rect]
    ring
  have hsub (x : Fin n → ℝ) : quadForm (P - T) x ≤ quadForm (P - T) (M *ᵥ x) := by
    have hm := (step_min (A := A) (B := B) (Q := Q) hR hP x).1 (K *ᵥ x)
    change P = step A B Q R P at hDP
    rw [← hDP, Matrix.mulVec_mulVec, ← Matrix.add_mulVec] at hm
    simp only [quadForm_sub]
    change _ ≤ quadForm P (M *ᵥ x) - quadForm T (M *ᵥ x)
    linarith [hBell x]
  apply (le_iff_quadForm hP.isHermitian hT.isHermitian).2
  intro x
  have hiter (k : ℕ) : quadForm (P - T) x ≤ quadForm (P - T) (M ^ k *ᵥ x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact ih.trans (hsub _)
  have hc : Continuous (fun S : Matrix (Fin n) (Fin n) ℝ ↦ quadForm (P - T) (S *ᵥ x)) :=
    (quadForm_continuous _).comp (continuous_id.matrix_mulVec continuous_const)
  have hlim : Tendsto (fun k : ℕ ↦ quadForm (P - T) (M ^ k *ᵥ x)) atTop (𝓝 0) := by
    simpa [Function.comp_def, M] using (hc.tendsto 0).comp hstab
  exact sub_nonpos.mp (by simpa only [quadForm_sub] using ge_of_tendsto' hlim hiter)

/-- If both PSD DARE solutions stabilize their own feedback, they coincide. -/
theorem stabilizing_dare_unique {T : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hT : T.PosSemidef)
    (hDP : dare A B Q R P) (hDT : dare A B Q R T)
    (hstabP : Tendsto (fun k : ℕ ↦ (A + B * gain A B R P) ^ k) atTop (𝓝 0))
    (hstabT : Tendsto (fun k : ℕ ↦ (A + B * gain A B R T) ^ k) atTop (𝓝 0)) :
    P = T :=
  le_antisymm (dare_le_stabilizing hR hP hT hDP hDT hstabT)
    (dare_le_stabilizing hR hT hP hDT hDP hstabP)

end DiscreteLQR

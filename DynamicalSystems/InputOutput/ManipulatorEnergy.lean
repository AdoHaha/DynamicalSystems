/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.Matrix.Basic
public import DynamicalSystems.InputOutput.Dissipative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Manipulator energy balance

The derivative of the inertia matrix determines the Coriolis and centrifugal
vector. Its power cancels the inertia derivative in the kinetic energy rate,
leaving the power supplied by the applied generalized force.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise

namespace Manipulator

variable {n : ℕ}

/-- Coordinate form of the gradient of a scalar differential. -/
def gradientVector (dV : (Fin n → ℝ) →L[ℝ] ℝ) : Fin n → ℝ :=
  fun i ↦ dV (Pi.single i 1)

private theorem sum_coordinate_smul (v : Fin n → ℝ) :
    (∑ i, v i • (Pi.single i 1 : Fin n → ℝ)) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]

theorem dotProduct_gradientVector (v : Fin n → ℝ) (dV : (Fin n → ℝ) →L[ℝ] ℝ) :
    v ⬝ᵥ gradientVector dV = dV v := by
  calc
    v ⬝ᵥ gradientVector dV = dV (∑ i, v i • (Pi.single i 1 : Fin n → ℝ)) := by
      simp [dotProduct, gradientVector, map_sum, map_smul]
    _ = dV v := by rw [sum_coordinate_smul]

/-- The Christoffel velocity term, written as `DM[v] v` minus half the
configuration gradient of `vᵀ M v`. -/
def coriolisVector (dM : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  dM v *ᵥ v - (1 / 2 : ℝ) • fun i ↦ v ⬝ᵥ (dM (Pi.single i 1) *ᵥ v)

/-- The Coriolis and centrifugal term leaves precisely half the inertia-rate power. -/
theorem dotProduct_coriolisVector
    (dM : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ coriolisVector dM v = (v ⬝ᵥ (dM v *ᵥ v)) / 2 := by
  have h : (v ⬝ᵥ (fun i ↦ v ⬝ᵥ (dM (Pi.single i 1) *ᵥ v))) = v ⬝ᵥ (dM v *ᵥ v) := by
    have hM : dM v = dM (∑ i, v i • (Pi.single i 1 : Fin n → ℝ)) := by
      rw [sum_coordinate_smul]
    nth_rw 1 [hM]
    simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul]
    rfl
  rw [coriolisVector, dotProduct_sub, dotProduct_smul, h]
  simp only [smul_eq_mul]
  ring

/-- Mechanical storage is kinetic plus potential energy. -/
def energy (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) : ℝ :=
  (v ⬝ᵥ (M q *ᵥ v)) / 2 + V q

/-- Positive semidefinite inertia and nonnegative potential give nonnegative storage. -/
theorem energy_nonneg {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {V : (Fin n → ℝ) → ℝ} {q v : Fin n → ℝ} (hM : (M q).PosSemidef) (hV : 0 ≤ V q) :
    0 ≤ energy M V q v := by
  have hK : 0 ≤ v ⬝ᵥ (M q *ᵥ v) := by simpa using hM.dotProduct_mulVec_nonneg v
  exact add_nonneg (div_nonneg hK (by norm_num)) hV

private theorem hasDerivAt_quadraticForm
    {N : ℝ → Matrix (Fin n) (Fin n) ℝ} {v : ℝ → Fin n → ℝ}
    {dN : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {t : ℝ}
    (hN : HasDerivAt N dN t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s ↦ v s ⬝ᵥ (N s *ᵥ v s))
      (a ⬝ᵥ (N t *ᵥ v t) + v t ⬝ᵥ (dN *ᵥ v t) + v t ⬝ᵥ (N t *ᵥ a)) t := by
  have entry (i j : Fin n) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hN i) j
  have component (i : Fin n) := hasDerivAt_pi.mp hv i
  have row (i : Fin n) : HasDerivAt (fun s ↦ (N s *ᵥ v s) i)
      ((dN *ᵥ v t) i + (N t *ᵥ a) i) t := by
    simpa only [mulVec, dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ (entry i j).mul (component j))
  simpa only [dotProduct, Pi.mul_apply, mul_add, Finset.sum_add_distrib, add_assoc] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (component i).mul (row i))

/-- Along the forced manipulator equation, the mechanical energy derivative
is the applied force paired with the joint velocity. -/
theorem hasDerivAt_energy_of_dynamics
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {V : (Fin n → ℝ) → ℝ}
    {q v : ℝ → Fin n → ℝ} {t : ℝ} {a f : Fin n → ℝ}
    {dM : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ} {dV : (Fin n → ℝ) →L[ℝ] ℝ}
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t)
    (hM : HasFDerivAt M dM (q t)) (hV : HasFDerivAt V dV (q t)) (hMt : (M (q t))ᵀ = M (q t))
    (hf : M (q t) *ᵥ a + coriolisVector dM (v t) + gradientVector dV = f) :
    HasDerivAt (fun s ↦ energy M V (q s) (v s)) (v t ⬝ᵥ f) t := by
  have hsym : a ⬝ᵥ (M (q t) *ᵥ v t) = v t ⬝ᵥ (M (q t) *ᵥ a) := by
    have heq : v t ᵥ* M (q t) = M (q t) *ᵥ v t := by
      simpa only [hMt] using vecMul_transpose (M (q t)) (v t)
    rw [dotProduct_comm a, dotProduct_mulVec (v t), heq]
  have hpower := congrArg (fun w ↦ v t ⬝ᵥ w) hf
  simp only [dotProduct_add, dotProduct_coriolisVector, dotProduct_gradientVector] at hpower
  convert ((hasDerivAt_quadraticForm (hM.comp_hasDerivAt t hq) hv).div_const 2).add
    (hV.comp_hasDerivAt t hq) using 1
  · rfl
  · change v t ⬝ᵥ f =
      (a ⬝ᵥ (M (q t) *ᵥ v t) + v t ⬝ᵥ (dM (v t) *ᵥ v t) + v t ⬝ᵥ (M (q t) *ᵥ a)) / 2 + dV (v t)
    rw [← hpower, hsym]
    ring

/-- Over a time interval the work equals the increase in mechanical storage.
In particular, nonnegative terminal storage gives a lower bound on supplied work. -/
theorem integral_forcePower_ge_neg_energy
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {V : (Fin n → ℝ) → ℝ}
    {q v a f : ℝ → Fin n → ℝ} {s t : ℝ} (hst : s ≤ t)
    (dM : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (dV : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (hq : ∀ r ∈ Icc s t, HasDerivAt q (v r) r) (hv : ∀ r ∈ Icc s t, HasDerivAt v (a r) r)
    (hM : ∀ r ∈ Icc s t, HasFDerivAt M (dM (q r)) (q r))
    (hV : ∀ r ∈ Icc s t, HasFDerivAt V (dV (q r)) (q r))
    (hMt : ∀ r ∈ Icc s t, (M (q r))ᵀ = M (q r))
    (hf : ∀ r ∈ Icc s t,
      M (q r) *ᵥ a r + coriolisVector (dM (q r)) (v r) + gradientVector (dV (q r)) = f r)
    (hint : IntervalIntegrable (fun r ↦ v r ⬝ᵥ f r) volume s t)
    (hE : 0 ≤ energy M V (q t) (v t)) :
    (∫ r in s..t, v r ⬝ᵥ f r) = energy M V (q t) (v t) - energy M V (q s) (v s) ∧
      -energy M V (q s) (v s) ≤ ∫ r in s..t, v r ⬝ᵥ f r := by
  have hbalance := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ energy M V (q r) (v r)) (f' := fun r ↦ v r ⬝ᵥ f r)
    (by
      rw [uIcc_of_le hst]
      intro r hr
      exact hasDerivAt_energy_of_dynamics (hq r hr) (hv r hr)
        (hM r hr) (hV r hr) (hMt r hr) (hf r hr))
    hint
  exact ⟨hbalance, by rw [hbalance]; linarith⟩

/-- Uniform work lower bounds on the admitted force-velocity traces give
dissipativity in the input-output convention using negative supplied power. -/
theorem isDissipativeWith_of_work_bound {ι : Type*} {s : ℝ} {last : ι → ℝ}
    (htime : ∀ i, s ≤ last i) (storageBound : ℝ)
    (R : SetRel (ℝ → Fin n → ℝ) (ℝ → Fin n → ℝ))
    (admissible : (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → Prop)
    (hwork : ∀ i ⦃f v⦄, admissible f v ∧ (f, v) ∈ R →
      -storageBound ≤ ∫ t in s..last i, v t ⬝ᵥ f t) :
    SetRel.IsDissipativeWith (fun f v ↦ -(v ⬝ᵥ f))
      (s := fun i ↦ Ioc s (last i)) R (-storageBound) admissible := by
  intro i _ f v hv
  have h := hwork i hv
  rw [intervalIntegral.integral_of_le (htime i)] at h
  simpa only [integral_neg] using neg_le_neg h

end Manipulator

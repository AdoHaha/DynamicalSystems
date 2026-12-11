/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Stability.Comparison
import DynamicalSystems.Mathlib.Analysis.ODE.GlobalExistenceLinear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative slow–fast reduction

The fast comparison uses a scalar Lyapunov function for the moving fast error.
The slow comparison integrates the decaying initial layer to obtain a bound of
order proportional to the perturbation parameter, even with initial fast mismatch.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace SlowFast

/-- The boundary-layer estimate with an initial transient and a constant forcing bound. -/
def fastBound (rate bias initial t : ℝ) : ℝ :=
  initial * Real.exp (-rate * t) + bias

private theorem sqrt_energy_le_fastBound {T a b : ℝ}
    (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 ≤ b) {V V' : ℝ → ℝ}
    (hV : ∀ s ∈ Icc 0 T, HasDerivAt V (V' s) s)
    (hnonneg : ∀ s ∈ Icc 0 T, 0 ≤ V s)
    (hderiv : ∀ s ∈ Icc 0 T, V' s ≤ -2 * a * V s + 2 * b * Real.sqrt (V s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.sqrt (V t) ≤ fastBound a (b / a) (Real.sqrt (V 0)) t := by
  let B := fastBound a (b / a) (Real.sqrt (V 0))
  have hB (s : ℝ) : HasDerivAt B (-a * B s + b) s := by
    change HasDerivAt (fun r ↦ Real.sqrt (V 0) * Real.exp (-a * r) + b / a)
      (-a * B s + b) s
    have he : HasDerivAt (fun r ↦ Real.exp (-a * r)) (Real.exp (-a * s) * -a) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).exp
    convert (he.const_mul (Real.sqrt (V 0))).add_const (b / a) using 1
    dsimp [B, fastBound]
    field_simp [ne_of_gt ha]
    ring
  have hB₀ (s : ℝ) : 0 ≤ B s := by
    dsimp [B, fastBound]
    positivity
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let Bδ (s : ℝ) := B s + δ
  have hpos (s : ℝ) : 0 < Bδ s := add_pos_of_nonneg_of_pos (hB₀ s) hδ
  have hBδ (s : ℝ) : HasDerivAt (fun r ↦ Bδ r ^ 2)
      (2 * Bδ s * (-a * B s + b)) s := by
    convert ((hB s).add_const δ).pow 2 using 1
    simp [Bδ, pow_one]
  have hinitial : V 0 ≤ Bδ 0 ^ 2 := by
    have hs := Real.sq_sqrt (hnonneg 0 ⟨le_rfl, hT⟩)
    have h : Real.sqrt (V 0) ≤ Bδ 0 := by
      simp [Bδ, B, fastBound]
      linarith [div_nonneg hb ha.le]
    nlinarith [Real.sqrt_nonneg (V 0), hpos 0]
  have hsq := image_le_of_deriv_right_lt_deriv_boundary
    (f := V) (f' := V') (B := fun s ↦ Bδ s ^ 2)
    (fun s hs ↦ (hV s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hV s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    hinitial hBδ (fun s hs hhit ↦ by
      have h := hderiv s ⟨hs.1, hs.2.le⟩
      rw [hhit, Real.sqrt_sq (hpos s).le] at h
      refine h.trans_lt ?_
      have hgap : 0 < 2 * a * δ * Bδ s :=
        mul_pos (mul_pos (mul_pos (by norm_num) ha) hδ) (hpos s)
      calc
        _ < (-2 * a * Bδ s ^ 2 + 2 * b * Bδ s) + 2 * a * δ * Bδ s :=
          lt_add_of_pos_right _ hgap
        _ = _ := by dsimp [Bδ]; ring)
    ht
  exact (Real.sqrt_le_iff).mpr ⟨(hpos t).le, hsq⟩

/-- Primitive of the forcing in the slow-error equation. The exponential part comes
from the initial layer of the fast system. -/
def slowForcingIntegral (rate transient steady t : ℝ) : ℝ :=
  transient / rate * (1 - Real.exp (-rate * t)) + steady * t

private theorem norm_le_exp_mul_integrated_forcing {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T L a p q : ℝ} (hL : 0 ≤ L) (ha : 0 < a) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {u u' : ℝ → E} (hu : ∀ s ∈ Icc 0 T, HasDerivAt u (u' s) s)
    (hdu : ∀ s ∈ Icc 0 T, ‖u' s‖ ≤ L * ‖u s‖ + fastBound a q p s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖u t‖ ≤ Real.exp (L * t) * (‖u 0‖ + slowForcingIntegral a p q t) := by
  let A (s : ℝ) := ‖u 0‖ + slowForcingIntegral a p q s
  have hA (s : ℝ) : HasDerivAt A (fastBound a q p s) s := by
    change HasDerivAt
      (fun r ↦ ‖u 0‖ + (p / a * (1 - Real.exp (-a * r)) + q * r))
      (fastBound a q p s) s
    have he : HasDerivAt (fun r ↦ Real.exp (-a * r)) (Real.exp (-a * s) * -a) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).exp
    have h := (((hasDerivAt_const s (1 : ℝ)).fun_sub he).const_mul (p / a)).fun_add
      ((hasDerivAt_id s).const_mul q)
    convert h.const_add ‖u 0‖ using 1
    · rfl
    · unfold fastBound
      field_simp [ne_of_gt ha]
      ring
  refine le_of_forall_pos_le_add fun d hd ↦ ?_
  -- Scale the strict barrier by its value at the final time.
  let δ := d / Real.exp ((L + 1) * t)
  have hδ : 0 < δ := div_pos hd (Real.exp_pos _)
  let B (s : ℝ) := Real.exp (L * s) * A s + δ * Real.exp ((L + 1) * s)
  have hB (s : ℝ) : HasDerivAt B
      (L * B s + Real.exp (L * s) * fastBound a q p s +
        δ * Real.exp ((L + 1) * s)) s := by
    have h := ((((hasDerivAt_id s).const_mul L).exp).fun_mul (hA s)).fun_add
      ((((hasDerivAt_id s).const_mul (L + 1)).exp).const_mul δ)
    convert h using 1
    · rfl
    · simp only [B, id_eq, mul_one]
      ring
  have h := image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (f := u) (f' := u') (B := B)
    (fun s hs ↦ (hu s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hu s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (by simpa [B, A, slowForcingIntegral] using hδ.le) hB
    (fun s hs hhit ↦ by
      have hf : 0 ≤ fastBound a q p s := by
        unfold fastBound
        positivity
      have hmul := le_mul_of_one_le_left hf (Real.one_le_exp (mul_nonneg hL hs.1))
      have hmargin : 0 < δ * Real.exp ((L + 1) * s) := by positivity
      rw [← hhit]
      linarith [hdu s ⟨hs.1, hs.2.le⟩])
    ht
  have hscaled : δ * Real.exp ((L + 1) * t) = d :=
    div_mul_cancel₀ _ (Real.exp_ne_zero _)
  exact h.trans_eq (by rw [show B t = Real.exp (L * t) * A t + δ * Real.exp ((L + 1) * t)
    from rfl, hscaled])

/-- A singularly perturbed system with a specified root of the frozen fast equation. -/
structure Model (E F : Type*) [Zero F] where
  /-- The slow vector field, with arguments time, slow state, fast state and parameter. -/
  slow : ℝ → E → F → ℝ → E
  /-- The fast vector field before division by the perturbation parameter. -/
  fast : ℝ → E → F → ℝ → F
  /-- The fast equilibrium as a function of time and slow state. -/
  equilibrium : ℝ × E → F
  /-- Setting the parameter to zero and the fast state to the equilibrium annuls the fast field. -/
  equilibrium_root (t : ℝ) (x : E) : fast t x (equilibrium (t, x)) 0 = 0

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The reduced slow equation on the fast-equilibrium graph. -/
def Model.reducedField (S : Model E F) (t : ℝ) (x : E) : E :=
  S.slow t x (S.equilibrium (t, x)) 0

/-- The actual field for a fixed positive perturbation parameter. -/
def Model.fullField (S : Model E F) (ε t : ℝ) (p : E × F) : E × F :=
  (S.slow t p.1 p.2 ε, ε⁻¹ • S.fast t p.1 p.2 ε)

/-- Displacement from the fast equilibrium along the actual slow trajectory. -/
def Model.fastError (S : Model E F) (x : ℝ → E) (z : ℝ → F) (t : ℝ) : F :=
  z t - S.equilibrium (t, x t)

omit [NormedSpace ℝ F] in
private theorem fast_tracking_of_energy {T ε a b lower upper : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (ha : 0 < a) (hb : 0 ≤ b)
    (hlower : 0 < lower) (hupper : 0 < upper) {e : ℝ → F} {V dV : ℝ → ℝ}
    (hV : ∀ s ∈ Icc 0 T, HasDerivAt V (dV s) s)
    (hsandwich : ∀ s ∈ Icc 0 T, lower * ‖e s‖ ^ 2 ≤ V s ∧ V s ≤ upper * ‖e s‖ ^ 2)
    (hineq : ∀ s ∈ Icc 0 T, dV s ≤ -2 * (a / ε) * V s + 2 * b * Real.sqrt (V s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖e t‖ ≤ fastBound (a / ε) (ε * (b / a / Real.sqrt lower))
      (Real.sqrt upper / Real.sqrt lower * ‖e 0‖) t := by
  have hnonneg (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ V s :=
    (mul_nonneg hlower.le (sq_nonneg _)).trans (hsandwich s hs).1
  have hsl : 0 < Real.sqrt lower := Real.sqrt_pos.2 hlower
  have hlim := sqrt_energy_le_fastBound hT (div_pos ha hε) hb hV hnonneg hineq ht
  have htLower : ‖e t‖ * Real.sqrt lower ≤ Real.sqrt (V t) := by
    calc
      _ = Real.sqrt (lower * ‖e t‖ ^ 2) := by
        rw [Real.sqrt_mul hlower.le, Real.sqrt_sq (norm_nonneg _), mul_comm]
      _ ≤ _ := Real.sqrt_le_sqrt (hsandwich t ht).1
  have h0Upper : Real.sqrt (V 0) ≤ Real.sqrt upper * ‖e 0‖ := by
    calc
      _ ≤ Real.sqrt (upper * ‖e 0‖ ^ 2) := Real.sqrt_le_sqrt (hsandwich 0 ⟨le_rfl, hT⟩).2
      _ = _ := by rw [Real.sqrt_mul hupper.le, Real.sqrt_sq (norm_nonneg _)]
  refine ((le_div_iff₀ hsl).mpr htLower).trans ?_
  calc
    _ ≤ (Real.sqrt upper * ‖e 0‖ * Real.exp (-(a / ε) * t) + b / (a / ε)) /
        Real.sqrt lower := by
      gcongr
      exact hlim.trans (add_le_add (mul_le_mul_of_nonneg_right h0Upper
        (Real.exp_nonneg _)) (le_refl _))
    _ = _ := by
      unfold fastBound
      field_simp [ne_of_gt ha, ne_of_gt hε, ne_of_gt hsl]

/-- Quadratic energy bounds and fast dissipation along a candidate full trajectory.
The slow derivative of the energy accounts for variation in both time and slow state. -/
structure FastLyapunovCertificate (S : Model E F) (x : ℝ → E) (z : ℝ → F)
    (T ε : ℝ) where
  lower : ℝ
  upper : ℝ
  decay : ℝ
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  decay_pos : 0 < decay
  slowEnergyDrift : ℝ≥0
  fastEnergyGradient : ℝ≥0
  fastParameterLipschitz : ℝ≥0
  equilibriumSpeed : ℝ≥0
  energy : ℝ × E × F → ℝ
  energyDerivative : ℝ × E × F → (ℝ × E × F →L[ℝ] ℝ)
  equilibriumDerivative : ℝ × E → (ℝ × E →L[ℝ] F)
  energy_hasFDerivAt (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasFDerivAt energy (energyDerivative (t, x t, S.fastError x z t))
      (t, x t, S.fastError x z t)
  equilibrium_hasFDerivAt (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasFDerivAt S.equilibrium (equilibriumDerivative (t, x t)) (t, x t)
  sandwich (t : ℝ) (ht : t ∈ Icc 0 T) :
    lower * ‖S.fastError x z t‖ ^ 2 ≤ energy (t, x t, S.fastError x z t) ∧
      energy (t, x t, S.fastError x z t) ≤ upper * ‖S.fastError x z t‖ ^ 2
  frozen_dissipation (t : ℝ) (ht : t ∈ Icc 0 T) :
    energyDerivative (t, x t, S.fastError x z t) (0, 0, S.fast t (x t) (z t) 0) ≤
      -decay * ‖S.fastError x z t‖ ^ 2
  slow_energy_drift (t : ℝ) (ht : t ∈ Icc 0 T) :
    energyDerivative (t, x t, S.fastError x z t) (1, S.slow t (x t) (z t) ε, 0) ≤
      slowEnergyDrift * ‖S.fastError x z t‖ ^ 2
  fast_energy_gradient (t : ℝ) (ht : t ∈ Icc 0 T) (v : F) :
    energyDerivative (t, x t, S.fastError x z t) (0, 0, v) ≤
      fastEnergyGradient * ‖S.fastError x z t‖ * ‖v‖
  fast_parameter_bound (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖S.fast t (x t) (z t) ε - S.fast t (x t) (z t) 0‖ ≤ ε * fastParameterLipschitz
  equilibrium_speed_bound (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖equilibriumDerivative (t, x t) (1, S.slow t (x t) (z t) ε)‖ ≤ equilibriumSpeed

namespace FastLyapunovCertificate

variable {S : Model E F} {x : ℝ → E} {z : ℝ → F} {T ε : ℝ}

/-- Exponential decay rate in the fast time variable. -/
def rate (B : FastLyapunovCertificate S x z T ε) : ℝ := B.decay / (4 * B.upper)

theorem rate_pos (B : FastLyapunovCertificate S x z T ε) : 0 < B.rate := by
  unfold rate
  exact div_pos B.decay_pos (mul_pos (by norm_num) B.upper_pos)

/-- Initial-layer size from the quadratic energy sandwich. -/
def initialLayer (B : FastLyapunovCertificate S x z T ε) : ℝ :=
  Real.sqrt B.upper / Real.sqrt B.lower * ‖S.fastError x z 0‖

private def forcing (B : FastLyapunovCertificate S x z T ε) : ℝ :=
  B.fastEnergyGradient * ((B.fastParameterLipschitz : ℝ) + B.equilibriumSpeed) /
    (2 * Real.sqrt B.lower)

/-- Coefficient of the persistent order-ε fast tracking error. -/
def bias (B : FastLyapunovCertificate S x z T ε) : ℝ :=
  B.fastEnergyGradient * ((B.fastParameterLipschitz : ℝ) + B.equilibriumSpeed) /
    (2 * Real.sqrt B.lower) / B.rate / Real.sqrt B.lower

theorem initialLayer_nonneg (B : FastLyapunovCertificate S x z T ε) : 0 ≤ B.initialLayer := by
  unfold initialLayer
  positivity

theorem bias_nonneg (B : FastLyapunovCertificate S x z T ε) : 0 ≤ B.bias := by
  have := B.rate_pos
  unfold bias
  positivity

/-- Fast decay and tracking of the moving equilibrium follow from the frozen fast
energy inequalities and the actual coupled equations. -/
theorem fast_tracking (B : FastLyapunovCertificate S x z T ε) (hε : 0 < ε)
    (hsmall : 2 * ε * B.slowEnergyDrift ≤ B.decay)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (S.slow t (x t) (z t) ε) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (ε⁻¹ • S.fast t (x t) (z t) ε) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖S.fastError x z t‖ ≤ fastBound (B.rate / ε) (ε * B.bias) B.initialLayer t := by
  let e := S.fastError x z
  let p (s : ℝ) : ℝ × E × F := (s, x s, e s)
  let f (s : ℝ) := S.slow s (x s) (z s) ε
  let g (s : ℝ) := S.fast s (x s) (z s) 0
  let D (s : ℝ) := B.equilibriumDerivative (s, x s) (1, f s)
  let δ (s : ℝ) := S.fast s (x s) (z s) ε - g s - ε • D s
  let v (s : ℝ) := B.energy (p s)
  let dv (s : ℝ) := B.energyDerivative (p s) (1, f s, ε⁻¹ • (g s + δ s))
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt e (ε⁻¹ • (g s + δ s)) s := by
    have hgraph := (B.equilibrium_hasFDerivAt s hs).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hx s hs))
    have heq : ε⁻¹ • (g s + δ s) = ε⁻¹ • S.fast s (x s) (z s) ε - D s := by
      rw [show g s + δ s = S.fast s (x s) (z s) ε - ε • D s by dsimp [δ]; abel,
        smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hε), one_smul]
    rw [heq]
    exact (hz s hs).sub hgraph
  have hv (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt v (dv s) s :=
    (B.energy_hasFDerivAt s hs).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk ((hx s hs).prodMk (he s hs)))
  have hδ (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖δ s‖ ≤ ε * ((B.fastParameterLipschitz : ℝ) + B.equilibriumSpeed) := by
    unfold δ
    calc
      _ ≤ ‖S.fast s (x s) (z s) ε - g s‖ + ‖ε • D s‖ := norm_sub_le _ _
      _ ≤ ε * (B.fastParameterLipschitz : ℝ) + ε * B.equilibriumSpeed := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        exact add_le_add (B.fast_parameter_bound s hs)
          (mul_le_mul_of_nonneg_left (B.equilibrium_speed_bound s hs) hε.le)
      _ = _ := by ring
  have hdv (s : ℝ) (hs : s ∈ Icc 0 T) :
      dv s ≤ -2 * (B.rate / ε) * v s + 2 * B.forcing * Real.sqrt (v s) := by
    let M := B.energyDerivative (p s)
    let c : ℝ := B.fastEnergyGradient * ((B.fastParameterLipschitz : ℝ) + B.equilibriumSpeed)
    have hc : 0 ≤ c := by unfold c; positivity
    have hsplit : dv s = M (1, f s, 0) + ε⁻¹ * M (0, 0, g s) + ε⁻¹ * M (0, 0, δ s) := by
      change M (1, f s, ε⁻¹ • (g s + δ s)) = _
      rw [show (1, f s, ε⁻¹ • (g s + δ s)) =
          ((1, f s, 0) : ℝ × E × F) + ε⁻¹ • (0, 0, g s) + ε⁻¹ • (0, 0, δ s) by
        simp [smul_add]]
      simp only [map_add, map_smul, smul_eq_mul]
    have hslow : M (1, f s, 0) ≤ B.slowEnergyDrift * ‖e s‖ ^ 2 :=
      B.slow_energy_drift s hs
    have hfast : M (0, 0, g s) ≤ -B.decay * ‖e s‖ ^ 2 := B.frozen_dissipation s hs
    have hpert : M (0, 0, δ s) ≤ ε * (c * ‖e s‖) := by
      refine (B.fast_energy_gradient s hs (δ s)).trans ?_
      calc
        _ ≤ (B.fastEnergyGradient : ℝ) * ‖e s‖ *
            (ε * ((B.fastParameterLipschitz : ℝ) + B.equilibriumSpeed)) :=
          mul_le_mul_of_nonneg_left (hδ s hs) (by positivity)
        _ = _ := by unfold c; ring
    have hmotion : (B.slowEnergyDrift : ℝ) ≤ B.decay / (2 * ε) := by
      exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hsmall)
    have hrootpos : 0 < Real.sqrt B.lower := Real.sqrt_pos.2 B.lower_pos
    have hroot : ‖e s‖ ≤ Real.sqrt (v s) / Real.sqrt B.lower := by
      apply (le_div_iff₀ hrootpos).mpr
      calc
        _ = Real.sqrt (B.lower * ‖e s‖ ^ 2) := by
          rw [Real.sqrt_mul B.lower_pos.le, Real.sqrt_sq (norm_nonneg _), mul_comm]
        _ ≤ _ := Real.sqrt_le_sqrt (B.sandwich s hs).1
    have hupper : v s / B.upper ≤ ‖e s‖ ^ 2 :=
      (div_le_iff₀ B.upper_pos).mpr (by simpa [mul_comm] using (B.sandwich s hs).2)
    have hbalance : (B.slowEnergyDrift : ℝ) + ε⁻¹ * (-B.decay) ≤ -B.decay / (2 * ε) := by
      calc
        _ ≤ B.decay / (2 * ε) + ε⁻¹ * (-B.decay) := add_le_add hmotion (le_refl _)
        _ = _ := by field_simp [ne_of_gt hε]; ring
    calc
      dv s ≤ B.slowEnergyDrift * ‖e s‖ ^ 2 + ε⁻¹ * (-B.decay * ‖e s‖ ^ 2) +
          ε⁻¹ * (ε * (c * ‖e s‖)) := by
        rw [hsplit]
        gcongr
      _ = ((B.slowEnergyDrift : ℝ) + ε⁻¹ * (-B.decay)) * ‖e s‖ ^ 2 + c * ‖e s‖ := by
        field_simp [ne_of_gt hε]
      _ ≤ (-B.decay / (2 * ε)) * (v s / B.upper) +
          c * (Real.sqrt (v s) / Real.sqrt B.lower) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hroot hc)
        exact (mul_le_mul_of_nonneg_right hbalance (sq_nonneg _)).trans
          (mul_le_mul_of_nonpos_left hupper (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr B.decay_pos.le) (by positivity)))
      _ = _ := by
        unfold rate forcing c
        field_simp [ne_of_gt hε, ne_of_gt B.upper_pos, ne_of_gt hrootpos]
        ring
  exact fast_tracking_of_energy (ht.1.trans ht.2) hε B.rate_pos
    (by unfold forcing; positivity) B.lower_pos B.upper_pos hv B.sandwich hdv ht

end FastLyapunovCertificate

/-- A bound for the slow approximation. Its order-ε term includes the integral
of the initial fast transient. -/
def slowBound (L ε initial rate layer bias coupling parameter t : ℝ) : ℝ :=
  Real.exp (L * t) * (initial + ε * (coupling * layer / rate + (coupling * bias + parameter) * t))

/-- Quantitative finite-horizon reduction of a coupled system with a moving fast equilibrium.
The reduced curve evolves under the slow field on the equilibrium graph. On the full curve,
the fast Lyapunov certificate gives uniform decay and the slow perturbation is bounded
by the fast mismatch and by ε. The last estimate tracks the equilibrium along the reduced
curve itself. -/
theorem coupled_tracking {S : Model E F} {x xr : ℝ → E} {z : ℝ → F} {T ε : ℝ}
    (B : FastLyapunovCertificate S x z T ε) (hε : 0 < ε)
    (hsmall : 2 * ε * B.slowEnergyDrift ≤ B.decay)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (S.slow t (x t) (z t) ε) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (ε⁻¹ • S.fast t (x t) (z t) ε) t)
    (hxr : ∀ t ∈ Icc 0 T, HasDerivAt xr (S.reducedField t (xr t)) t)
    (L coupling parameter graph : ℝ≥0)
    (hL : ∀ t ∈ Icc 0 T, LipschitzWith L (S.reducedField t))
    (hgraph : ∀ t ∈ Icc 0 T, LipschitzWith graph (fun x ↦ S.equilibrium (t, x)))
    (hslow : ∀ t ∈ Icc 0 T,
      ‖S.slow t (x t) (z t) ε - S.reducedField t (x t)‖ ≤
        coupling * ‖S.fastError x z t‖ + ε * parameter)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let bfast := fastBound (B.rate / ε) (ε * B.bias) B.initialLayer t
    let bslow := slowBound L ε ‖x 0 - xr 0‖ B.rate B.initialLayer B.bias coupling parameter t
    ‖S.fastError x z t‖ ≤ bfast ∧ ‖x t - xr t‖ ≤ bslow ∧
      ‖z t - S.equilibrium (t, xr t)‖ ≤ bfast + graph * bslow := by
  dsimp only
  let e := S.fastError x z
  let u := x - xr
  let du (s : ℝ) := S.slow s (x s) (z s) ε - S.reducedField s (xr s)
  let p : ℝ := coupling * B.initialLayer
  let q : ℝ := ε * ((coupling : ℝ) * B.bias + parameter)
  have hp : 0 ≤ p := mul_nonneg coupling.coe_nonneg B.initialLayer_nonneg
  have hq : 0 ≤ q := mul_nonneg hε.le (add_nonneg
    (mul_nonneg coupling.coe_nonneg B.bias_nonneg) parameter.coe_nonneg)
  have hfast (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖e s‖ ≤ fastBound (B.rate / ε) (ε * B.bias) B.initialLayer s :=
    B.fast_tracking hε hsmall hx hz hs
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt u (du s) s := (hx s hs).sub (hxr s hs)
  have hdu (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖du s‖ ≤ L * ‖u s‖ + fastBound (B.rate / ε) q p s := by
    have hsplit : du s = (S.slow s (x s) (z s) ε - S.reducedField s (x s)) +
        (S.reducedField s (x s) - S.reducedField s (xr s)) := by
      unfold du
      abel
    have hfield : ‖S.reducedField s (x s) - S.reducedField s (xr s)‖ ≤ L * ‖u s‖ := by
      simpa only [dist_eq_norm, u, Pi.sub_apply] using (hL s hs).dist_le_mul (x s) (xr s)
    calc
      ‖du s‖ ≤ ‖S.slow s (x s) (z s) ε - S.reducedField s (x s)‖ +
          ‖S.reducedField s (x s) - S.reducedField s (xr s)‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      _ ≤ ((coupling : ℝ) * ‖e s‖ + ε * parameter) + L * ‖u s‖ :=
        add_le_add (hslow s hs) hfield
      _ ≤ ((coupling : ℝ) * fastBound (B.rate / ε) (ε * B.bias) B.initialLayer s +
          ε * parameter) + L * ‖u s‖ := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hfast s hs) coupling.coe_nonneg)
          (le_refl _)) (le_refl _)
      _ = _ := by unfold p q fastBound; ring
  have hs := norm_le_exp_mul_integrated_forcing L.coe_nonneg (div_pos B.rate_pos hε)
    hp hq hu hdu ht
  have hforcing : slowForcingIntegral (B.rate / ε) p q t ≤
      ε * ((coupling : ℝ) * B.initialLayer / B.rate +
        ((coupling : ℝ) * B.bias + parameter) * t) := by
    unfold slowForcingIntegral
    calc
      _ ≤ p / (B.rate / ε) * 1 + q * t :=
        add_le_add (mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_nonneg _))
          (div_nonneg hp (div_pos B.rate_pos hε).le)) (le_refl _)
      _ = _ := by
        unfold p q
        field_simp [ne_of_gt hε, ne_of_gt B.rate_pos]
  have htracking : ‖x t - xr t‖ ≤
      slowBound L ε ‖x 0 - xr 0‖ B.rate B.initialLayer B.bias coupling parameter t :=
    hs.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hforcing) (Real.exp_nonneg _))
  refine ⟨hfast t ht, htracking, ?_⟩
  have hsplit : z t - S.equilibrium (t, xr t) =
      e t + (S.equilibrium (t, x t) - S.equilibrium (t, xr t)) := by
    unfold e Model.fastError
    abel
  have hgraph' : ‖S.equilibrium (t, x t) - S.equilibrium (t, xr t)‖ ≤ graph * ‖x t - xr t‖ := by
    simpa only [dist_eq_norm] using (hgraph t ht).dist_le_mul (x t) (xr t)
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hfast t ht)
    (hgraph'.trans (mul_le_mul_of_nonneg_left htracking graph.coe_nonneg)))

/-- On a fixed horizon the slow error is uniformly of order ε, and the same is true
for the fast error on any interval starting a positive time after initialization.
The initial slow mismatch must be of order ε. The initial fast mismatch may be
bounded independently of ε. -/
theorem coupled_tracking_uniform {S : Model E F} {x xr : ℝ → E} {z : ℝ → F} {T ε δ : ℝ}
    (B : FastLyapunovCertificate S x z T ε) (hε : 0 < ε) (hδ : 0 < δ)
    (hsmall : 2 * ε * B.slowEnergyDrift ≤ B.decay)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (S.slow t (x t) (z t) ε) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (ε⁻¹ • S.fast t (x t) (z t) ε) t)
    (hxr : ∀ t ∈ Icc 0 T, HasDerivAt xr (S.reducedField t (xr t)) t)
    (L coupling parameter graph initialSlow initialFast : ℝ≥0)
    (hL : ∀ t ∈ Icc 0 T, LipschitzWith L (S.reducedField t))
    (hgraph : ∀ t ∈ Icc 0 T, LipschitzWith graph (fun x ↦ S.equilibrium (t, x)))
    (hslow : ∀ t ∈ Icc 0 T,
      ‖S.slow t (x t) (z t) ε - S.reducedField t (x t)‖ ≤
        coupling * ‖S.fastError x z t‖ + ε * parameter)
    (hinitSlow : ‖x 0 - xr 0‖ ≤ ε * initialSlow) (hinitFast : B.initialLayer ≤ initialFast) :
    let cslow := Real.exp (L * T) * ((initialSlow : ℝ) + coupling * initialFast / B.rate +
      ((coupling : ℝ) * B.bias + parameter) * T)
    (∀ t ∈ Icc 0 T, ‖x t - xr t‖ ≤ ε * cslow) ∧
      ∀ t ∈ Icc δ T, ‖z t - S.equilibrium (t, xr t)‖ ≤
        ε * ((initialFast : ℝ) / (B.rate * δ) + B.bias + graph * cslow) := by
  let cslow := Real.exp (L * T) * ((initialSlow : ℝ) + coupling * initialFast / B.rate +
    ((coupling : ℝ) * B.bias + parameter) * T)
  have hr := B.rate_pos
  have hl := B.initialLayer_nonneg
  have hb := B.bias_nonneg
  have hslow' (t : ℝ) (ht : t ∈ Icc 0 T) :
      slowBound L ε ‖x 0 - xr 0‖ B.rate B.initialLayer B.bias coupling parameter t ≤
        ε * cslow := by
    have harg : ‖x 0 - xr 0‖ + ε * ((coupling : ℝ) * B.initialLayer / B.rate +
        ((coupling : ℝ) * B.bias + parameter) * t) ≤
      ε * ((initialSlow : ℝ) + coupling * initialFast / B.rate +
        ((coupling : ℝ) * B.bias + parameter) * T) := by
      calc
        _ ≤ ε * (initialSlow : ℝ) + ε * ((coupling : ℝ) * initialFast / B.rate +
            ((coupling : ℝ) * B.bias + parameter) * T) := by
          gcongr
          exact ht.2
        _ = _ := by ring
    unfold slowBound cslow
    rw [mul_left_comm ε]
    have ht0 : 0 ≤ t := ht.1
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg))
      harg (by positivity) (Real.exp_nonneg _)
  constructor
  · intro t ht
    exact (coupled_tracking B hε hsmall hx hz hxr L coupling parameter graph hL hgraph hslow ht
      ).2.1.trans (hslow' t ht)
  · intro t ht
    have ht' : t ∈ Icc 0 T := ⟨hδ.le.trans ht.1, ht.2⟩
    have hpos : 0 < (B.rate / ε) * δ := by positivity
    have harg : (B.rate / ε) * δ ≤ Real.exp ((B.rate / ε) * t) := by
      refine (mul_le_mul_of_nonneg_left ht.1 (div_pos hr hε).le).trans ?_
      linarith [Real.add_one_le_exp ((B.rate / ε) * t)]
    have hdecay : Real.exp (-(B.rate / ε) * t) ≤ ε / (B.rate * δ) := by
      rw [neg_mul, Real.exp_neg]
      calc
        _ ≤ ((B.rate / ε) * δ)⁻¹ := inv_anti₀ hpos harg
        _ = _ := by field_simp [ne_of_gt hε, ne_of_gt hr, ne_of_gt hδ]
    have hfast' : fastBound (B.rate / ε) (ε * B.bias) B.initialLayer t ≤
        ε * ((initialFast : ℝ) / (B.rate * δ) + B.bias) := by
      unfold fastBound
      calc
        _ ≤ (initialFast : ℝ) * (ε / (B.rate * δ)) + ε * B.bias := by gcongr
        _ = _ := by ring
    have h := (coupled_tracking B hε hsmall hx hz hxr L coupling parameter graph hL hgraph hslow
      ht').2.2
    refine h.trans ((add_le_add hfast' (mul_le_mul_of_nonneg_left (hslow' t ht')
      graph.coe_nonneg)).trans_eq ?_)
    change ε * ((initialFast : ℝ) / (B.rate * δ) + B.bias) +
      (graph : ℝ) * (ε * cslow) = ε * ((initialFast : ℝ) / (B.rate * δ) + B.bias + graph * cslow)
    ring

/-- A family with common comparison constants has errors bounded by ε times
two constants independent of ε. The fast estimate is uniform after any fixed
positive initial-layer cutoff. -/
theorem coupled_tracking_uniform_family {S : Model E F} {x : ℝ → ℝ → E}
    {z : ℝ → ℝ → F} {xr : ℝ → E} {T εmax δ rate : ℝ}
    (hT : 0 ≤ T) (hδ : 0 < δ) (hrate : 0 < rate)
    (B : ∀ ε ∈ Ioc 0 εmax, FastLyapunovCertificate S (x ε) (z ε) T ε)
    (hsmall : ∀ ε (hε : ε ∈ Ioc 0 εmax), 2 * ε * (B ε hε).slowEnergyDrift ≤ (B ε hε).decay)
    (hx : ∀ ε ∈ Ioc 0 εmax, ∀ t ∈ Icc 0 T,
      HasDerivAt (x ε) (S.slow t (x ε t) (z ε t) ε) t)
    (hz : ∀ ε ∈ Ioc 0 εmax, ∀ t ∈ Icc 0 T,
      HasDerivAt (z ε) (ε⁻¹ • S.fast t (x ε t) (z ε t) ε) t)
    (hxr : ∀ t ∈ Icc 0 T, HasDerivAt xr (S.reducedField t (xr t)) t)
    (L coupling parameter graph initialSlow initialFast bias : ℝ≥0)
    (hL : ∀ t ∈ Icc 0 T, LipschitzWith L (S.reducedField t))
    (hgraph : ∀ t ∈ Icc 0 T, LipschitzWith graph (fun x ↦ S.equilibrium (t, x)))
    (hslow : ∀ ε ∈ Ioc 0 εmax, ∀ t ∈ Icc 0 T,
      ‖S.slow t (x ε t) (z ε t) ε - S.reducedField t (x ε t)‖ ≤
        coupling * ‖S.fastError (x ε) (z ε) t‖ + ε * parameter)
    (hinitSlow : ∀ ε ∈ Ioc 0 εmax, ‖x ε 0 - xr 0‖ ≤ ε * initialSlow)
    (hinitFast : ∀ ε (hε : ε ∈ Ioc 0 εmax), (B ε hε).initialLayer ≤ initialFast)
    (hrateBound : ∀ ε (hε : ε ∈ Ioc 0 εmax), rate ≤ (B ε hε).rate)
    (hbiasBound : ∀ ε (hε : ε ∈ Ioc 0 εmax), (B ε hε).bias ≤ bias) :
    ∃ cslow cfast : ℝ, 0 ≤ cslow ∧ 0 ≤ cfast ∧
      ∀ ε ∈ Ioc 0 εmax, (∀ t ∈ Icc 0 T, ‖x ε t - xr t‖ ≤ ε * cslow) ∧
        ∀ t ∈ Icc δ T, ‖z ε t - S.equilibrium (t, xr t)‖ ≤ ε * cfast := by
  let cslow := Real.exp (L * T) * ((initialSlow : ℝ) + coupling * initialFast / rate +
    ((coupling : ℝ) * bias + parameter) * T)
  let cfast := (initialFast : ℝ) / (rate * δ) + bias + graph * cslow
  have hcs : 0 ≤ cslow := by unfold cslow; positivity
  refine ⟨cslow, cfast, hcs, ?_, ?_⟩
  · unfold cfast
    positivity
  intro ε hε
  let C := B ε hε
  let slow := Real.exp (L * T) * ((initialSlow : ℝ) + coupling * initialFast / C.rate +
    ((coupling : ℝ) * C.bias + parameter) * T)
  have hslowBound : slow ≤ cslow := by
    unfold slow cslow
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl _) ?_) ?_) (Real.exp_nonneg _)
    · exact div_le_div_of_nonneg_left (by positivity) hrate (hrateBound ε hε)
    · exact mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (hbiasBound ε hε) coupling.coe_nonneg) (le_refl _)) hT
  have hfastBound : (initialFast : ℝ) / (C.rate * δ) + C.bias + graph * slow ≤ cfast := by
    unfold cfast
    refine add_le_add (add_le_add ?_ (hbiasBound ε hε))
      (mul_le_mul_of_nonneg_left hslowBound graph.coe_nonneg)
    exact div_le_div_of_nonneg_left initialFast.coe_nonneg (mul_pos hrate hδ)
      (mul_le_mul_of_nonneg_right (hrateBound ε hε) hδ.le)
  obtain ⟨hs, hf⟩ := coupled_tracking_uniform C hε.1 hδ (hsmall ε hε) (hx ε hε)
    (hz ε hε) hxr L coupling parameter graph initialSlow initialFast hL hgraph (hslow ε hε)
    (hinitSlow ε hε) (hinitFast ε hε)
  exact ⟨fun t ht ↦ (hs t ht).trans (mul_le_mul_of_nonneg_left hslowBound hε.1.le),
    fun t ht ↦ (hf t ht).trans (mul_le_mul_of_nonneg_left hfastBound hε.1.le)⟩

/-- Globally Lipschitz continuous full and reduced fields with bounded values at zero
give trajectories for both equations. The reduced and full slow initial states
can be chosen independently. -/
theorem Model.exists_global_trajectories [CompleteSpace E] [CompleteSpace F]
    (S : Model E F) (ε : ℝ) (x₀ xr₀ : E) (z₀ : F)
    {Kfull Kreduced : ℝ≥0} {Cfull Creduced : ℝ}
    (hlipFull : ∀ t, LipschitzWith Kfull (S.fullField ε t))
    (hzeroFull : ∀ t, ‖S.fullField ε t 0‖ ≤ Cfull)
    (hcontFull : Continuous (S.fullField ε).uncurry)
    (hlipReduced : ∀ t, LipschitzWith Kreduced (S.reducedField t))
    (hzeroReduced : ∀ t, ‖S.reducedField t 0‖ ≤ Creduced)
    (hcontReduced : Continuous S.reducedField.uncurry) :
    ∃ (x xr : ℝ → E) (z : ℝ → F), x 0 = x₀ ∧ xr 0 = xr₀ ∧ z 0 = z₀ ∧
      (∀ t, HasDerivAt x (S.slow t (x t) (z t) ε) t) ∧
      (∀ t, HasDerivAt z (ε⁻¹ • S.fast t (x t) (z t) ε) t) ∧
      (∀ t, HasDerivAt xr (S.reducedField t (xr t)) t) := by
  obtain ⟨Φ, hΦ⟩ := global_existence hlipFull hzeroFull hcontFull
  obtain ⟨Ψ, hΨ⟩ := global_existence hlipReduced hzeroReduced hcontReduced
  let X := Φ 0 (x₀, z₀)
  let xr := Ψ 0 xr₀
  have hX (t : ℝ) : HasDerivAt X (S.fullField ε t (X t)) t := (hΦ 0 (x₀, z₀)).1 t
  refine ⟨fun t ↦ (X t).1, xr, fun t ↦ (X t).2,
    congrArg Prod.fst (hΦ 0 (x₀, z₀)).2, (hΨ 0 xr₀).2,
    congrArg Prod.snd (hΦ 0 (x₀, z₀)).2, ?_, ?_, (hΨ 0 xr₀).1⟩
  · intro t
    exact (hX t).fst
  · intro t
    exact (hX t).snd

end SlowFast

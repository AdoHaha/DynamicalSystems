/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Stability.InitialLayer
public import DynamicalSystems.Mathlib.Analysis.ODE.TrappingBall
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Finite-interval singular perturbations with a matched initial layer

The three approximations correspond to Khalil, Nonlinear Systems, second
edition, Theorem 9.1, equations (9.20)–(9.22). This version assumes quantitative
bounds on a ball and explicit sensitivity estimates for the frozen flow.
The full solutions and their confinement are conclusions.
-/

@[expose] public noncomputable section

open Set Real Filter Metric
open scoped NNReal Topology

namespace SlowFast

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : Model E F} {A : FrozenFlow S}

/-- Model data on a fixed ball. The full-field Lipschitz constant may depend
on ε. All constants for the error estimates are common to the family. -/
structure LocalData (A : FrozenFlow S) (xr : ℝ → E) (x₀ : ℝ → E) (z₀ : ℝ → F)
    (e₀ : F) (T : ℝ) where
  R : ℝ
  R₀ : ℝ
  maxParam : ℝ
  L : ℝ≥0
  coupling : ℝ≥0
  parameter : ℝ≥0
  graph : ℝ≥0
  speed : ℝ≥0
  perturb : ℝ≥0
  graphSpeed : ℝ≥0
  I : ℝ≥0
  J : ℝ≥0
  time_pos : 0 < T
  max_pos : 0 < maxParam
  gap : R₀ + J < R
  reduced : ∀ t ∈ Icc 0 T, HasDerivAt xr (S.reducedField t (xr t)) t
  reduced_bound : ∀ t ∈ Icc 0 T, ‖(xr t, S.equilibrium (t, xr t))‖ ≤ R₀
  reduced_lip : ∀ t ∈ Icc 0 T, LipschitzWith L (S.reducedField t)
  graph_lip : ∀ t ∈ Icc 0 T, LipschitzWith graph (fun x ↦ S.equilibrium (t, x))
  initial_mem : (0, xr 0, e₀) ∈ A.domain
  initial_ball : ∀ ε ∈ Ioc 0 maxParam, ‖(x₀ ε, z₀ ε)‖ ≤ R
  initial_fast : ∀ ε ∈ Ioc 0 maxParam,
    sqrt A.upper * ‖z₀ ε - S.equilibrium (0, x₀ ε)‖ ≤ J
  initial_error : ∀ ε ∈ Ioc 0 maxParam,
    ‖((0 : ℝ), x₀ ε, z₀ ε - S.equilibrium (0, x₀ ε)) - (0, xr 0, e₀)‖ ≤ ε * I
  local_lip : ∀ ε ∈ Ioc 0 maxParam, ∃ K : ℝ≥0,
    ∀ t ∈ Icc 0 T, LipschitzOnWith K (S.fullField ε t) (closedBall 0 R)
  continuous : ∀ ε ∈ Ioc 0 maxParam,
    ContinuousOn (S.fullField ε).uncurry (Icc 0 T ×ˢ closedBall 0 R)
  domain : ∀ t ∈ Icc 0 T, ∀ x z, ‖(x, z)‖ ≤ R → (t, x, z - S.equilibrium (t, x)) ∈ A.domain
  graph_diff : ∀ t ∈ Icc 0 T, ∀ x, ‖x‖ ≤ R → DifferentiableAt ℝ S.equilibrium (t, x)
  bounds : ∀ ε ∈ Ioc 0 maxParam, ∀ t ∈ Icc 0 T, ∀ x z, ‖(x, z)‖ ≤ R →
    ‖((1 : ℝ), S.slow t x z ε)‖ ≤ speed ∧
    ‖S.fast t x z ε - S.fast t x z 0‖ ≤ ε * perturb ∧
    ‖fderiv ℝ S.equilibrium (t, x) (1, S.slow t x z ε)‖ ≤ graphSpeed ∧
    ‖S.slow t x z ε - S.reducedField t x‖ ≤ coupling * ‖z - S.equilibrium (t, x)‖ + ε * parameter

namespace LocalData

variable {xr x₀ : ℝ → E} {z₀ : ℝ → F} {e₀ : F} {T ε : ℝ}
  (H : LocalData A xr x₀ z₀ e₀ T)

def rate (A : FrozenFlow S) := 1 / (4 * A.upper)

def bias := (2 + A.factor) * ((H.perturb : ℝ) + H.graphSpeed) / 2 / rate A

def slowConstant := exp (H.L * T) * ((H.I : ℝ) + H.coupling * H.J / rate A +
  ((H.coupling : ℝ) * H.bias + H.parameter) * T)

def marginCost := H.slowConstant + H.bias + H.graph * H.slowConstant

theorem rate_pos (A : FrozenFlow S) : 0 < rate A := by
  have := A.upper_pos
  unfold rate
  positivity

theorem bias_nonneg : 0 ≤ H.bias := by
  have := A.factor_nonneg
  have := rate_pos A
  unfold bias
  positivity

theorem slow_nonneg : 0 ≤ H.slowConstant := by
  have := H.bias_nonneg
  have := H.time_pos
  have := rate_pos A
  unfold slowConstant
  positivity

/-- Only the model constants enter the smallness conditions. -/
def Small (ε : ℝ) : Prop :=
  ε ∈ Ioc 0 H.maxParam ∧ 2 * ε * (A.factor * H.speed) ≤ 1 ∧
    H.R₀ + H.J + ε * H.marginCost < H.R

theorem threshold : ∃ η : ℝ, 0 < η ∧ ∀ ε ∈ Ioc 0 η, H.Small ε := by
  have hm := H.max_pos
  have hd : 0 < H.R - (H.R₀ + H.J) := sub_pos.mpr H.gap
  have ha := A.factor_nonneg
  have hc : 0 ≤ H.marginCost := by
    have := H.slow_nonneg
    have := H.bias_nonneg
    unfold marginCost
    positivity
  refine ⟨min H.maxParam (min (1 / (2 * A.factor * H.speed + 1))
    ((H.R - (H.R₀ + H.J)) / (H.marginCost + 1))), by positivity, ?_⟩
  intro ε hε
  obtain ⟨hpos, hu⟩ := hε
  obtain ⟨hmax, hu⟩ := le_min_iff.mp hu
  obtain ⟨h1, h2⟩ := le_min_iff.mp hu
  rw [le_div_iff₀ (by positivity)] at h1 h2
  exact ⟨⟨hpos, hmax⟩, by linarith, by linarith⟩

/-- Generate the certificate afresh on any prefix that stays in the ball.
The estimates have constants independent of both ε and prefix length. -/
theorem prefix_bounds (hε : H.Small ε) {U : ℝ} (hU : U ∈ Icc 0 T)
    {w : ℝ → E × F} (hi : w 0 = (x₀ ε, z₀ ε))
    (hm : ∀ s ∈ Icc 0 U, ‖w s‖ ≤ H.R)
    (hd : ∀ s ∈ Icc 0 U, HasDerivAt w (S.fullField ε s (w s)) s) :
    ∀ t ∈ Icc 0 U, ‖(w t).1 - xr t‖ ≤ ε * H.slowConstant ∧
      ‖(w t).2 - S.equilibrium (t, (w t).1)‖ ≤ H.J + ε * H.bias := by
  let x := fun t ↦ (w t).1
  let z := fun t ↦ (w t).2
  have sub : Icc 0 U ⊆ Icc 0 T := Icc_subset_Icc_right hU.2
  have hb (s) (hs : s ∈ Icc 0 U) := H.bounds ε hε.1 s (sub hs) (x s) (z s) (hm s hs)
  let B := A.certificate (x := x) (z := z) (T := U) (ε := ε)
    (fun s hs ↦ H.domain s (sub hs) _ _ (hm s hs))
    (fun s hs ↦ H.graph_diff s (sub hs) _ ((norm_fst_le (w s)).trans (hm s hs)))
    H.speed H.perturb H.graphSpeed (fun s hs ↦ (hb s hs).1)
    (fun s hs ↦ (hb s hs).2.1) (fun s hs ↦ (hb s hs).2.2.1)
  have he := hε.1.1
  have hsmall : 2 * ε * B.slowEnergyDrift ≤ B.decay := hε.2.1
  have hx (s) (hs : s ∈ Icc 0 U) :
      HasDerivAt x (S.slow s (x s) (z s) ε) s := (hd s hs).fst
  have hz (s) (hs : s ∈ Icc 0 U) :
      HasDerivAt z (ε⁻¹ • S.fast s (x s) (z s) ε) s := (hd s hs).snd
  have hxi : ‖x 0 - xr 0‖ ≤ ε * H.I := by
    have h := H.initial_error ε hε.1
    simp only [x, hi]
    exact (norm_fst_le _).trans ((norm_snd_le _).trans h)
  have hzi : B.initialLayer ≤ H.J := by
    change sqrt A.upper / sqrt 1 * ‖(w 0).2 - S.equilibrium (0, (w 0).1)‖ ≤ _
    rw [hi, sqrt_one, div_one]
    exact H.initial_fast ε hε.1
  have hbias : B.bias = H.bias := by
    change (2 + A.factor) * ((H.perturb : ℝ) + H.graphSpeed) / (2 * sqrt 1) /
      rate A / sqrt 1 = _
    rw [sqrt_one, mul_one, div_one]
    rfl
  have hl := (coupled_tracking_uniform (xr := xr) B he zero_lt_one hsmall hx hz
    (fun s hs ↦ H.reduced s (sub hs)) H.L H.coupling H.parameter H.graph H.I H.J
    (fun s hs ↦ H.reduced_lip s (sub hs)) (fun s hs ↦ H.graph_lip s (sub hs))
    (fun s hs ↦ (hb s hs).2.2.2) hxi hzi).1
  intro t ht
  constructor
  · have h := hl t ht
    rw [hbias, show B.rate = rate A from rfl] at h
    refine h.trans ?_
    have := H.bias_nonneg
    have := rate_pos A
    have hu := hU.1
    unfold slowConstant
    gcongr <;> exact hU.2
  · have h := B.fast_tracking he hsmall hx hz ht
    rw [fastBound, hbias] at h
    have ht' := ht.1
    have hr := B.rate_pos
    exact h.trans (add_le_add_left ((mul_le_of_le_one_right B.initialLayer_nonneg
      (exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))).trans hzi) _)

/-- Uniform clearance on every prefix. No prior full trajectory is needed. -/
theorem trapping (hε : H.Small ε) :
    ODE.Trapping (S.fullField ε) (x₀ ε, z₀ ε) H.R T := by
  intro t ht w hi hm hd
  obtain ⟨hx, hz⟩ := H.prefix_bounds hε ht hi hm hd (t := t) (right_mem_Icc.mpr ht.1)
  have he := hε.1.1
  have hc := H.slow_nonneg
  have hb := H.bias_nonneg
  have hg := (H.graph_lip t ht).norm_sub_le (w t).1 (xr t)
  have hv := (norm_sub_le_norm_sub_add_norm_sub (w t).2 (S.equilibrium (t, (w t).1))
    (S.equilibrium (t, xr t))).trans
      (add_le_add hz (hg.trans (mul_le_mul_of_nonneg_left hx H.graph.coe_nonneg)))
  let r := (xr t, S.equilibrium (t, xr t))
  have hr : ‖r‖ ≤ H.R₀ := H.reduced_bound t ht
  have hdist : ‖w t - r‖ ≤ H.J + ε * H.marginCost := by
    rw [Prod.norm_def]
    apply max_le
    · change ‖(w t).1 - xr t‖ ≤ _
      unfold marginCost
      linarith [mul_nonneg he.le hb, mul_nonneg he.le
        (mul_nonneg H.graph.coe_nonneg hc), H.J.coe_nonneg]
    · refine hv.trans ?_
      unfold marginCost
      linarith [mul_nonneg he.le hc]
  exact (norm_le_norm_sub_add (w t) r).trans_lt
    ((add_le_add hdist hr).trans_lt (by linarith [hε.2.2]))

def driftBound := (H.speed : ℝ) + H.perturb + H.graphSpeed

def matchingConstant (D : Layer A) :=
  D.B * H.driftBound / D.b + D.B * H.I + H.graph * H.slowConstant

theorem drift_nonneg : 0 ≤ H.driftBound := by unfold driftBound; positivity

theorem matching_nonneg (D : Layer A) : 0 ≤ H.matchingConstant D := by
  have := D.B_nonneg
  have := D.b_pos
  have := H.drift_nonneg
  have := H.slow_nonneg
  unfold matchingConstant
  positivity

/-- The equilibrium-relative actual path is a perturbation of the frozen
field with a uniformly bounded drift, including equilibrium motion. -/
theorem matched (D : Layer A) (hε : H.Small ε) {w : ℝ → E × F}
    (hi : w 0 = (x₀ ε, z₀ ε)) (hm : ∀ s ∈ Icc 0 T, ‖w s‖ ≤ H.R)
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt w (S.fullField ε s (w s)) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(w t).2 - S.equilibrium (t, xr t) - A.flow (0, xr 0, e₀) (t / ε)‖ ≤
      ε * H.matchingConstant D := by
  let x := fun s ↦ (w s).1
  let z := fun s ↦ (w s).2
  let f := fun s ↦ S.slow s (x s) (z s) ε
  let g := fun s ↦ S.fast s (x s) (z s)
  let a := fun s ↦ fderiv ℝ S.equilibrium (s, x s) (1, f s)
  let p := fun s ↦ (s, x s, z s - S.equilibrium (s, x s))
  let p₀ := ((0 : ℝ), xr 0, e₀)
  let d := fun s ↦ ((1 : ℝ), f s, ε⁻¹ • (g s ε - g s 0) - a s)
  have he := hε.1.1
  have hp (s) (hs : s ∈ Icc 0 T) : p s ∈ A.domain := H.domain s hs _ _ (hm s hs)
  have hder (s) (hs : s ∈ Icc 0 T) :
      HasDerivAt p (d s + ε⁻¹ • (0, 0, S.frozen (p s))) s := by
    have hx : HasDerivAt x (f s) s := (hd s hs).fst
    have hz : HasDerivAt z (ε⁻¹ • g s ε) s := (hd s hs).snd
    have ha := (H.graph_diff s hs (x s) ((norm_fst_le _).trans (hm s hs))).hasFDerivAt
      |>.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk hx)
    have hfr : S.frozen (p s) = g s 0 := by simp [p, Model.frozen, g]
    have heq : d s + ε⁻¹ • (0, 0, S.frozen (p s)) =
        ((1 : ℝ), f s, ε⁻¹ • g s ε - a s) := by
      rw [hfr]
      simp only [d, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, smul_sub]
      congr 2
      abel
    rw [heq]
    exact (hasDerivAt_id' s).prodMk (hx.prodMk (hz.sub ha))
  have hdb (s) (hs : s ∈ Icc 0 T) : ‖d s‖ ≤ H.driftBound := by
    obtain ⟨hspeed, hpert, hgraph, _⟩ := H.bounds ε hε.1 s hs (x s) (z s) (hm s hs)
    have hvel : ‖((1 : ℝ), f s)‖ ≤ H.speed := hspeed
    have hforce : ‖ε⁻¹ • (g s ε - g s 0)‖ ≤ H.perturb := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he.le)]
      exact (mul_le_mul_of_nonneg_left hpert (inv_nonneg.mpr he.le)).trans_eq
        (inv_mul_cancel_left₀ he.ne' _)
    have hrest := (norm_sub_le _ (a s)).trans (add_le_add hforce hgraph)
    unfold d driftBound
    rw [Prod.norm_def, Prod.norm_def, ← max_assoc]
    rw [Prod.norm_def] at hvel
    exact max_le (hvel.trans (by linarith [H.perturb.coe_nonneg, H.graphSpeed.coe_nonneg]))
      (hrest.trans (by linarith [H.speed.coe_nonneg]))
  have h₁ := D.match_initial he H.drift_nonneg hp hder hdb ht
  have h₂ : ‖A.flow (p 0) (t / ε) - A.flow p₀ (t / ε)‖ ≤ D.B * (ε * H.I) := by
    have ht' := div_nonneg ht.1 he.le
    refine ((D.lip _ ht').norm_sub_le (hp 0 ⟨le_rfl, H.time_pos.le⟩) H.initial_mem).trans ?_
    have hi' : ‖p 0 - p₀‖ ≤ ε * H.I := by simpa only [p, p₀, x, z, hi] using H.initial_error ε hε.1
    exact mul_le_mul (mul_le_of_le_one_right D.B_nonneg
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg D.b_pos.le ht')))) hi'
      (norm_nonneg _) D.B_nonneg
  have hx := (H.prefix_bounds hε (right_mem_Icc.mpr H.time_pos.le) hi hm hd t ht).1
  have h₃ := ((H.graph_lip t ht).norm_sub_le (x t) (xr t)).trans
    (mul_le_mul_of_nonneg_left hx H.graph.coe_nonneg)
  rw [show (w t).2 - S.equilibrium (t, xr t) - A.flow (0, xr 0, e₀) (t / ε) =
    ((p t).2.2 - A.flow (p 0) (t / ε)) + (A.flow (p 0) (t / ε) - A.flow p₀ (t / ε)) +
      (S.equilibrium (t, x t) - S.equilibrium (t, xr t)) by dsimp [p, p₀, x, z]; abel]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans_eq ?_)
  unfold matchingConstant
  ring

/-- For sufficiently small ε the full problem has a unique solution throughout
the prescribed interval. The slow error and the fast error corrected by the
nominal initial layer are uniformly O(ε). After any fixed positive time δ
the uncorrected fast error is also O(ε). -/
theorem approximation [CompleteSpace E] [CompleteSpace F] (D : Layer A)
    {δ : ℝ} (hδ : 0 < δ) (hcut : δ ≤ T) :
    ∃ η cs cm cf : ℝ, 0 < η ∧ 0 ≤ cs ∧ 0 ≤ cm ∧ 0 ≤ cf ∧
      ∀ ε ∈ Ioc 0 η, ∃ w : ℝ → E × F,
        w 0 = (x₀ ε, z₀ ε) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt w (S.fullField ε t (w t)) t) ∧
        (∀ v : ℝ → E × F, v 0 = (x₀ ε, z₀ ε) →
          (∀ t ∈ Icc 0 T, HasDerivAt v (S.fullField ε t (v t)) t) → EqOn v w (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, ‖w t‖ ≤ H.R) ∧
        (∀ t ∈ Icc 0 T, ‖(w t).1 - xr t‖ ≤ ε * cs) ∧
        (∀ t ∈ Icc 0 T, ‖(w t).2 - S.equilibrium (t, xr t) -
          A.flow (0, xr 0, e₀) (t / ε)‖ ≤ ε * cm) ∧
        (∀ t ∈ Icc δ T, ‖(w t).2 - S.equilibrium (t, xr t)‖ ≤ ε * cf) := by
  obtain ⟨η, hη, hs⟩ := H.threshold
  let c := A.K * ‖e₀‖ / (A.rate * δ)
  have hr := A.rate_pos
  have hK' := A.K_pos
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨η, H.slowConstant, H.matchingConstant D, H.matchingConstant D + c, hη,
    H.slow_nonneg, H.matching_nonneg D, add_nonneg (H.matching_nonneg D) hc, ?_⟩
  intro ε he
  have h := hs ε he
  have hT := hδ.le.trans hcut
  obtain ⟨K, hK⟩ := H.local_lip ε h.1
  obtain ⟨w, hi, hm, hd, hu⟩ := (H.trapping h).exists_unique hT (H.initial_ball ε h.1)
    hK (H.continuous ε h.1)
  have hslow := H.prefix_bounds h (right_mem_Icc.mpr hT) hi hm hd
  refine ⟨w, hi, hd, hu, hm, fun t ht ↦ (hslow t ht).1,
    fun t ht ↦ H.matched D h hi hm hd ht, ?_⟩
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨hδ.le.trans ht.1, ht.2⟩
  have he' := h.1.1
  have arg : A.rate * δ / ε ≤ exp (A.rate * (t / ε)) := by
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht.1 he'.le) hr.le).trans ?_
    linarith [Real.add_one_le_exp (A.rate * (t / ε))]
  have hdecay : exp (-(A.rate * (t / ε))) ≤ ε / (A.rate * δ) := by
    rw [exp_neg]
    exact (inv_anti₀ (by positivity : 0 < A.rate * δ / ε) arg).trans_eq (by rw [inv_div])
  let y := A.flow (0, xr 0, e₀) (t / ε)
  have hy : ‖y‖ ≤ ε * c := by
    refine (A.stable _ H.initial_mem _ (div_nonneg ht'.1 he'.le)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay hK'.le)
      (norm_nonneg e₀)).trans_eq ?_
    unfold c
    ring
  let u := (w t).2 - S.equilibrium (t, xr t)
  have hn : ‖u‖ ≤ ‖u - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (u - y) y
  rw [mul_add ε]
  exact hn.trans (add_le_add (H.matched D h hi hm hd ht') hy)

end LocalData
end SlowFast

/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
import DynamicalSystems.Mathlib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FunProp

/-!
# Coordinate state partials do not suffice for the classical adjoint

The graph permits only the diagonal control `u = t`. The state coordinates `x` and `y`
are constant, and the initial state ranges over the line `x = y`, `z = 0`. Along the
admissible graph the last coordinate gains `|x| / (2 * √2)` over the unit horizon.
All coordinate state derivatives vanish at the minimizing origin, but the state field
has no Fréchet derivative there. The zero matrix of partials would give a constant
classical costate incompatible with both endpoint conditions and nontriviality.
-/

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Interval Topology

namespace OptimalControl.CoordinatePartialPMPObstruction

abbrev State := (ℝ × ℝ) × ℝ
abbrev Dual := State →L[ℝ] ℝ

/-- The nonnegative gain. Real division sets its value to zero at the singular point. -/
noncomputable def gain (t u x y : ℝ) : ℝ :=
  x ^ 2 * y ^ 2 / (Real.sqrt (x ^ 2 + y ^ 2 + (t - u) ^ 2)) ^ 3

/-- The field keeps the first two state coordinates constant. -/
noncomputable def field (t u : ℝ) (w : State) : State := (0, gain t u w.1.1 w.1.2)

/-- The initial-state line is parametrized by the common first and second coordinates. -/
def initialState (x : ℝ) : State := ((x, x), 0)

/-- The classical initial transversality direction for the initial-state line. -/
def initialDirection : State := initialState 1

/-- The terminal objective and its constant derivative. -/
noncomputable def terminalCost : Dual :=
  (1 / 4 : ℝ) • (fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) ℝ) + snd ℝ (ℝ × ℝ) ℝ

/-- A fixed-horizon comparison with a prescribed diagonal control graph and free end state. -/
structure Admissible (u : ℝ → ℝ) (x : ℝ → State) : Prop where
  control_measurable : Measurable u
  graph : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), u t = t
  initial_mem : ∃ a : ℝ, x 0 = initialState a
  continuousOn : ContinuousOn x (Icc 0 1)
  integrable : IntervalIntegrable (fun t ↦ field t (u t) (x t)) volume 0 1
  integral_law : IsCaratheodorySolutionOn x (fun t ↦ field t (u t)) 0 (x 0) (Icc 0 1)

private theorem sqrt_two_ne : Real.sqrt (2 : ℝ) ≠ 0 := by positivity

/-- Along the initial-state line and the admissible graph, the gain is proportional to `|x|`. -/
theorem gain_on_graph_diagonal (t x : ℝ) : gain t t x x = |x| / (2 * Real.sqrt 2) := by
  by_cases hx : x = 0
  · simp [gain, hx]
  have hx' : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hrad : x ^ 2 + x ^ 2 + (t - t) ^ 2 = 2 * x ^ 2 := by ring
  have hs : Real.sqrt (2 * x ^ 2) = Real.sqrt 2 * |x| := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs]
  have hpow : Real.sqrt (2 : ℝ) ^ 3 = 2 * Real.sqrt 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Real.sq_sqrt (by norm_num), pow_one]
  rw [gain, hrad, hs, mul_pow, hpow]
  field_simp [hx', sqrt_two_ne]
  rw [← abs_pow, abs_of_nonneg (by positivity)]

/-- The origin with its actual graph selector satisfies the integral dynamics. -/
theorem origin_admissible : Admissible id (fun _ ↦ 0) := by
  refine ⟨measurable_id, Eventually.of_forall fun _ ↦ rfl, ⟨0, rfl⟩,
    continuousOn_const, ?_, ?_⟩
  · simp [field, gain]
  · intro t _
    simp [field, gain]
    rfl

/-- Every actual comparison has the explicit terminal objective on its initial parameter. -/
theorem actual_terminal_cost {u : ℝ → ℝ} {w : ℝ → State} (h : Admissible u w)
    {a : ℝ} (ha : w 0 = initialState a) :
    terminalCost (w 1) = a / 4 + |a| / (2 * Real.sqrt 2) := by
  let plane : State →L[ℝ] ℝ × ℝ := fst ℝ (ℝ × ℝ) ℝ
  let last : State →L[ℝ] ℝ := snd ℝ (ℝ × ℝ) ℝ
  have hxy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (w t).1 = (a, a) := by
    have hi := h.integrable.mono_set (show uIcc 0 t ⊆ uIcc 0 (1 : ℝ) by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right ht.2)
    have he := congrArg plane (h.integral_law t ht)
    rw [map_add, ← plane.intervalIntegral_comp_comm hi, ha] at he
    simpa [plane, field, initialState] using he
  have hz : (w 1).2 = |a| / (2 * Real.sqrt 2) := by
    have he := congrArg last (h.integral_law 1 (right_mem_Icc.mpr zero_le_one))
    rw [map_add, ← last.intervalIntegral_comp_comm h.integrable, ha] at he
    have hfield : (∫ s in (0 : ℝ)..1, last (field s (u s) (w s))) =
        ∫ _s in (0 : ℝ)..1, |a| / (2 * Real.sqrt 2) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_mono (Measure.restrict_mono_set volume Ioc_subset_Icc_self) h.graph] with s hs hu
      have hx := hxy s (Ioc_subset_Icc_self hs)
      change gain s (u s) (w s).1.1 (w s).1.2 = _
      rw [hu, hx, gain_on_graph_diagonal]
    rw [hfield] at he
    simpa [last, initialState] using he
  have hx := congrArg Prod.fst (hxy 1 (right_mem_Icc.mpr zero_le_one))
  simp [terminalCost, hx, hz, div_eq_mul_inv, mul_comm]

/-- The origin is a global minimum for the actual graph-constrained problem. -/
theorem origin_optimal {u : ℝ → ℝ} {w : ℝ → State} (h : Admissible u w) :
    0 ≤ terminalCost (w 1) := by
  obtain ⟨a, ha⟩ := h.initial_mem
  rw [actual_terminal_cost h ha]
  have hs : Real.sqrt (2 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hd : 0 < 2 * Real.sqrt (2 : ℝ) := by positivity
  have hq : |a| / 4 ≤ |a| / (2 * Real.sqrt 2) :=
    div_le_div_of_nonneg_left (abs_nonneg _) hd (by linarith)
  linarith [neg_abs_le a]

/-- The state field is smooth wherever the denominator is positive. -/
theorem field_contDiffAt_of_positive (t u : ℝ) (w : State)
    (h : 0 < w.1.1 ^ 2 + w.1.2 ^ 2 + (t - u) ^ 2) :
    ContDiffAt ℝ ∞ (field t u) w := by
  have hn : ContDiffAt ℝ ∞ (fun z : State ↦ z.1.1 ^ 2 * z.1.2 ^ 2) w := by fun_prop
  have hrad : ContDiffAt ℝ ∞ (fun z : State ↦ z.1.1 ^ 2 + z.1.2 ^ 2 + (t - u) ^ 2) w := by
    fun_prop
  have hd := (hrad.sqrt h.ne').pow 3
  have hd₀ : (Real.sqrt (w.1.1 ^ 2 + w.1.2 ^ 2 + (t - u) ^ 2)) ^ 3 ≠ 0 := by positivity
  exact contDiffAt_const.prodMk (hn.div hd hd₀)

/-- Fixing the control in advance gives a smooth state field at every other time. -/
theorem field_contDiff_off_graph {t u : ℝ} (h : t ≠ u) : ContDiff ℝ ∞ (field t u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  apply field_contDiffAt_of_positive
  have hh : 0 < (t - u) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  linarith [sq_nonneg w.1.1, sq_nonneg w.1.2]

/-- For each fixed control value, the state field is smooth at almost every time. -/
theorem field_contDiff_ae_at_fixed_control (u : ℝ) :
    ∀ᵐ t : ℝ ∂volume, ContDiff ℝ ∞ (field t u) := by
  have h : ∀ᵐ t : ℝ ∂volume, t ≠ u := by
    rw [ae_iff]
    simp
  exact h.mono fun _ ht ↦ field_contDiff_off_graph ht

/-- Each state coordinate partial exists at every state and for every time-control pair. -/
theorem coordinate_partials_exist (t u : ℝ) (z : State) :
    DifferentiableAt ℝ (fun h : ℝ ↦ field t u ((h, z.1.2), z.2)) z.1.1 ∧
    DifferentiableAt ℝ (fun h : ℝ ↦ field t u ((z.1.1, h), z.2)) z.1.2 ∧
    DifferentiableAt ℝ (fun h : ℝ ↦ field t u (z.1, h)) z.2 := by
  rcases z with ⟨⟨x, y⟩, z⟩
  by_cases hp : 0 < x ^ 2 + y ^ 2 + (t - u) ^ 2
  · have hF := (field_contDiffAt_of_positive t u ((x, y), z) hp).differentiableAt (by simp)
    have hx : DifferentiableAt ℝ (fun h : ℝ ↦ ((h, y), z)) x := by fun_prop
    have hy : DifferentiableAt ℝ (fun h : ℝ ↦ ((x, h), z)) y := by fun_prop
    have hz : DifferentiableAt ℝ (fun h : ℝ ↦ ((x, y), h)) z := by fun_prop
    have h₁ := hF.comp x hx
    have h₂ := hF.comp y hy
    have h₃ := hF.comp z hz
    exact ⟨h₁, h₂, h₃⟩
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (t - u)]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (t - u)]
    have hxF : (fun h : ℝ ↦ field t u ((h, y), z)) = fun _ ↦ 0 := by
      funext h; simp [field, gain, hy]
    have hyF : (fun h : ℝ ↦ field t u ((x, h), z)) = fun _ ↦ 0 := by
      funext h; simp [field, gain, hx]
    have hzF : (fun h : ℝ ↦ field t u ((x, y), h)) = fun _ ↦ 0 := by
      funext h; simp [field, gain, hx]
    change DifferentiableAt ℝ (fun h : ℝ ↦ field t u ((h, y), z)) x ∧
      DifferentiableAt ℝ (fun h : ℝ ↦ field t u ((x, h), z)) y ∧
      DifferentiableAt ℝ (fun h : ℝ ↦ field t u ((x, y), h)) z
    rw [hxF, hyF, hzF]
    exact ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _⟩

private theorem gain_lipschitz_left (t u y : ℝ) : LipschitzWith 5 (gain t u · y) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · intro x
    have hh := (coordinate_partials_exist t u ((x, y), 0)).1
    let z : State →L[ℝ] ℝ := snd ℝ (ℝ × ℝ) ℝ
    have hc := z.differentiableAt.comp x hh
    exact hc
  intro x
  let S := x ^ 2 + y ^ 2 + (t - u) ^ 2
  let R := Real.sqrt S
  by_cases hS : 0 < S
  · have hR : 0 < R := Real.sqrt_pos.mpr hS
    have hR2 : R ^ 2 = S := Real.sq_sqrt hS.le
    have hx : |x| ≤ R := by
      apply (sq_le_sq₀ (abs_nonneg x) hR.le).mp
      rw [sq_abs, hR2]
      dsimp [S]
      linarith [sq_nonneg y, sq_nonneg (t - u)]
    have hy : y ^ 2 ≤ R ^ 2 := by
      rw [hR2]
      dsimp [S]
      linarith [sq_nonneg x, sq_nonneg (t - u)]
    have hrad : HasDerivAt (fun s : ℝ ↦ s ^ 2 + y ^ 2 + (t - u) ^ 2) (2 * x) x := by
      simpa [nsmul_eq_mul] using (((hasDerivAt_id x).pow 2).add_const (y ^ 2)).add_const ((t-u)^2)
    have hr : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + y ^ 2 + (t - u) ^ 2))
        (x / R) x := by
      apply (hrad.sqrt hS.ne').congr_deriv
      change (2 * x) / (2 * R) = x / R
      ring
    have hn : HasDerivAt (fun s : ℝ ↦ s ^ 2 * y ^ 2) (2 * x * y ^ 2) x := by
      simpa [nsmul_eq_mul] using ((hasDerivAt_id x).pow 2).mul_const (y ^ 2)
    have hg : HasDerivAt (gain t u · y) (2 * x * y ^ 2 / R ^ 3 - 3 * x ^ 3 * y ^ 2 / R ^ 5) x := by
      apply (hn.div (hr.pow 3) (pow_ne_zero _ hR.ne')).congr_deriv
      change ((2 * x * y ^ 2) * R ^ 3 - (x ^ 2 * y ^ 2) * (3 * R ^ 2 * (x / R))) /
        (R ^ 3) ^ 2 = 2 * x * y ^ 2 / R ^ 3 - 3 * x ^ 3 * y ^ 2 / R ^ 5
      field_simp
    change ‖deriv (gain t u · y) x‖ ≤ (5 : ℝ)
    rw [hg.deriv, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ((add_le_add (show |2 * x * y ^ 2 / R ^ 3| ≤ (2 : ℝ) from ?_)
      (show |3 * x ^ 3 * y ^ 2 / R ^ 5| ≤ (3 : ℝ) from ?_)).trans_eq (by norm_num))
    · rw [abs_div, abs_of_pos (pow_pos hR _), abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg y), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      apply (div_le_iff₀ (pow_pos hR _)).mpr
      calc
        2 * |x| * y ^ 2 ≤ 2 * R * R ^ 2 := by gcongr
        _ = 2 * R ^ 3 := by ring
    · rw [abs_div, abs_of_pos (pow_pos hR _), abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (sq_nonneg y), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      apply (div_le_iff₀ (pow_pos hR _)).mpr
      calc
        3 * |x| ^ 3 * y ^ 2 ≤ 3 * R ^ 3 * R ^ 2 := by gcongr
        _ = 3 * R ^ 5 := by ring
  · have hy : y = 0 := by
      dsimp [S] at hS
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (t - u)]
    have he : (gain t u · y) = fun _ : ℝ ↦ 0 := by
      funext s
      simp [gain, hy]
    rw [he, deriv_const]
    simp

/-- The state field has a uniform Lipschitz constant, including at the singular graph. -/
theorem field_lipschitz_state (t u : ℝ) : LipschitzWith 10 (field t u) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  have hsym (x y : ℝ) : gain t u x y = gain t u y x := by
    simp only [gain, add_comm (x ^ 2) (y ^ 2), mul_comm]
  have hx := (gain_lipschitz_left t u v.1.2).dist_le_mul v.1.1 w.1.1
  have hy := (gain_lipschitz_left t u w.1.1).dist_le_mul v.1.2 w.1.2
  rw [← hsym w.1.1 v.1.2, ← hsym w.1.1 w.1.2] at hy
  have hfst : dist v.1.1 w.1.1 ≤ dist v w :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hsnd : dist v.1.2 w.1.2 ≤ dist v w :=
    (le_max_right _ _).trans (le_max_left _ _)
  calc
    dist (field t u v) (field t u w) = dist (gain t u v.1.1 v.1.2) (gain t u w.1.1 w.1.2) := by
      simp [field, Prod.dist_eq]
    _ ≤ dist (gain t u v.1.1 v.1.2) (gain t u w.1.1 v.1.2) +
        dist (gain t u w.1.1 v.1.2) (gain t u w.1.1 w.1.2) := dist_triangle _ _ _
    _ ≤ (5 : ℝ) * dist v.1.1 w.1.1 + 5 * dist v.1.2 w.1.2 := add_le_add hx hy
    _ ≤ (10 : ℝ) * dist v w := by linarith

/-- Time, control, and state together give a continuous field, even at the singular point. -/
theorem field_continuous : Continuous (fun q : ℝ × ℝ × State ↦ field q.1 q.2.1 q.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let w : State := p.2.2
  have hfixed : Continuous (fun q : ℝ × ℝ × State ↦ field q.1 q.2.1 w) := by
    by_cases hw : w.1 = 0
    · have h : (fun q : ℝ × ℝ × State ↦ field q.1 q.2.1 w) = fun _ ↦ 0 := by
        funext q
        simp [field, gain, hw]
      rw [h]
      exact continuous_const
    have hw' : 0 < w.1.1 ^ 2 + w.1.2 ^ 2 := by
      by_contra! h
      apply hw
      have hx : w.1.1 = 0 := by nlinarith [sq_nonneg w.1.1, sq_nonneg w.1.2]
      have hy : w.1.2 = 0 := by nlinarith [sq_nonneg w.1.1, sq_nonneg w.1.2]
      exact Prod.ext hx hy
    let rad (q : ℝ × ℝ × State) := w.1.1 ^ 2 + w.1.2 ^ 2 + (q.1 - q.2.1) ^ 2
    have hrad : Continuous rad := by unfold rad; fun_prop
    have hdenom (q : ℝ × ℝ × State) : (Real.sqrt (rad q)) ^ 3 ≠ 0 := by
      apply pow_ne_zero
      exact (Real.sqrt_pos.mpr (lt_of_lt_of_le hw' (le_add_of_nonneg_right (sq_nonneg _)))).ne'
    exact continuous_const.prodMk (continuous_const.div (hrad.sqrt.pow 3) hdenom)
  have hd : Tendsto (fun q : ℝ × ℝ × State ↦ dist q.2.2 w) (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun q : ℝ × ℝ × State ↦ dist q.2.2 w) :=
      continuous_snd.snd.dist continuous_const
    simpa only [w, dist_self] using (hc.continuousAt (x := p)).tendsto
  have hd' := (tendsto_const_nhds (x := (10 : ℝ))).mul hd
  have hc := (tendsto_iff_dist_tendsto_zero.mp (hfixed.continuousAt (x := p)).tendsto)
  change Tendsto (fun q : ℝ × ℝ × State ↦ field q.1 q.2.1 q.2.2) (𝓝 p) (𝓝 (field p.1 p.2.1 w))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun q : ℝ × ℝ × State ↦
    10 * dist q.2.2 w + dist (field q.1 q.2.1 w) (field p.1 p.2.1 w))
    (fun _ ↦ dist_nonneg) (fun q ↦ ?_) ?_
  · exact (dist_triangle _ (field q.1 q.2.1 w) _).trans
      (add_le_add ((field_lipschitz_state q.1 q.2.1).dist_le_mul q.2.2 w) le_rfl)
  · simpa only [mul_zero, add_zero] using hd'.add hc

/-- At the nominal state each coordinate partial exists and is zero, even on the graph. -/
theorem nominal_coordinate_partials (t u : ℝ) :
    HasDerivAt (fun h : ℝ ↦ field t u ((h, 0), 0)) 0 0 ∧
    HasDerivAt (fun h : ℝ ↦ field t u ((0, h), 0)) 0 0 ∧
    HasDerivAt (fun h : ℝ ↦ field t u ((0, 0), h)) 0 0 := by
  have hx : (fun h : ℝ ↦ field t u ((h, 0), 0)) = fun _ ↦ 0 := by
    funext h; simp [field, gain]
  have hy : (fun h : ℝ ↦ field t u ((0, h), 0)) = fun _ ↦ 0 := by
    funext h; simp [field, gain]
  have hz : (fun h : ℝ ↦ field t u ((0, 0), h)) = fun _ ↦ 0 := by
    funext h; simp [field, gain]
  rw [hx, hy, hz]
  exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩

/-- Along the actual control graph, the nominal state map is not Fréchet differentiable. -/
theorem not_nominal_frechet_on_graph (t : ℝ) :
    ¬ DifferentiableAt ℝ (field t t) (0 : State) := by
  intro h
  let line : ℝ →L[ℝ] State := (ContinuousLinearMap.id ℝ ℝ).smulRight initialDirection
  let z : State →L[ℝ] ℝ := snd ℝ (ℝ × ℝ) ℝ
  have ha : DifferentiableAt ℝ (fun x : ℝ ↦ z (field t t (line x))) 0 := by
    have hl := line.differentiableAt (x := (0 : ℝ))
    have hh : DifferentiableAt ℝ (field t t) (line 0) := by simpa only [map_zero] using h
    exact z.differentiableAt.comp 0 (hh.comp 0 hl)
  have he : (fun x : ℝ ↦ z (field t t (line x))) = fun x ↦ |x| / (2 * Real.sqrt 2) := by
    funext x
    change gain t t (x * 1) (x * 1) = _
    simpa only [mul_one] using gain_on_graph_diagonal t x
  rw [he] at ha
  have hd := ha.mul_const (2 * Real.sqrt (2 : ℝ))
  have hrecover : (fun x : ℝ ↦ |x| / (2 * Real.sqrt 2) * (2 * Real.sqrt 2)) = abs := by
    funext x
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) sqrt_two_ne)
  rw [hrecover] at hd
  exact not_differentiableAt_abs_zero hd

/-- The constant classical adjoint produced by the zero matrix of coordinate partials
cannot satisfy the two endpoint conditions and nontriviality. -/
theorem no_nontrivial_classical_adjoint_from_partials :
    ¬ ∃ (c : ℝ) (p : ℝ → Dual),
      AbsolutelyContinuousOnInterval p 0 1 ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), HasDerivAt p 0 t) ∧
      p 1 = c • terminalCost ∧ p 0 initialDirection = 0 ∧
      ¬ (c = 0 ∧ ∀ t ∈ Icc 0 1, p t = 0) := by
  rintro ⟨c, p, hAC, hder, hterminal, hinitial, hn⟩
  have hder' : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt p 0 t := by
    simpa only [uIcc_of_le zero_le_one] using (ae_restrict_iff' measurableSet_Icc).mp hder
  obtain ⟨v, hv⟩ := hAC.const_of_ae_hasDerivAt_zero hder'
  rw [uIcc_of_le zero_le_one] at hv
  have hc : c = 0 := by
    have he := congrArg (fun l : Dual ↦ l initialDirection) hterminal
    rw [hv 1 (right_mem_Icc.mpr zero_le_one), ← hv 0 (left_mem_Icc.mpr zero_le_one), hinitial] at he
    norm_num [terminalCost, initialDirection, initialState] at he ⊢
    linarith
  apply hn
  refine ⟨hc, fun t ht ↦ (hv t ht).trans ?_⟩
  simpa only [hc, zero_smul, hv 1 (right_mem_Icc.mpr zero_le_one)] using hterminal

end OptimalControl.CoordinatePartialPMPObstruction

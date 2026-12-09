/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.Analysis.Convex.MeasurableCaratheodory
public import DynamicalSystems.OptimalControl.ContinuousTime.FiniteRelaxedAdmissible

/-!
# Measurable reduction of relaxed support

A finite relaxed trajectory can be represented at the Carathéodory support
size while preserving its exact velocity-cost moment almost everywhere.
This extends fixed-support optimality to arbitrary finite comparison mixtures
without changing the original trajectory or its boundary data.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace OptimalControl.FiniteRelaxedAdmissiblePair

variable {E U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U]

/-- Compress the measurable atom list of an actual relaxed trajectory.
The moment vectors contain both velocity and running cost, so the trajectory,
endpoint constraint and entire Bolza objective are preserved. -/
theorem exists_reduce_support {P : FiniteRelaxedBolzaData E U} {N : ℕ}
    (p : FiniteRelaxedAdmissiblePair N P) (hN : 0 < N)
    (hm : AEMeasurable (fun t (i : Fin N) ↦
      (P.dynamics (t, p.path t, (p.control t).2 i),
        P.runningCost (t, p.path t, (p.control t).2 i)))
      (volume.restrict (Icc (p.startTime : ℝ) (p.endTime : ℝ)))) :
    ∃ q : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P,
      q.startTime = p.startTime ∧ q.endTime = p.endTime ∧ q.path = p.path ∧
        q.objective = p.objective := by
  classical
  let S := Icc (p.startTime : ℝ) (p.endTime : ℝ)
  let μ := volume.restrict S
  let X (t : ℝ) (i : Fin N) :=
    (P.dynamics (t, p.path t, (p.control t).2 i), P.runningCost (t, p.path t, (p.control t).2 i))
  have hs : ∀ᵐ t ∂μ, (∀ i, 0 ≤ (p.control t).1 i) ∧ (∑ i, (p.control t).1 i) = 1 :=
    p.graph_mem.mono fun t ht ↦ ⟨ht.1, ht.2.1⟩
  have hM : AEMeasurable X μ := hm
  obtain ⟨w, idx, hw, hidx, hnorm, hmoment'⟩ :=
    DynamicalSystems.ConvexAnalysis.exists_measurable_fin_convexCombination_reduction_ae
      hN μ (hM.mk X) (fun t ↦ (p.control t).1) hM.measurable_mk p.measurable_control.fst hs
  have hmoment : ∀ᵐ t ∂μ, (∑ i, w t i • X t (idx t i)) = ∑ i, (p.control t).1 i • X t i := by
    filter_upwards [hM.ae_eq_mk, hmoment'] with t ht he
    simpa only [ht] using he
  let u (t : ℝ) := (w t, fun i ↦ (p.control t).2 (idx t i))
  have hu : Measurable u := hw.prodMk (Measurable.of_eval fun i ↦ by
    have hc : Measurable (fun x : Fin N × ℝ ↦ (p.control x.2).2 x.1) :=
      measurable_from_prod_countable_right fun j ↦
        (measurable_pi_apply j).comp p.measurable_control.snd
    exact hc.comp (((measurable_pi_apply i).comp hidx).prodMk measurable_id))
  have huG : ∀ᵐ t ∂μ, (t, p.path t, u t) ∈ finiteRelaxedControlGraph _ P.controlGraph :=
    p.graph_mem.mono fun t ht ↦ ⟨(hnorm t).1, (hnorm t).2, fun i ↦ ht.2.2 (idx t i)⟩
  have hvel : (fun t ↦ finiteRelaxedVelocity _ P.dynamics (t, p.path t, u t)) =ᵐ[μ]
      p.velocity := hmoment.mono fun t ht ↦ by
    simpa [finiteRelaxedVelocity, u, X, velocity, Prod.fst_sum] using congrArg Prod.fst ht
  have hcost : (fun t ↦ finiteRelaxedRunningCost _ P.runningCost (t, p.path t, u t)) =ᵐ[μ]
      p.cost := hmoment.mono fun t ht ↦ by
    simpa [finiteRelaxedRunningCost, u, X, cost, Prod.snd_sum, smul_eq_mul] using
      congrArg Prod.snd ht
  let q : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P :=
    { startTime := p.startTime
      endTime := p.endTime
      time_lt := p.time_lt
      path := p.path
      control := u
      measurable_control := hu
      continuous_path := p.continuous_path
      state_mem := p.state_mem
      graph_mem := huG
      velocity_integrable := p.velocity_integrable.congr hvel.symm
      cost_integrable := p.cost_integrable.congr hcost.symm
      integral_law := fun s hs t ht hst ↦ by
        rw [p.integral_law s hs t ht hst]
        apply integral_congr_ae
        exact ae_mono (Measure.restrict_mono_set volume
          ((Ioc_subset_Icc_self : Ioc s t ⊆ Icc s t).trans
            (Icc_subset_Icc hs.1 ht.2))) (Filter.EventuallyEq.symm hvel)
      boundary_mem := p.boundary_mem }
  refine ⟨q, rfl, rfl, rfl, ?_⟩
  unfold objective
  congr 1
  exact integral_congr_ae hcost

/-- Fixed-horizon optimality at the Carathéodory support size supplies the
same cost comparison against any larger finite atom law with measurable
sampled velocity and cost. -/
theorem objective_le_of_optimal_support_bound {P : FiniteRelaxedBolzaData E U}
    (p : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P)
    (hopt : ∀ q : FiniteRelaxedAdmissiblePair (Module.finrank ℝ (E × ℝ) + 1) P,
      q.startTime = p.startTime → q.endTime = p.endTime → p.objective ≤ q.objective)
    {N : ℕ} (q : FiniteRelaxedAdmissiblePair N P) (hN : 0 < N)
    (ha : q.startTime = p.startTime) (hb : q.endTime = p.endTime)
    (hm : AEMeasurable (fun t (i : Fin N) ↦
      (P.dynamics (t, q.path t, (q.control t).2 i),
        P.runningCost (t, q.path t, (q.control t).2 i)))
      (volume.restrict (Icc (q.startTime : ℝ) (q.endTime : ℝ)))) :
    p.objective ≤ q.objective := by
  obtain ⟨r, hr₁, hr₂, _, hcost⟩ := q.exists_reduce_support hN hm
  rw [← hcost]
  exact hopt r (hr₁.trans ha) (hr₂.trans hb)

end OptimalControl.FiniteRelaxedAdmissiblePair

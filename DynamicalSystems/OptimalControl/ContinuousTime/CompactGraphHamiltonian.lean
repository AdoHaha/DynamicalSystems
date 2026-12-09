/-
Copyright (c) 2026 Igor Zubrycki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Zubrycki
-/
module

public import DynamicalSystems.Mathlib.MeasureTheory.MeasurableSigmaCompactLift
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Hamiltonian localization on compact time-varying control graphs

A countable family of measurable selections is dense in each compact graph
fiber. This turns the integral inequalities for patched comparisons into
a pointwise inequality on one common full-measure set.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace

namespace OptimalControl

variable {T U : Type*}
  [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]

/-- A compact control graph with nonempty fibers admits countably many
measurable selections whose values are dense in each fiber. -/
theorem exists_measurable_dense_compactGraph (G : Set (T × U)) (hG : IsCompact G)
    {u₀ : T → U} (hu₀ : Measurable u₀) (hmem₀ : ∀ t, (t, u₀ t) ∈ G) :
    ∃ (u : ℕ × ℕ → T → U), (∀ n, Measurable (u n)) ∧ (∀ n t, (t, u n t) ∈ G) ∧
      ∀ t v, (t, v) ∈ G → v ∈ closure (range fun n ↦ u n t) := by
  classical
  by_cases hn : Nonempty U
  · let _ := hn
    let B (n : ℕ × ℕ) := Metric.closedBall (denseSeq U n.1) (1 / ((n.2 : ℝ) + 1))
    have hselect (n : ℕ × ℕ) : ∃ v : T → U, Measurable v ∧ (∀ t, (t, v t) ∈ G) ∧
         ∀ t w, (t, w) ∈ G → w ∈ B n → v t ∈ B n := by
      let S : Set (T × U) := G ∩ Prod.snd ⁻¹' B n
      by_cases hS : S.Nonempty
      · let _ : Nonempty S := hS.coe_sort
        let z : S := Classical.choice inferInstance
        have hK : IsCompact S := hG.inter_right (Metric.isClosed_closedBall.preimage continuous_snd)
        let _ : CompactSpace S := isCompact_iff_compactSpace.mp hK
        let π : S → T := fun s ↦ s.1.1
        have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
        have hπr : MeasurableSet (range π) := by
          exact (isCompact_range hπ).isClosed.measurableSet
        let r := (range π).piecewise id fun _ ↦ π z
        have hr : Measurable r := measurable_id.piecewise hπr measurable_const
        have hrr (t : T) : r t ∈ range π := by
          by_cases ht : t ∈ range π
          · simpa only [r, piecewise_eq_of_mem _ _ _ ht, id_eq] using ht
          · simp only [r, piecewise_eq_of_notMem _ _ _ ht, mem_range_self]
        obtain ⟨sel, hsel, hselr⟩ :=
          DynamicalSystems.MeasurableLift.exists_measurable_lift_of_continuous_sigmaCompact
            π r hπ hr hrr
        let v := (range π).piecewise (fun t ↦ (sel t : T × U).2) u₀
        have hv (t) (ht : t ∈ range π) : t = (sel t : T × U).1 := by
          have hh := hselr t
          simpa only [r, π, piecewise_eq_of_mem _ _ _ ht, id_eq] using hh.symm
        refine ⟨v, ((measurable_snd.comp measurable_subtype_coe).comp hsel).piecewise hπr hu₀,
          ?_, ?_⟩
        · intro t
          by_cases ht : t ∈ range π
          · have hm := (sel t).2.1
            change ((sel t : T × U).1, (sel t : T × U).2) ∈ G at hm
            rw [← hv t ht] at hm
            simpa only [v, piecewise_eq_of_mem _ _ _ ht] using hm
          · simpa only [v, piecewise_eq_of_notMem _ _ _ ht] using hmem₀ t
        · intro t w htw hw
          have ht : t ∈ range π := ⟨⟨(t, w), htw, hw⟩, rfl⟩
          have hm : (sel t : T × U).2 ∈ B n := (sel t).2.2
          simpa only [v, piecewise_eq_of_mem _ _ _ ht] using hm
      · exact ⟨u₀, hu₀, hmem₀, fun t w htw hw ↦ (hS ⟨(t, w), htw, hw⟩).elim⟩
    choose u hu huG huB using hselect
    refine ⟨u, hu, huG, ?_⟩
    intro t v hv
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    let r : ℝ := 1 / ((k : ℝ) + 1)
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ :=
      Metric.mem_closure_iff.mp (denseRange_denseSeq U v) r hr
    have hj' : dist (denseSeq U j) v < r := by rwa [dist_comm]
    have hvB : v ∈ B (j, k) := Metric.mem_closedBall.mpr hj.le
    have huB' : dist (u (j, k) t) (denseSeq U j) ≤ r := huB _ t v hv hvB
    refine ⟨u (j, k) t, mem_range_self _, ?_⟩
    have ht := (dist_triangle (u (j, k) t) (denseSeq U j) v).trans
      (add_le_add huB' hj'.le)
    rw [dist_comm]
    linarith
  · let u (_ : ℕ × ℕ) := u₀
    exact ⟨u, fun _ ↦ hu₀, fun _ ↦ hmem₀, fun _ v _ ↦ (hn ⟨v⟩).elim⟩

/-- Comparisons of the reference Hamiltonian integral on measurable time
subsets give a common pointwise inequality over all controls in the graph.
The reference may be the average Hamiltonian of a relaxed law. -/
theorem ae_le_on_compactGraph_of_setIntegral_le {μ : Measure T}
    (G : Set (T × U)) (hG : IsCompact G) (H : T → U → ℝ)
    (u : T → U) (hu : Measurable u) (huG : ∀ t, (t, u t) ∈ G)
    {h : T → ℝ} (hh : Integrable h μ)
    (hint : ∀ v : T → U, Measurable v → (∀ t, (t, v t) ∈ G) →
      Integrable (fun t ↦ H t (v t)) μ)
    (hcont : ∀ᵐ t ∂μ, Continuous (H t))
    (hmin : ∀ v : T → U, Measurable v → (∀ t, (t, v t) ∈ G) →
      ∀ s : Set T, MeasurableSet s → (∫ t in s, h t ∂μ) ≤ ∫ t in s, H t (v t) ∂μ) :
    ∀ᵐ t ∂μ, ∀ w, (t, w) ∈ G → h t ≤ H t w := by
  obtain ⟨v, hv, hvG, hdense⟩ := exists_measurable_dense_compactGraph G hG hu huG
  have hae (n : ℕ × ℕ) : ∀ᵐ t ∂μ, h t ≤ H t (v n t) :=
    ae_le_of_forall_setIntegral_le hh (hint (v n) (hv n) (hvG n)) fun s hs _ ↦
      hmin (v n) (hv n) (hvG n) s hs
  filter_upwards [ae_all_iff.2 hae, hcont] with t ht hc w hw
  exact (isClosed_le continuous_const hc).closure_subset_iff.mpr
    (range_subset_iff.mpr ht) (hdense t w hw)

end OptimalControl

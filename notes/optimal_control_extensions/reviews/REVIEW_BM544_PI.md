# Adversarial review — BM Theorem 5.4.4 assembly (r4c-worker)

**Reviewer:** PI (adversarial). **Branch:** `remaining-optimal-control-r4c-worker`, worktree
`.worktrees/r4c-worker`, commits `4ead5e0..e9cf7c1` (head `e9cf7c1`).
**Headlines attacked:**
- `OptimalControl.exists_relaxedMinimizer_of_weakCesariProperty`
  (`DynamicalSystems/OptimalControl/ContinuousTime/CesariRelaxedMinimizer.lean:180`)
- `OptimalControl.exists_ordinaryMinimizer_of_weakCesariProperty_of_convex` (`…:351`)

## Top-line verdict: **accept-with-changes**

The two headlines are **genuine**: they construct an *actual* `FiniteRelaxedAdmissiblePair N P`
(and, in the convex case, an ordinary repeated-atom control along the same trajectory) that is
minimal over the *actual* competitor predicate, from an actual equi-AC minimizing sequence. No
weak limit, uniform-integrability certificate, limiting-feasibility datum, objective-limit, or
optimality certificate is hidden in the hypotheses. `hcesari` is genuinely consumed by the
Mazur/Fatou lower-closure step, not decorative. The build/axiom/token claims reproduce. I found
**no wrong theorem and no hidden hypothesis**. The changes requested are about *scope honesty and
documentation*, not mathematics:

1. The headline is stated for **arbitrary** `N` and **without** `[FiniteDimensional ℝ E]`. Its
   `P.relaxedEpigraph N` equals BM's `Q⁺ᵣ` only under `N ≥ finrank ℝ E + 2` and finite dimension
   (`finiteRelaxedVelocityCostSet_eq_convexHull`). No named corollary performs that instantiation,
   so the literal equation “this *is* BM 5.4.4” is not a declaration of the branch.
2. `exists_ordinaryMinimizer…` assumes convexity on **all** of `P.stateDomain`, whereas BM asks for
   convexity on `R` only — a strictly stronger hypothesis than needed.
3. Several module docstrings now state that the Cesari assembly / variable-endpoint problem
   “remain separate” or is “absent”, which is stale and contradicts the new file.
4. Some intermediate theorems (`FiniteRelaxedExistence.exists_limit_finiteRelaxedControl_of_unifIntegrable`,
   the fixed-interval `CesariCompactnessArgument.exists_integralMinimizer_of_weakCesariProperty`) are
   now subsumed by the moving-interval chain.

---

## 1. Is the theorem genuine? (no hidden bridge)

**Yes.** The conclusion
```
∃ q : FiniteRelaxedAdmissiblePair N P, ∀ z : FiniteRelaxedAdmissiblePair N P, q.objective ≤ z.objective
```
is built, not assumed:

- `q` is assembled in `exists_admissibleRelaxedPair_objective_le`
  (`CesariRelaxedMinimizer.lean:37–167`) from the extraction output `x, v, l, r, cost` and the
  measurable selector output `u`. Its fields are all discharged: `continuous_path` from
  `continuousOn_intervalPathValue`; `state_mem` from `mem_compact_of_tendsto_extendedPaths`
  (`FiniteRelaxedSourceSequence.lean:120`) composed with `hRD`; `integrity`/`graph_mem` from the
  selector; `integral_law` from the extraction's limiting law; `boundary_mem` from the extraction's
  limiting boundary membership.
- The lower-closure lemma used by the extraction (`exists_integrable_cost_epigraph_of_weak_Lp_tendsto_of_eventually_mem`,
  `CesariExistenceArgument.lean:435`) constructs the limiting cost majorant; then
  `exists_integrable_finiteRelaxedControl_of_integrable_lowerBound_of_continuousOn`
  (`FiniteRelaxedRelativeEpigraph.lean:151`) turns the epigraph point into measurable weights/atoms.
- Minimality is proved by contradiction (`CesariRelaxedMinimizer.lean:240–243`): if some competitor
  `z` beat `q`, then along the convergent subsequence `p (j n)` one gets `m ≤ z.objective + ε < m`.
  This is a valid comparison against **every** `z`, so minimality is not vacuous.

**No hidden certificates.** Inspecting the binder list of `exists_relaxedMinimizer_of_weakCesariProperty`
(`lean_file_outline`): it contains only BM's data hypotheses (`hC, hf, hc, β, hβ, hlower, hB, hBtime,
hg`), the source sequence `p`, BM's `hmin` (minimizing-sequence condition), the compact range
`R, hR, hRD, hstate`, equi-AC `hAC`, and `hcesari`. There is **no** hypothesis of the form “assume a
weak limit / assume the limit is feasible / assume the objective converges to the infimum / assume an
optimizer exists.” The limit `m` is obtained as a cluster point of the objective sequence
(`CesariRelaxedMinimizer.lean:225–231`), i.e. derived, not supplied.

## 2. Load-bearing hypotheses

`hcesari` is **genuinely consumed**. Exact chain:

`CesariRelaxedMinimizer.lean:59` (`hshiftcesari`, via `hasWeakCesariProperty_shiftedVelocityCostSet`,
`CesariCostShift.lean:63`) → `exists_limit_endpoints_objective_epigraph_of_unifIntegrable`
(`CesariMovingInterval.lean:274`) → `exists_limit_endpoints_cost_epigraph_of_unifIntegrable`
(`CesariMovingInterval.lean:90`) → `exists_integrable_cost_epigraph_of_weak_Lp_tendsto_of_eventually_mem`
(`CesariExistenceArgument.lean:435`) → `ae_velocityCost_liminf_mem_and_lintegral_le_of_eventually_mem`
(`…:279`) → `velocityCost_liminf_mem_of_weakCesariProperty_of_eventually_mem` (`…:231`), which invokes
`HasWeakCesariProperty` exactly at the Mazur-convex-hull/Fatou closure point
(`mem_of_weakCesariProperty_of_eventually_mem_of_tail_convexHull`, `…:204`). The assumption is not
decorative; it is the only way the limiting `(v, cost)` re-enters the epigraph.

`lean_minimal_hypotheses` on `exists_relaxedMinimizer_of_weakCesariProperty` reports **every explicit
binder as load-bearing** (dropping any one fails elaboration). Caveat: for a statement whose later
binders mention earlier ones the tool reports cascading type errors, so this confirms “no unused
binder” rather than independent necessity. Manual inspection of the report's hypothesis table:

| Input | Verdict | Where used |
|---|---|---|
| `hC` (closed graph) | used | selector `isClosed_finiteRelaxedControlGraph` (`FiniteRelaxedEpigraph.lean`) via `FiniteRelaxedRelativeEpigraph.lean:151` |
| `hf` (continuous dynamics on graph) | used | `continuousOn_finiteRelaxedVelocity` (`FiniteRelaxedRelativeEpigraph.lean:33`) |
| `hc` (lsc cost on graph) | used | `lowerSemicontinuousOn_finiteRelaxedRunningCost` (`FiniteRelaxedEpigraph.lean`) |
| `β, hβ, hlower` | used | shift (`shiftedCost*`, `FiniteRelaxedSourceSequence.lean:34–60`) and selector lower bound |
| `hB, hBtime` | used | passed to extraction; `hlr`/`time_lt` of `q` derived from `hBtime` on limit |
| `hg` | used | `lowerSemicontinuousOn_compensatedTerminalCost` (`IntegralCostShift.lean`) and Step-5 terminal comparison |
| `p`, `hmin` | used | source, subsequence + competitor comparison |
| `R, hR, hRD, hstate` | used | Ascoli/compactness, endpoint lower bound `A`, `q.state_mem` |
| `hAC` | used | `unifIntegrable_extendedVelocityLp_of_equiAC` (`FiniteRelaxedAdmissible.lean:218`) |
| `hcesari` | used | lower closure (chain above) |

`IsRelaxedMinimizingSequence` (`CesariRelaxedMinimizer.lean:171`) is the correct condition: it is
`∀ q ε>0, ∀ᶠ n, J(p n) ≤ J(q)+ε`, i.e. `limsup J(p n) ≤ inf_q J(q)`. It does **not** presuppose that
the infimum is finite or attained, and it is what the final contradiction consumes. (It is slightly
weaker than BM's “`J(p n) → inf`”, but sufficient; BM also assumes the minimizing sequence outright.)

## 3. Faithfulness of the encoding

`FiniteRelaxedBolzaData`/`FiniteRelaxedAdmissiblePair` (`FiniteRelaxedAdmissible.lean:34,53`) render
BM (5.4.2)–(5.4.5): simplex weights, atoms in the control graph, weighted velocity/running cost,
integral law on every ordered subinterval, and the endpoint boundary condition. This is exactly the
book's finite-atomic relaxation, since BM itself converts the relaxed problem to the ordinary problem
with controls `v = (p, u₁,…,u_{n+2})` (text ~6299–6320).

- **Atom count.** `finiteRelaxedVelocityCostSet_eq_convexHull` (`FiniteRelaxedConvexHull.lean:89`)
  proves `constrainedVelocityCostSet(finiteRelaxedControlGraph N C, …) = convexHull(constrainedVelocityCostSet C …)`
  under `[FiniteDimensional ℝ E]` and `finrank ℝ E + 2 ≤ N`. The dimension argument is correct
  (`Module.finrank_prod` gives `finrank (E×ℝ)+1 = finrank E+2 ≤ N`, fed to
  `exists_fin_convexCombination_of_mem_convexHull`, `FiniteCaratheodory.lean`). So **`N = finrank+2`
  is the right count**, and `finiteRelaxedVelocityCostSet_subset_of_convex`
  (`FiniteRelaxedConvexHull.lean:102`) correctly converts relaxed to ordinary membership under
  convexity.
- **Caveat (scope, not error).** The headlines are stated for arbitrary `N` and *without*
  `[FiniteDimensional ℝ E]`, so their `hcesari` is on the concrete finite-atomic epigraph
  `P.relaxedEpigraph N` (`FiniteRelaxedAdmissible.lean`). For `N < finrank+2` (or
  infinite-dimensional `E`) this is a *different*, smaller epigraph than BM's `Q⁺ᵣ`. The theorems are
  therefore correct statements about the explicitly fixed finite-atom problem, but they do not, as
  written, **state** BM 5.4.4 for `Q⁺ᵣ`; the identification is only available through the equality
  above plus `N ≥ finrank+2`. Recommended change: add a corollary that fixes `N = finrank ℝ E + 2`
  under `[FiniteDimensional ℝ E]` and rewrites `hcesari` across that equality (a one-line use of
  `hasWeakCesariProperty_congr_at_time`, `CesariMovingInterval.lean:48`).
- Minor: `graph_mem` is only almost-everywhere, whereas BM (5.4.5) is pointwise. Standard for
  measurable relaxed controls; not a defect.

## 4. The chain

I checked each link; none is unjustified.

- **Equi-AC ⇒ uniform integrability.** `unifIntegrable_extendedVelocityLp_of_equiAC`
  (`FiniteRelaxedAdmissible.lean:218`) → `unifIntegrable_zeroExtension_of_equiAC`
  (`IntegralTrajectoryExtension.lean:134`) → `EquiAbsolutelyContinuousOn.clamp` +
  `EquiAbsolutelyContinuousOn.unifIntegrable_Icc` (`ClassicalEquiAbsoluteContinuityUniformIntegrable.lean`)
  → `sum_withDensity_enorm_le` (`ClassicalEquiAbsoluteContinuityVariation.lean:209`) →
  `withDensity_enorm_Ioc_eq_eVariationOn` (`…:95`). The no-cancellation step (variation of the
  density vector measure equals the integral of the norm) and the semiring approximation are both
  present; the classical modulus definition (`ClassicalEquiAbsoluteContinuity.lean:99`) matches BM's
  finite-disjoint-interval equi-AC. Sound.
- **Moving interval / endpoint extension.** `exists_uniform_limit_endpoints_weak_L1_integral_law`
  (`MovingIntervalCompactness.lean`) combines uniform (Ascoli) trajectory extraction with weak-L1
  cluster extraction and endpoint subsequences; outer constancy and the ambient subinterval law are
  conclusions (`integral_difference_law_on_subinterval`, `MovingIntervalCompactness.lean:79`). Sound.
- **Integrable lower-bound shift + primitive compensation.** `compensatedTerminalCost`,
  `compensated_objective_eq` (`IntegralCostShift.lean:57,76`), `shiftedCost_nonneg` /
  `shifted_objective_eq` / `shifted_epigraph_mem` (`FiniteRelaxedSourceSequence.lean:34–108`).
  Weak property (Q) is transported by the fixed-time affine shift
  (`CesariCostShift.lean:63`), and selection is done against the **original** lsc cost
  (`FiniteRelaxedRelativeEpigraph.lean`), never against the shifted cost. Sound.
- **Mazur/Fatou lower closure.** `exists_integrable_cost_epigraph_of_weak_Lp_tendsto_of_eventually_mem`
  (`CesariExistenceArgument.lean:435`) uses `exists_weights_ae_tendsto_of_weak_Lp_tendsto` (Mazur) and
  the liminf/Fatou argument in `ae_velocityCost_liminf_mem_and_lintegral_le_of_eventually_mem`
  (`…:279`). `hcesari` is consumed at (`…:231`). Sound.
- **Measurable selection.** `exists_measurable_finiteRelaxedControl_of_epigraph_of_continuousOn` /
  `exists_integrable_finiteRelaxedControl_of_integrable_lowerBound_of_continuousOn`
  (`FiniteRelaxedRelativeEpigraph.lean:100,151`) → sigma-compact AE lift
  (`MeasurableRelativeEpigraphLift.lean:34`). Only relative continuity of dynamics and relative lsc
  of cost are needed; no global extension. Sound.
- **Objective restoration.** `hrestore` + `hqbound` (`CesariRelaxedMinimizer.lean:143–166`) show
  `q.objective ≤ terminal + ∫(cost+β) = g(endpoint) + ∫cost ≤ m`. Sound.

I found no gap or unjustified passage. The two integral laws (ambient vs moving subinterval) are
consistently kept distinct and bridged by `Measure.restrict_restrict`/`inter_eq_left`.

## 5. Ordinary conclusion

`exists_ordinaryRelaxedPair_objective_le` (`CesariRelaxedMinimizer.lean:250`) is correct:

- A fixed weight vector `w` is drawn from a genuine graph-feasible time `t₀` (`p.graph_mem.exists`,
  possible because `start<end`), so `w ≥ 0`, `∑ w = 1` hold for **all** `t`.
- The control `c t = (w, fun _ ↦ u t)` therefore gives, for *every* `t` (not merely a.e.),
  `q.velocity t = (∑ w)·dynamics(t,q.path t,u t) = dynamics(…)` and likewise cost
  (`hcv`, `hcc`). The selector supplies `u` measurable and `(t, x t, u t) ∈ controlGraph` a.e.,
  and `q` preserves the trajectory, the boundary, and the integral law.
- `hobj : q.objective ≤ p.objective` then composes with the relaxed minimality
  (`exists_ordinaryMinimizer…:368–370`).

Two honest qualifications:
- `hconvex` is required on **all** `z ∈ P.stateDomain`, while the proof only uses it at
  `(t, q.path t)` (hence on the compact range `R`); BM assumes it on `R`. This is a strictly stronger
  hypothesis than necessary — worth weakening to `∀ z ∈ R, …` if tightness matters.
- There is no separate `OrdinaryAdmissiblePair` predicate; “ordinary” means the repeated-atom
  representative. Optimality is stated over the relaxed class, which entails optimality for any
  embedded ordinary subclass, but no embedding lemma is named.

## 6. Reuse (P1)

- No name shadowing: `exists_relaxedMinimizer_of_weakCesariProperty` and
  `exists_ordinaryMinimizer_of_weakCesariProperty_of_convex` are new and distinct from the R4a
  convex-velocity results (`exists_relaxed_minimizer`, `exists_ordinary_minimizer*`,
  `exists_optimalPair_of_convex_velocity_with_weakCesari_byproduct`). Crucially, the new headline
  does **not** route through the R4a byproduct; it uses the genuine Cesari lower closure.
- Redundancy / superseded declarations:
  `FiniteRelaxedExistence.exists_limit_finiteRelaxedControl_of_unifIntegrable` is not referenced by
  the headline (only audited in `DynamicalSystemsTest/R4CFiniteRelaxed.lean`), and
  `CesariCompactnessArgument.exists_integralMinimizer_of_weakCesariProperty` (fixed interval) is
  subsumed by the moving-interval headline. `exists_limit_control_of_unifIntegrable_constrained_epigraph`
  is likewise only tested, not consumed. Consider consolidating or marking these as historical
  slices.
- `CesariExistence.lean`'s module docstring still says the Cesari route “is absent” and that the
  existence corollary is “not BM Theorem 5.4.4”; `CesariCompactnessArgument.lean:20–21` and
  `CesariMovingInterval.lean:20–22` still say the assembly “remains separate”. These contradict the
  new file. (The report explicitly chose to preserve existing docstrings, but this now misleads.)

## 7. Axioms / tokens / build

Re-verified in the worktree:

- `lake build DynamicalSystems` → **`Build completed successfully (4285 jobs)`**, exit 0.
- `lake env lean` on each of `CesariRelaxedMinimizer`, `CesariMovingInterval`,
  `FiniteRelaxedSourceSequence`, `FiniteRelaxedConvexHull`, `MeasurableRelativeEpigraphLift`,
  `MovingIntervalStateConstraints`, `FiniteRelaxedAdmissible`, `FiniteRelaxedRelativeEpigraph`,
  `IntegralCostShift`, `CesariCostShift` → exit 0, **zero warnings** each.
- `DynamicalSystemsTest/R4CMinimizer.lean` and `R4CCompactness`/`R4CMovingInterval`/`R4CFiniteRelaxed`/
  `R4CStateConstraints` → exit 0. `#print axioms` on both headlines:
  `[propext, Classical.choice, Quot.sound]` only.
- Proof-escape scan (block/line-comment aware, matching the script's Python scanner) over the new
  modules: **clean** for `sorry|admit|axiom|proof_wanted|native_decide`. No `@[nolint]` /
  `set_option … linter` suppressions in the hard modules.

## 8. Honesty of the report

Largely accurate and admirably specific. Points where the wording overclaims or should be tightened:

- “No BM 5.4.4 assembly or ordinary-convexity proof obligation remains in this finite-atomic
  formulation.” Accurate **for the finite-atomic formulation**, but the report's own hedge (“a
  separate public occupation-measure adapter … has not been added”) should be elevated: the
  literature statement of 5.4.4 is about relaxed (measure-valued) controls, and the branch proves
  the finite-atomic version plus a separate convex-hull identity. The bridge “BM Q⁺ᵣ-Cesari ⇒ the
  headline's `P.relaxedEpigraph N`-Cesari at `N = finrank+2`” is not a declaration. Say so.
- “The imported `finiteRelaxedVelocityCostSet_eq_convexHull` identifies precisely this epigraph with
  the convex hull of the ordinary epigraph.” True only under `[FiniteDimensional ℝ E]` and
  `N ≥ finrank+2`, which the headline does not carry. The next sentence (“No dimension condition is
  needed for existence in an explicitly fixed finite-atom problem”) is the correct qualifier.
- The load-bearing table is accurate; `hcesari` is correctly described as the lower-closure input.
- “Its source is an actual classical equi-absolutely-continuous minimizing sequence” — correct, but
  be explicit that the minimizing sequence is a **hypothesis** (as in BM), not derived from
  non-emptiness/boundedness here.

**What genuinely remains for a faithful BM 5.4.4:** (i) an explicit `N = finrank+2` corollary with
`[FiniteDimensional ℝ E]` rewriting `hcesari` across `finiteRelaxedVelocityCostSet_eq_convexHull`;
(ii) optionally, an occupation-measure adapter for the measure-valued relaxation (report
acknowledges); (iii) variable control sets are already covered by `stateDomain`/`controlGraph`
fibers; (iv) the `a=b` degeneracy is harmless (no admissible pair exists when intervals must have
positive length, so the theorem is vacuous). The report's separation of H2/H3/H4 is fair.

---

## Explicit list of findings

**Wrong statements:** none found. Both headlines are true as stated (I found no counterexample or
unsound step).

**Hidden hypotheses:** none. `hcesari`, `hAC`, compactness, and the minimizing sequence are all
explicit; the weak limit, limiting feasibility, objective limit, and optimality are derived.

**Decorative hypotheses:** none. Every binder is used (see §2). `hcesari` is load-bearing via the
Mazur/Fatou chain.

**Too-weak / too-general statements (accept-with-changes):**
1. `exists_relaxedMinimizer_of_weakCesariProperty` / `exists_ordinaryMinimizer_of_weakCesariProperty_of_convex`
   are stated for arbitrary `N` and without `[FiniteDimensional ℝ E]`; they are theorems about the
   fixed `N`-atom problem, and only match BM's `Q⁺ᵣ` under `N ≥ finrank+2` + finite dimension.
   *Corrected form:* add a corollary with `[FiniteDimensional ℝ E]`, `hN : finrank ℝ E + 2 ≤ N`,
   whose `hcesari` is on `relaxedVelocityCostSet P.dynamics P.runningCost` (or on the finite epigraph
   obtained by rewriting via `finiteRelaxedVelocityCostSet_eq_convexHull`).
2. `exists_ordinaryMinimizer…`'s `hconvex : ∀ z ∈ P.stateDomain, Convex ℝ (constrainedVelocityCostSet …)`
   is stronger than BM's `∀ z ∈ R`. *Corrected form:* weaken to `∀ z ∈ R, Convex ℝ (…)` (the proof
   only uses it along the minimizer's path).
3. The report's “no BM 5.4.4 obligation remains” should be qualified to “no obligation remains for
   the finite-atomic formulation; the `N = finrank+2` specialization and the measure-valued adapter
   are not separately formalized.”

**Documentation defects (non-blocking):**
4. `CesariExistence.lean:26–30` (says the Cesari route “is absent”), `CesariCompactnessArgument.lean:20–21`,
   `CesariMovingInterval.lean:20–22`, `FiniteRelaxedExistence.lean:21` now describe the same assembly
   as future work. Update them to point at `CesariRelaxedMinimizer`.
5. Superseded intermediates (`exists_limit_finiteRelaxedControl_of_unifIntegrable`,
   `exists_integralMinimizer_of_weakCesariProperty`, `exists_limit_control_of_unifIntegrable_constrained_epigraph`)
   are now only exercised by axiom-audit tests; consider consolidating.

**Verdict restated:** **accept-with-changes** — mathematically sound, axiom-clean, build-clean, and
genuinely a Cesari-route proof of BM 5.4.4 in the book's finite-atomic formulation; requested changes
are the explicit `N = finrank+2` BM corollary, weakening the ordinary-convexity hypothesis to `R`,
and repairing stale scope docstrings/claims.

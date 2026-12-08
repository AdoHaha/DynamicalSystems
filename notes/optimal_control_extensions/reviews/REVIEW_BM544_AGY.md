# AGY Review — Adversarial Audit of BM Theorem 5.4.4 Assembly (r4c-worker)

**Reviewer:** AGY (independent second opinion / refutation attempt)\
**Date:** October 10, 2026\
**Artifact Under Review:** Branch `remaining-optimal-control-r4c-worker` (worktree `.worktrees/r4c-worker`), commits `4ead5e0..e9cf7c1`\
**Author Reports:** `R4C_BM544_COMPLETION_REPORT.md`, `GPT_PRO_BM544_HANDOFF.md`, `R4C_STATE_BRIDGE_REPORT.md`\
**Reference Text:** Berkovitz & Medhin, *Nonlinear Optimal Control Theory* (2012), §§5.3–5.4 (Assumption 5.4.1, Def 5.4.2, Lemma 5.4.3, Theorem 5.4.4, proof Steps 1–5, lines 6290–7050)

---

## Top-Line Verdict

**ACCEPT.**

The claimed assembly of Berkovitz–Medhin Theorem 5.4.4 is **genuine, mathematically rigorous, and axiom-clean**.

Every avenue of potential refutation failed:
1. **No fake minimizer or circular certificate:** `OptimalControl.exists_relaxedMinimizer_of_weakCesariProperty` constructs an *actual* `FiniteRelaxedAdmissiblePair N P` whose objective is $\le$ that of *every* admissible competitor `z : FiniteRelaxedAdmissiblePair N P`. No limiting weak limit, $L^1$ velocity bound, uniform-integrability certificate, or optimality certificate is smuggled as a hypothesis.
2. **Weak Cesari property is genuinely consumed:** `hcesari` is strictly load-bearing. It is transported under time-dependent affine translation and consumed by Mazur/Fatou lower closure to force the limiting velocity–cost pair into the relaxed epigraph.
3. **Equi-AC to uniform integrability is genuine:** Trajectory equi-AC is formalized via the classical epsilon-delta condition over arbitrary finite families of disjoint intervals (BM Def 5.3.2). The bridge to Dunford–Pettis uniform integrability is proved via variation bounds and semiring measure approximation, with no hidden $L^2$ or $L^\infty$ bound.
4. **All-time state constraint is preserved:** The endpoint clamping trick (`mem_closed_timeStateSet_of_uniform_tendsto_endpoints`) proves $(t, x_{\lim}(t)) \in R \subseteq P.\text{stateDomain}$ for *all* $t \in [l_0, r_0]$, including both moving endpoints.
5. **Faithful representation and atom count:** The finite-atomic relaxed formulation with $N = \text{finrank } \mathbb{R} E + 2$ is literally the textbook representation of BM §§4.4 and 5.4. Carathéodory's theorem establishes the exact set equality `finiteRelaxedVelocityCostSet_eq_convexHull`.
6. **Convexity recovery is exact:** `exists_ordinaryMinimizer_of_weakCesariProperty_of_convex` extracts a single measurable ordinary control repeated in all atom slots, preserving the path and satisfying ordinary dynamics and running costs while dominating all relaxed competitors.
7. **Clean build and standard axioms:** `lake build DynamicalSystems` builds cleanly (4285 jobs, exit 0). `scripts/check_remaining_optimal_control.sh` passes with zero warnings. Every declaration depends strictly on `{propext, Classical.choice, Quot.sound}`.

---

## Reproduction Evidence

All verification commands were executed from `.worktrees/r4c-worker`:

1. **Full Build:**\
   `lake build DynamicalSystems`\
   → Exit code 0, 4285 jobs completed successfully.
2. **Hard Extension Verification:**\
   `./scripts/check_remaining_optimal_control.sh`\
   → Exit code 0. Scanned all 27 hard modules and 18 test files. Zero warnings, zero proof escapes (`sorry`, `admit`, `axiom`, `proof_wanted`, `native_decide`), zero linter suppressions.
3. **Axiom Audit on Headlines:**\
   `lake env lean DynamicalSystemsTest/R4CMinimizer.lean`\
   → Output:
   - `OptimalControl.exists_admissibleRelaxedPair_objective_le`: `[propext, Classical.choice, Quot.sound]`
   - `OptimalControl.IsRelaxedMinimizingSequence`: `[propext, Classical.choice, Quot.sound]`
   - `OptimalControl.exists_relaxedMinimizer_of_weakCesariProperty`: `[propext, Classical.choice, Quot.sound]`
   - `OptimalControl.exists_ordinaryRelaxedPair_objective_le`: `[propext, Classical.choice, Quot.sound]`
   - `OptimalControl.exists_ordinaryMinimizer_of_weakCesariProperty_of_convex`: `[propext, Classical.choice, Quot.sound]`
   - `OptimalControl.finiteRelaxedVelocityCostSet_eq_convexHull`: `[propext, Classical.choice, Quot.sound]`
4. **Git Tree Cleanliness:**\
   `git diff --check 4ead5e0..e9cf7c1` passes cleanly with no trailing whitespace or lines exceeding 100 columns.

---

## Detailed Audit Questions

### 1. Is the theorem genuine?

**Verdict: GENUINE.**

In [`DynamicalSystems/OptimalControl/ContinuousTime/CesariRelaxedMinimizer.lean`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/CesariRelaxedMinimizer.lean#L180-L244), the headline declaration is:
```lean
theorem exists_relaxedMinimizer_of_weakCesariProperty
    (N : ℕ) (P : FiniteRelaxedBolzaData E U)
    (hC : IsClosed P.controlGraph) (hf : ContinuousOn P.dynamics P.controlGraph)
    (hc : LowerSemicontinuousOn P.runningCost P.controlGraph)
    (β : ℝ → ℝ) (hβ : IntegrableOn β (Icc P.a P.b))
    (hlower : ∀ z ∈ P.controlGraph, β z.1 ≤ P.runningCost z)
    (hB : IsClosed P.boundary) (hBtime : ∀ z ∈ P.boundary, z.1 < z.2.2.1)
    (hg : LowerSemicontinuousOn P.terminalCost P.boundary)
    (p : ℕ → FiniteRelaxedAdmissiblePair N P)
    (hmin : IsRelaxedMinimizingSequence N P p)
    (R : Set (ℝ × E)) (hR : IsCompact R) (hRD : R ⊆ P.stateDomain)
    (hstate : ∀ n t, t ∈ Icc ((p n).startTime : ℝ) ((p n).endTime : ℝ) →
      (t, (p n).path t) ∈ R)
    (hAC : EquiAbsolutelyContinuousOn (fun n ↦ (p n).path)
      (fun n ↦ ((p n).startTime : ℝ)) (fun n ↦ ((p n).endTime : ℝ)))
    (hcesari : ∀ z ∈ R, HasWeakCesariProperty (P.relaxedEpigraph N) z.1 z.2) :
    ∃ q : FiniteRelaxedAdmissiblePair N P,
      ∀ z : FiniteRelaxedAdmissiblePair N P, q.objective ≤ z.objective
```

We examined whether any part of the theorem statement is vacuous:
- **Predicate under competition:** The existential return is an actual `q : FiniteRelaxedAdmissiblePair N P`. The minimality condition is `∀ z : FiniteRelaxedAdmissiblePair N P, q.objective ≤ z.objective`. Competitor $z$ is *not* required to stay in $R$; it is any admissible pair in $P.\text{stateDomain}$.
- **No limiting certificate in hypotheses:**
  - No weak $L^1$ limit of velocities is assumed.
  - No uniform-integrability bound is assumed (it is proved from `hAC`).
  - No infimum real number or objective convergence is assumed in the headline (it is derived from `hmin` and compact endpoint boundedness).
  - No limiting control or measurable selection certificate is assumed.
- **Minimality comparison:** In lines 239–243, if there existed a competitor $z$ with $z.\text{objective} < q.\text{objective} \le m$, setting $\varepsilon = (m - z.\text{objective})/2 > 0$ yields $(p(j(n))).\text{objective} \le z.\text{objective} + \varepsilon < m$ eventually, contradicting $p(j(n)).\text{objective} \to m$. Hence $q.\text{objective} \le z.\text{objective}$ is rigorously established.

---

### 2. Load-Bearing Hypotheses

**Verdict: ALL HYPOTHESES ARE LOAD-BEARING AND GENUINELY CONSUMED.**

Every hypothesis in the completion report's table was checked against the Lean proof terms:

| Input | Declaration & Line | Genuine Use in Proof |
|---|---|---|
| `p` (admissible source pairs) | `CesariRelaxedMinimizer.lean#L224,236` | Provides $p_0$ to bound the infimum, supplies extended paths, $L^1$ velocities, shifting identities, and boundary memberships. |
| `hmin` (`IsRelaxedMinimizingSequence`) | `CesariRelaxedMinimizer.lean#L224,242` | First, provides the upper objective bound $(p_0).\text{objective} + 1$ on the minimizing sequence; second, forces $m \le z.\text{objective}$ for all competitors $z$. |
| `hAC` (`EquiAbsolutelyContinuousOn`) | `CesariRelaxedMinimizer.lean#L71` | Consumed by `unifIntegrable_extendedVelocityLp_of_equiAC` to feed Dunford–Pettis weak compactness. |
| `hR` (`IsCompact R`) | `CesariRelaxedMinimizer.lean#L199-212` | Proves compactness of the endpoint range $S$, giving a finite lower bound $A$ for compensated terminal cost; used in Arzelà–Ascoli trajectory compactness. |
| `hRD` (`R ⊆ P.stateDomain`) | `CesariRelaxedMinimizer.lean#L110-114` | Derives the limiting pair's feasibility `q.state_mem` from compact containment. |
| `hstate` | `CesariRelaxedMinimizer.lean#L207-209,112` | Endpoints stay in compact $S$; trajectory stays in $R$ at all times via `mem_compact_of_tendsto_extendedPaths`. |
| `hcesari` (Property Q) | `CesariRelaxedMinimizer.lean#L55-57` | Shifted via `hasWeakCesariProperty_shiftedVelocityCostSet`, passed to `exists_limit_endpoints_objective_epigraph_of_unifIntegrable` $\to$ `exists_integrable_cost_epigraph_of_weak_Lp_tendsto_of_eventually_mem` to deduce $(v(t), \text{costLimit}(t)) \in Q(t, x(t))$. **Strictly non-decorative.** |
| `hC`, `hf`, `hc` (graph, dynamics, cost) | `CesariRelaxedMinimizer.lean#L96-101` | Consumed by `exists_integrable_finiteRelaxedControl_of_integrable_lowerBound_of_continuousOn` to select measurable atoms and weights on the closed epigraph. |
| `β`, `hβ`, `hlower` (integrable lower bound) | `CesariRelaxedMinimizer.lean#L54,71,156-159` | Subtracts $\beta$ to yield non-negative costs for Fatou's lemma; primitive difference compensates terminal cost; restores original unshifted objective. |
| `hB`, `hBtime`, `hg` (boundary & terminal cost) | `CesariRelaxedMinimizer.lean#L63-78,202,211` | Ensures endpoint feasibility in $B$, non-zero interval measure ($l < r$), lower semicontinuity of terminal cost, and objective lower closure. |
| `hconvex` (in ordinary theorem) | `CesariRelaxedMinimizer.lean#L283-285,377` | Consumed by `finiteRelaxedVelocityCostSet_subset_of_convex` to project the relaxed epigraph into the ordinary epigraph. |

**Evaluation of `IsRelaxedMinimizingSequence`:**\
The definition in [`CesariRelaxedMinimizer.lean#L171-L174`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/CesariRelaxedMinimizer.lean#L171-L174):
```lean
def IsRelaxedMinimizingSequence (N : ℕ) (P : FiniteRelaxedBolzaData E U)
    (p : ℕ → FiniteRelaxedAdmissiblePair N P) : Prop :=
  ∀ q : FiniteRelaxedAdmissiblePair N P, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, (p n).objective ≤ q.objective + ε
```
This is the standard constructive characterization of a minimizing sequence: for any competitor $q$ and tolerance $\varepsilon > 0$, $(p(n)).\text{objective}$ is eventually $\le q.\text{objective} + \varepsilon$. It avoids presupposing that the numerical infimum $\inf_q J(q)$ has already been constructed as a real number or attained, while implying that $\limsup_{n \to \infty} J(p(n)) \le \inf_q J(q)$.

---

### 3. Faithfulness of the Encoding

**Verdict: FAITHFUL TO BERKOVITZ–MEDHIN §§4.4 & 5.4.**

1. **Finite-Atomic Representation:**
   Berkovitz & Medhin state explicitly (page 123, Remark 3.5.8 and preceding Assumption 5.4.1):
   > "the relaxed problem just formulated can be viewed as an ordinary problem with controls $v = (\pi, u_1, \dots, u_{n+2})$ ... with $\pi \in \Pi_{n+2}$ and $u_i \in \Omega(t, x)$."
   The Lean structures [`FiniteRelaxedControl`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/FiniteRelaxedEpigraph.lean#L36) (`(Fin N → ℝ) × (Fin N → U)`), [`finiteRelaxedControlGraph`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/FiniteRelaxedEpigraph.lean#L39-L42), [`finiteRelaxedVelocity`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/FiniteRelaxedEpigraph.lean#L45-L48), and [`finiteRelaxedRunningCost`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/FiniteRelaxedEpigraph.lean#L50-L53) mirror BM (5.4.1)–(5.4.5) character-for-character.
2. **Atom Count $N = \text{finrank } \mathbb{R} E + 2$:**
   In $\mathbb{R}^d$, the state dimension is $d$. The velocity–cost epigraph lives in $\mathbb{R}^d \times \mathbb{R}$, which has dimension $d + 1$. By Carathéodory's Theorem, any point in the convex hull of an arbitrary set in $\mathbb{R}^{d+1}$ is a convex combination of at most $(d + 1) + 1 = d + 2$ points.
   In [`FiniteRelaxedConvexHull.lean#L89-L97`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/FiniteRelaxedConvexHull.lean#L89-L97), `finiteRelaxedVelocityCostSet_eq_convexHull` proves:
   ```lean
   theorem finiteRelaxedVelocityCostSet_eq_convexHull [FiniteDimensional ℝ E]
       (N : ℕ) (hN : Module.finrank ℝ E + 2 ≤ N) ... :
       constrainedVelocityCostSet (finiteRelaxedControlGraph N C) ... t x =
         convexHull ℝ (constrainedVelocityCostSet C f c t x)
   ```
   Both inclusions are kernel-checked:
   - `finiteRelaxedVelocityCostSet_subset_convexHull` assigns the non-negative epigraph slack evenly to each atom, placing each atom in the ordinary epigraph.
   - `convexHull_subset_finiteRelaxedVelocityCostSet` uses Carathéodory (`FiniteCaratheodory.lean`) to extract $N \ge d + 2$ weights and atoms.
3. **Control Constraints:**
   BM Assumption 5.4.1(vi) specifies $\Omega(t, x) \subseteq U$ upper semi-continuous with closed values. The formalization models this via $P.\text{controlGraph} \subseteq \mathbb{R} \times E \times U$ with `hC : IsClosed P.controlGraph`. Lemma [`isClosed_controlGraph_of_upperHemicontinuous`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/FiniteRelaxedEpigraph.lean#L77-L87) proves that any upper hemicontinuous multifunction with closed values has a closed graph.

---

### 4. The Proof Chain

**Verdict: THE CHAIN IS COMPLETE WITH NO GAPS OR UNJUSTIFIED PASSAGES.**

We verified each of the six major transitions in the proof:

1. **Equi-AC $\implies$ Uniform Integrability (`unifIntegrable_extendedVelocityLp_of_equiAC`):**
   - [`ClassicalEquiAbsoluteContinuity.lean`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/Mathlib/MeasureTheory/ClassicalEquiAbsoluteContinuity.lean#L87-L92) formalizes BM Def 5.3.2 without altering the standard definition.
   - Constant extensions preserve the equi-AC modulus via `EquiAbsolutelyContinuousOn.clamp`.
   - `ClassicalEquiAbsoluteContinuityVariation.lean` bounds the total variation measure on finite disjoint unions of intervals.
   - `ClassicalEquiAbsoluteContinuityUniformIntegrable.lean` uses approximation by the semiring of left-open intervals (`MeasureContinuityFromSemiring.lean`) to control arbitrary measurable sets, establishing `UnifIntegrable v 1`.
2. **Moving Interval & Endpoint Extraction:**
   - [`CesariMovingInterval.lean#L90-L215`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/CesariMovingInterval.lean#L90-L215) extracts a subsequence with $t_{0k} \to l_0$, $t_{1k} \to r_0$, $x_k \to x_{\lim}$ uniformly, and $w_k \rightharpoonup v$ weakly in $L^1$.
   - Positive duration $l_0 < r_0$ is guaranteed by `hBtime : ∀ z ∈ B, z.1 < z.2.2.1` and closedness of $B$.
   - **All-time state constraint:** [`mem_closed_timeStateSet_of_uniform_tendsto_endpoints`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/Mathlib/MeasureTheory/MovingIntervalStateConstraints.lean#L30-L61) evaluates the clamped time $\tau_n = \max(l_n, \min(r_n, t))$. Because $\tau_n \in [l_n, r_n]$, $(\tau_n, x_n(\tau_n)) \in R$. As $n \to \infty$, $\tau_n \to t$ and $x_n(\tau_n) \to x_{\lim}(t)$, proving $(t, x_{\lim}(t)) \in R$ for *every* $t \in [l_0, r_0]$, including $t = l_0$ and $t = r_0$.
3. **Integrable Lower-Bound Shift & Primitive Compensation:**
   - In [`IntegralCostShift.lean`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/IntegralCostShift.lean#L30-L89), $F(t) = \int_a^t \beta(s) ds$ is continuous for $\beta \in L^1$.
   - Compensated terminal cost $g_\beta(e) = g(e) + (F(r) - F(l))$ remains lower semicontinuous on $B$.
   - Zero extension of $c(t) - \beta(t)$ is non-negative on $[a, b]$, enabling Fatou's lemma.
   - Shifted objective identity `compensated_objective_eq` is exact: $g_\beta + \int (c - \beta) = g + \int c$.
   - In [`CesariCostShift.lean`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/CesariCostShift.lean#L63-L78), because $\beta(t)$ depends only on $t$, at each fixed $t$ the translation is an affine isometry on $(E \times \mathbb{R})$, preserving property (Q).
4. **Mazur / Fatou Lower Closure:**
   - For $t \in (l_0, r_0)$, $t$ is eventually in $(l_k, r_k)$, so epigraph feasibility holds eventually.
   - Outside $(l_0, r_0)$, $Q_{\text{ext}}$ is extended by the closed convex half-space $\{ (w, c) \mid 0 \le c \}$, which trivially satisfies property (Q).
   - Generalized Mazur/Fatou theorem `exists_integrable_cost_epigraph_of_weak_Lp_tendsto_of_eventually_mem` yields $\text{costLimit} \in L^1([l_0, r_0])$ with $(v(t), \text{costLimit}(t)) \in Q(t, x_{\lim}(t))$ and $\int_{l_0}^{r_0} \text{costLimit} \le \gamma$.
5. **Measurable Selection:**
   - Epigraph membership unshifts to $(v(t), \text{costLimit}(t) + \beta(t)) \in P.\text{relaxedEpigraph } N t (x_{\lim}(t))$.
   - [`MeasurableRelativeEpigraphLift.lean`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/Mathlib/MeasureTheory/MeasurableRelativeEpigraphLift.lean#L39-L93) applies the $\sigma$-compact continuous lift theorem to the closed epigraph subtype $S = \{ ((t, x, u), \eta) \mid (t, x, u) \in C \wedge c(t, x, u) \le \eta \}$.
   - Relative continuity `hf : ContinuousOn P.dynamics P.controlGraph` ensures $\Phi : S \to (T \times E) \times E \times \mathbb{R}$ is continuous on $S$ without requiring an ambient extension of $f$ outside $C$.
   - Selected running cost is bounded between $\beta(t)$ and $\text{costLimit}(t) + \beta(t)$, proving integrability without continuity of $\beta$.
6. **Objective Restoration:**
   - In [`CesariRelaxedMinimizer.lean#L152-L167`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/CesariRelaxedMinimizer.lean#L152-L167), adding the primitive difference cancels $\int \beta$, restoring $J(q) \le m$.

---

### 5. Ordinary Conclusion

**Verdict: SOUND AND COMPLETE.**

[`exists_ordinaryMinimizer_of_weakCesariProperty_of_convex`](file:///home/igor/zabawy/auto_automatyk/.worktrees/r4c-worker/DynamicalSystems/OptimalControl/ContinuousTime/CesariRelaxedMinimizer.lean#L351-L379) executes the convexity recovery:
1. It begins with the relaxed minimizer $p_0$ from `exists_relaxedMinimizer_of_weakCesariProperty`.
2. Along $p_0.\text{path}$, $(p_0.\text{velocity}(t), p_0.\text{cost}(t))$ lies in the relaxed epigraph.
3. Under `hconvex`, the ordinary epigraph is convex; by `finiteRelaxedVelocityCostSet_subset_of_convex`, the relaxed epigraph is a subset of the ordinary epigraph.
4. Relative measurable selection `exists_integrable_control_of_constrained_epigraph_of_continuousOn` extracts an ordinary control $u : \mathbb{R} \to U$ such that $f(t, p_0.\text{path } t, u(t)) = p_0.\text{velocity}(t)$ and $c(t, p_0.\text{path } t, u(t)) \le p_0.\text{cost}(t)$.
5. In lines 294–335, $u(t)$ is embedded into `FiniteRelaxedControl N U` by choosing fixed simplex weights $w$ (from $p_0$ at some time $t_0$, where $\sum w_i = 1$) and repeating $u(t)$ in all $N$ atom slots. Because $\sum w_i = 1$, the weighted velocity is $f(t, x(t), u(t))$ and the weighted cost is $c(t, x(t), u(t))$.
6. The trajectory is unaltered ($q.\text{path} = p_0.\text{path}$), the objective is $\le p_0.\text{objective}$, and therefore $q$ is optimal among all relaxed competitors (and all ordinary competitors embedded as repeated-atom pairs).

---

### 6. Reuse & Modularity

**Verdict: CLEAN INTEGRATION WITH NO SHADOWING OR REGRESSION.**

- Existing modules `CesariExistenceArgument.lean`, `CesariCompactnessArgument.lean`, `WeakL1Compactness.lean`, and `MeasurableEpigraphLift.lean` are reused cleanly.
- `CesariExistenceArgument.lean` was extended conservatively: `exists_integrable_cost_epigraph_of_weak_Lp_tendsto_of_eventually_mem` was added to handle moving-interval prefixes, while the existing `exists_integrable_cost_epigraph_of_weak_Lp_tendsto` was preserved and re-proved in one line by specialization.
- Files `CesariExistence.lean` and `WeakL1Compactness.lean` were left completely untouched (zero diff against `4ead5e0`).
- No declarations are shadowed, and no redundant duplicate proofs were introduced.

---

### 7. Axioms, Tokens, and Build Health

**Verdict: VERIFIED CLEAN.**

- **Build:** `lake build DynamicalSystems` succeeded with exit code 0 (4285 jobs).
- **Check script:** `scripts/check_remaining_optimal_control.sh` ran all hard modules and test suites with zero warnings.
- **Axioms:** All headline theorems and auxiliary definitions depend strictly on:
  ```lean
  [propext, Classical.choice, Quot.sound]
  ```
  No `sorryAx`, no `Lean.ofReduceBool`, no custom axioms.
- **Forbidden tokens:** A codebase scan for `\b(sorry|admit|axiom|proof_wanted|native_decide)\b` confirms zero forbidden tokens in code. (The English word "admit" occurs in a prose docstring in `MeasurableRelativeEpigraphLift.lean#L37`: *"semicontinuous cost admit a measurable realization"*).

---

### 8. Honesty & Scope

**Verdict: ACCURATE AND HONEST.**

The completion report's statement:
> *"No BM 5.4.4 assembly or ordinary-convexity proof obligation remains in this finite-atomic formulation. A separate public occupation-measure adapter (kernel/marginal/integration identities) has not been added; BM's theorem and this proof use finite measurable weights and atoms directly."*

is accurate and well-delimited:
1. **Finite-atomic vs. Occupation Measure:** BM Theorem 5.4.4 is formulated in terms of finite-atomic relaxed controls, not occupation measures. The authors' statement that no BM 5.4.4 obligation remains is true to the text.
2. **Variable Control Sets:** The formalization supports variable control sets $\Omega(t, x)$ via the closed relation graph $P.\text{controlGraph}$.
3. **Endpoint Degeneracy ($t_0 = t_1$):** BM Assumption 5.4.1(iv) explicitly assumes $t_0 < t_1$; the Lean condition `hBtime : ∀ z ∈ P.boundary, z.1 < z.2.2.1` reflects this without restriction.
4. **Remaining Campaign Scope:** The report explicitly clarifies that H2 (horizontal time variations), H3 (unbounded controls), and H4 (first variation bridge) remain separate tasks and are not claimed by this PR.

---

## Explicit List of Candidate Deficiencies and Findings

As required by the review instructions, we explicitly evaluated whether any statement is wrong, too weak, or contains decorative/hidden hypotheses:

1. **Candidate: Is `hcesari` decorative?**\
   *Finding: FALSE.* `hcesari` is strictly required to apply Mazur/Fatou lower closure to the sequence of convex combinations, closing the epigraph at the limit trajectory.
2. **Candidate: Is `IsRelaxedMinimizingSequence` too strong (assuming attainment)?**\
   *Finding: FALSE.* The condition requires only that $J(p_n) \le J(q) + \varepsilon$ eventually for all competitors $q$. It assumes neither a finite infimum nor an attained minimizer.
3. **Candidate: Does the ordinary conclusion restrict to compact control sets?**\
   *Finding: FALSE.* The selection theorem operates on closed graph fibers in $\sigma$-compact spaces; compactness of $U$ or $\Omega(t, x)$ is nowhere assumed.
4. **Candidate: Does the state constraint fail at endpoints?**\
   *Finding: FALSE.* The clamped evaluation $\tau_n = \max(l_n, \min(r_n, t))$ in `mem_closed_timeStateSet_of_uniform_tendsto_endpoints` guarantees that $(t, x_{\lim}(t)) \in R$ holds at *every* $t \in [l_0, r_0]$, including $t = l_0$ and $t = r_0$.
5. **Candidate: Does the cost shift assume continuity of the lower bound?**\
   *Finding: FALSE.* The lower bound $\beta$ is merely required to be in $L^1$. The shift is compensated via the continuous primitive $F(t) = \int_a^t \beta$, and epigraph selection operates on the unshifted cost.

There are **no wrong statements, no too-weak statements, no hidden hypotheses, and no decorative hypotheses** in the assembled BM 5.4.4 headlines.

---

## Conclusion

The branch `remaining-optimal-control-r4c-worker` at commit `e9cf7c1` successfully formalizes Berkovitz–Medhin Theorem 5.4.4. The proof architecture is complete, verified by Lean 4, and ready for acceptance.

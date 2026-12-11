# Verification

From the checkout root, run `bash scripts/run_before_push.sh`. This checks for
active proof placeholders, builds the root and every library source including
the Verso manual, and runs `lake test`. Three transitive axiom audits check the
root import graph, all source modules, and all test modules. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. The extra source targets ensure
that a module outside the root import graph still has to compile.

For individual changes, run `lake build +Module.Name` and inspect the warnings
for each changed file. A dependency can replay warnings from an earlier build.
Use `lake build +DynamicalSystemsTest.InfiniteHorizon` as a small example.
Keep new proofs free of additional warnings. The focused scripts
`check_optimal_control_extensions.sh` and `check_remaining_optimal_control.sh`
in `scripts/` additionally inspect source, dependency reports and the warning
policy for the listed modules.

## Existing warnings

At revision `44087ad`, a default build reported 211 warning lines in
`DynamicalSystems/`. This count excludes vendor code, tests and modules outside
the root import graph. To reproduce it, capture both output streams from
`lake build` and count lines starting with `warning: DynamicalSystems/`.
Group the diagnostic blocks by the linter option in their final note.

| Count | Cause | Repair |
| ---: | --- | --- |
| 4 | Deprecated uses of `if_neg`, `push_neg`, `TensorProduct.induction_on` and `Set.mem_setOf_eq` | Migrate these first, checking each proof against the pinned Mathlib. |
| 25 | Flexible, unnecessary or unreachable tactics | Inspect the preceding tactic and remove reliance on incidental simplification. |
| 58 | Unused section parameters, variables, instances or simplification arguments | Minimize local scopes while preserving the public API. |
| 124 | Long lines, headers, local instances, `show`, option and heartbeat style | Handle formatting separately from proof changes. |

The largest concentrations were in `MaximumPrincipleSufficiency`, `DynamicFeedback`
and `TransferDenominatorRecurrence`. Avoid global suppression, since it obscures
new warnings in the same modules.

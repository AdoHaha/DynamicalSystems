# Contributing to DynamicalSystems

Use the Lean version in `lean-toolchain` and the dependency revisions in
`lake-manifest.json`. Run Lake commands at the repository root. Start with
`lake build` and one [topic regression](README.md#topic-guide).

## Adding a result

1. Find the closest existing definition. Keep general analysis and matrix
   lemmas separate from the control model that uses them. Import the smallest
   modules that supply the result.
2. Document the theorem's domain, regularity, sign conventions and source
   where relevant. Identify what the caller supplies and what is derived.
   State explicitly whether a solution or minimizer must already exist.
3. Put library code under `DynamicalSystems/`. Add the public module to
   `DynamicalSystems.lean` and use the surrounding files' visibility conventions.
   Keep tests and manual entry points outside that import graph.
4. Add a regression under `DynamicalSystemsTest/`. Construct the hypotheses from
   concrete data, apply the theorem and check an observable conclusion. Include
   a boundary or failure case where possible. Update the topic guide and
   `DynamicalSystems/Documentation.lean` for new entry points.

## Checking a change

For example, after editing a smoothing result, run

```sh
lake build DynamicalSystems.Estimation.KalmanGaussianInputs
lake build DynamicalSystemsTest.KalmanSupportedGain
lake build Documentation.lean
```

Check warnings in changed files. Run `lake test` for the regression suite and
`bash scripts/run_before_push.sh` for the complete local build and axiom audits.
Follow the [verification guide](docs/verification.md) for additional focused
checks and the warning baseline. Avoid placeholders, new axioms and global
linter suppressions.

In the pull request, summarize the statement and its limits, name the regression
that exercises it, and list the checks run. Mention any change to existing
theorem signatures or imports.

# Formalization of nonlinear dynamical system theory in Lean 4

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)

## Contents

The goal of the library is to formalize various topics in dynamical systems. This includes stability analysis and bifurcation theory.
Moreover, we aim to formalize a variety of real-world dynamical systems used as models in engineering and applied sciences.

## Documentation

- Linear control foundations: [`docs/linear-control.md`](docs/linear-control.md)
- Optimal control concepts: [`docs/optimal-control.md`](docs/optimal-control.md)

## Verification

Run `lake build` for the library and `lake test` for all Lean regressions.
Lake discovers modules recursively under `DynamicalSystemsTest/`, builds their
imports first and applies the package's Lean options. Failed modules appear in
the build summary, with source locations in the preceding diagnostics.
Tests stay outside the production import graph.

Run `bash scripts/run_before_push.sh` for the same full source, regression and
axiom checks used in CI. It also builds the manual modules and files outside
the umbrella imports. The optional Git hook delegates to this script. Neither
command installs hooks. CI additionally runs the focused extension checks.
See [verification and warning triage](docs/verification.md) for details.

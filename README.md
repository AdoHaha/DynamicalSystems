# Formalization of nonlinear dynamical system theory in Lean 4

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)

This Lean library covers stability, dynamical systems and control. The topic
guide pairs each library entry point with a worked example. Test names are
relative to [DynamicalSystemsTest](DynamicalSystemsTest/).

## Topic guide

| Question | Library entry point | Regression |
| --- | --- | --- |
| How does value decrease along an optimal trajectory? | [Half-line Bellman identity](DynamicalSystems/OptimalControl/ContinuousTime/InfiniteHorizonBellman.lean) | [Scalar integrator](DynamicalSystemsTest/InfiniteHorizonConvergence.lean) |
| Which data identify a plant? | [Recursive least squares](DynamicalSystems/ParameterAdaptation/RLSConvergence.lean) | [Second-order plant and zero input](DynamicalSystemsTest/PolynomialPlantExcitation.lean) |
| How does sensor bias affect recovery? | [Almost sure convergence](DynamicalSystems/ParameterAdaptation/RLSNoise.lean) | [Noisy constant and biased sensor](DynamicalSystemsTest/RLSNoise.lean) |
| Do arbitrarily long gaps prevent identification? | [Noisy scalar pulse schedules](DynamicalSystems/ParameterAdaptation/RLSSparseNoise.lean) | [Square times and one pulse](DynamicalSystemsTest/RLSSparseNoise.lean) |
| What if a predicted coordinate is deterministic? | [Gaussian filtering and smoothing](DynamicalSystems/Estimation/KalmanGaussianInputs.lean) | [Singular prediction](DynamicalSystemsTest/KalmanSupportedGain.lean) |
| How should feedback use noisy measurements? | [Finite-horizon separation](DynamicalSystems/OptimalControl/LQG.lean) | [Two-stage Gaussian control](DynamicalSystemsTest/KalmanMeasurementRegression.lean) |
| How does shifting the measurement window affect a fit? | [Moving-horizon estimation](DynamicalSystems/Control/MPC/MovingHorizon.lean) | [Corrupted first reading](DynamicalSystemsTest/MovingHorizon.lean) |
| When can a fast state be approximated by equilibrium? | [Slow and fast dynamics](DynamicalSystems/Stability/SlowFastReduction.lean) | [Coupled family](DynamicalSystemsTest/SlowFastFamily.lean) |
| How is the fast Lyapunov function constructed? | [Frozen flow integral](DynamicalSystems/Stability/FrozenLyapunov.lean) | [Constructed certificate](DynamicalSystemsTest/SlowFastFamily.lean) |
| What happens during the initial fast transient? | [Existence and matched approximation](DynamicalSystems/Stability/Tikhonov.lean) | [Fixed](DynamicalSystemsTest/InitialLayer.lean) and [varying initial states](DynamicalSystemsTest/MovingInitialLayer.lean) |
| Where does applied work go? | [Link passivity](DynamicalSystems/InputOutput/ManipulatorLinkPassivity.lean) | [Viscous link](DynamicalSystemsTest/ManipulatorLinkPassivity.lean) |
| How do rotations affect inertia? | [Planar arm](DynamicalSystems/InputOutput/PlanarArm.lean) | [Uniform turn](DynamicalSystemsTest/PlanarArm.lean) |
| How does computed torque track a moving reference? | [Tracking](DynamicalSystems/InputOutput/ManipulatorTracking.lean) | [Two rotating joints](DynamicalSystemsTest/ManipulatorTracking.lean) |

To run a single example, use the test filename as a module name, for example
`lake build DynamicalSystemsTest.PolynomialPlantExcitation`. The exercises
construct the hypotheses and check the conclusions in Lean.

## Documentation

- [Verso manual](DynamicalSystems/Documentation.lean) builds with `lake build Documentation.lean`
- [Contributing](CONTRIBUTING.md) covers modules, examples and checks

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

import VersoManual
import DynamicalSystems.OptimalControl.ContinuousTime.InfiniteHorizonConvergence
import DynamicalSystems.OptimalControl.LQG
import DynamicalSystems.Control.MPC.MovingHorizon
import DynamicalSystems.Estimation.KalmanGaussianInputs
import DynamicalSystems.ParameterAdaptation.RLSConvergence
import DynamicalSystems.ParameterAdaptation.RLSNoise
import DynamicalSystems.ParameterAdaptation.RLSSparseNoise
import DynamicalSystems.Stability.SlowFastReduction
import DynamicalSystems.Stability.FrozenLyapunov
import DynamicalSystems.Stability.Tikhonov
import DynamicalSystems.InputOutput.ManipulatorLinkPassivity
import DynamicalSystems.InputOutput.PlanarArm
import DynamicalSystems.InputOutput.ManipulatorTracking
import DynamicalSystems.Basic.Documentation
import DynamicalSystems.InputOutput.Documentation
import DynamicalSystems.Linear.Documentation
import DynamicalSystems.Stability.Documentation
import DynamicalSystems.Mathlib.Analysis.Calculus.Documentation
import DynamicalSystems.Mathlib.Analysis.ODE.Documentation

/-! # Library manual and applied control examples -/

open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean

set_option linter.style.setOption false
set_option linter.hashCommand false

set_option pp.rawOnError true

open Verso Doc Elab in
@[role_expander leanVersion]
def leanVersion : RoleExpander
  | #[], #[] => do
    return #[← ``(Verso.Doc.Inline.code $(Lean.Quote.quote Lean.versionString))]
  | _, _ => throwError "Unexpected arguments"

#doc (Manual) "Nonlinear dynamical systems & control theory" =>

%%%
authors := ["Moritz Doll", "Iman Shames"]
%%%

This repository develops the mathematical foundations of nonlinear dynamical systems and control
theory.

The code is hosted on [GitHub](https://github.com/AdoHaha/DynamicalSystems) and compiled with
Lean {leanVersion}[].

{include 1 DynamicalSystems.Mathlib.Analysis.ODE.Documentation}
{include 1 DynamicalSystems.Mathlib.Analysis.Calculus.Documentation}
{include 1 DynamicalSystems.Basic.Documentation}
{include 1 DynamicalSystems.Stability.Documentation}
{include 1 DynamicalSystems.InputOutput.Documentation}
{include 1 DynamicalSystems.Linear.Documentation}

# Control and estimation examples

## Optimal control on the half-line

The running cost is nonnegative, so the total cost may be infinite. A finite
value requires some feasible pair with finite cost. Optimality additionally
requires attainment. For an optimal pair, splice a competing continuation
at the reached state. The integral dynamics allow a derivative jump there.
The resulting equality holds between any two later times.

{docstring OptimalControl.InfiniteHorizon.Optimal.bellman}

With uniform continuity of the running cost along the pair and a positive
quadratic lower bound in the state, the state tends to zero. The test
`InfiniteHorizonConvergence` computes value one for the scalar integrator
starting at one with cost equal to the integral of the squared state plus
the squared input.

## Recursive least squares

The inverse gain accumulates outer products of the regressor. With exact
measurements, the residual after updating tends to zero even if there is
no information about some parameters. To identify every parameter, test
the information in successive disjoint blocks.

{docstring ParameterAdaptation.rls_block_bound}

For a normalized coprime polynomial plant, input excitation supplies such
a bound. The `PolynomialPlantExcitation` regression compares recovery from
periodic data with a zero signal that leaves a wrong estimate unchanged.

## State estimation

The filter processes observations in time order. The smoother revisits
earlier estimates using the entire observation history through a terminal
sample. A deterministic coordinate can make a prediction covariance
singular. With positive semidefinite process and filtering covariances the
backward gain still solves a linear equation on the prediction range.

{docstring DynamicalSystems.Estimation.rtsSupportedGain_mul_prediction}

The conditional mean and error covariance follow for independent Gaussian
primitive inputs and positive definite measurement noise. The
`KalmanSupportedGain` test uses a noisy observation of a planar random walk
with one deterministic coordinate.

## Two time scales

The family theorem takes solutions and fast
Lyapunov certificates with uniform bounds. It controls the slow error on
the full interval and the fast error after a fixed positive cutoff. In
`SlowFastFamily` the initial fast error is one, so deleting the cutoff
without subtracting a transient would give a false statement.

{docstring SlowFast.coupled_tracking_uniform_family}

## Mechanical work

The integral of velocity dotted with applied force equals the change in
mechanical storage plus viscous loss. In `ManipulatorLinkPassivity`, nine
units of work raise storage by two and dissipate seven. Nonnegative terminal
storage gives the following lower bound on supplied work.

{docstring Manipulator.RigidManipulator.neg_storage_le_work}

The dissipativity predicate bounds the integral from above. Its integrand
is therefore negative supplied power, with the negative initial storage
bound as the parameter.

## Noisy identification

For independent, identically distributed pairs of regressors and disturbances,
the average information matrix converges to the population second moment.
When this matrix is positive definite and the mean of regressor times
disturbance is zero, the measured-output recursion recovers the parameters
almost surely. The proof uses integrable products. In `RLSNoise` a scalar
sensor offset shifts the limiting estimate even with unit excitation.

{docstring ParameterAdaptation.rls_consistent_ae}

For a scalar unit regressor observed intermittently, count only the pulses.
One probability-one event works for every infinite schedule that uses the
disturbances in order. In `RLSSparseNoise` the observations occur at square
indices, so the gaps grow without bound. A single noiseless pulse can leave
a permanent estimation error.

{docstring ParameterAdaptation.rls_consistent_pulses_ae}

## Moving-horizon estimation

A candidate initial state determines the nominal trajectory over a window.
The objective adds squared measurement residuals to a quadratic penalty for
moving away from the prior. After each shift, propagate the previous fit one
step to get the next prior. Compact constraints and continuity give existence.
The stability bound applies to every sequence of optimal fits.

{docstring MovingHorizon.Runs.stability}

The `MovingHorizon` regression uses overlapping pairs of readings. An initial
bad reading produces a fit of 4/9, followed by 76/81 on the next pair. Once
the observations are exact, the shifted estimates converge to one.

## Separation in finite-horizon control

For a scalar plant, subtract the known contribution of past inputs from the
sensor readings. This gives a common observation history for all controllers.
The filter supplies the conditional mean of the uncontrolled state and its
one-step prediction. Adding the control response back to those estimates
gives the controlled conditional means. Completing the square separates the
expected cost into a common cost, a contribution from estimation errors
and a nonnegative penalty for deviating from feedback.

{docstring LQG.FilterModel.separation}

The `KalmanMeasurementRegression` example derives both filtering identities
for a Gaussian random walk and proves two-stage optimality with physical
observations. The gains are 3/5 and 1/2 for unit stage and terminal weights.

## Rotating links

A link rotation maps body coordinates to world coordinates. Multiplying its
time derivative on the left by its transpose gives a skew matrix. Its three
independent entries are angular velocity in the body frame.

{docstring Manipulator.Rotation.along_path}

In the horizontal two-link arm, the first link rotates by the shoulder angle
and the second by the sum of the joint angles. Each angular Jacobian comes
from the actual orientation function. Together they give positive definite
inertia even when the arm is fully extended.

{docstring Manipulator.PlanarArm.inertia}

A uniform turn of the extended arm keeps storage at 7/2. Each rotating link
contributes 1/2 of rotational energy, and one unit of applied power offsets
one unit of viscous loss.

## Computed torque tracking

Use the reference acceleration, compensate the modeled gravity, damping and
velocity terms, and apply proportional and derivative correction. For a
positive rate a, the gains 2a² and 3a give two decaying modes with rates a
and 2a. A forward solution exists for any initial joint position and velocity.
With positive definite inertia along a solution, torque balance implies the
tracking equation and an exponential error bound.

{docstring Manipulator.Tracking.ClosedLoop.stability}

The `ManipulatorTracking` regression uses the two-link arm starting at rest
with nonzero errors in both joints. If both gains vanish, exact cancellation
alone allows a persistent offset.

## Constructing a fast Lyapunov function

For a frozen flow with uniform exponential decay, choose a finite time at
which the error norm has at least halved. Integrate the squared norm up to
that time and add a multiple of the initial squared norm. The normalization
used here gives the latter term coefficient one. Differentiating along the
flow leaves just the difference of the endpoint energies in the integral term.

{docstring SlowFast.FrozenFlow.dissipation}

Uniform finite-time derivative bounds on the flow give uniform bounds on
the slow and fast derivatives of the constructed energy. In `SlowFastFamily`
the construction gives tracking for perturbations through 1/96. A direct
quadratic certificate for that particular model allows the wider range
through 1/2.

## Existence and the initial layer

Given a reduced solution, bounds on a ball and a strict margin for the
initial mismatch, the estimates on short solution intervals prevent escape.
The full problem then has a unique solution up to the common terminal time.
For the fast state, add the frozen transient at time t/ε to the reduced
equilibrium. The uniform error is now of order ε even at time zero. This
step assumes exponentially decaying sensitivity of the frozen flow to
its parameters and initial error.

{docstring SlowFast.LocalData.approximation}

The `InitialLayer` regression derives existence and all three bounds for the
coupled model. The `MovingInitialLayer` regression starts at (ε, 1 − ε).
The time-zero error after subtracting the same nominal transient has norm
exactly ε, so the order of the uniform estimate is sharp for this family.

#!/usr/bin/env bash
# Build the library and check the migrated K3/K4 regressions and library axioms.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

lake build DynamicalSystems

kirk_check_options=(
  -DautoImplicit=false
  -DrelaxedAutoImplicit=false
  -DmaxSynthPendingDepth=3
  -Dlinter.flexible=true
  -Dlinter.mathlibStandardSet=true
  -Dwarn.sorry=true
)

regression_dir=DynamicalSystemsTest/OptimalControl/ContinuousTime/CalculusOfVariations
olean_dir=.lake/build/lib/lean
mkdir -p "$olean_dir/$regression_dir"
for kirk_test in \
  IsoperimetricMultiplier \
  TwoSidedEndpointDerivative \
  DuBoisReymondLowRegularity \
  NonautonomousDuBoisReymond
do
  lake env lean "${kirk_check_options[@]}" --root=. \
    -o "$olean_dir/$regression_dir/$kirk_test.olean" \
    "$regression_dir/$kirk_test.lean"
done

lake exe axiom-audit --root DynamicalSystems

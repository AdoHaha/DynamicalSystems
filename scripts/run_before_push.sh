#!/usr/bin/env bash
# Shared local and CI checks. Discover files outside the umbrella imports as well.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

shopt -s globstar nullglob
sources=(DynamicalSystems/**/*.lean)
tests=(DynamicalSystemsTest/**/*.lean)
if (( ! ${#sources[@]} || ! ${#tests[@]} )); then
  echo 'Missing library or regression sources.' >&2
  exit 1
fi

printf 'Checking %d source modules and %d regression modules.\n' "${#sources[@]}" "${#tests[@]}"
python3 scripts/check_foundation_placeholders.py
lake build DynamicalSystems Documentation.lean "${sources[@]}"
lake test
lake exe axiom-audit --root DynamicalSystems
lake exe axiom-audit --root DynamicalSystems --modules-from DynamicalSystems
lake exe axiom-audit --root DynamicalSystemsTest --modules-from DynamicalSystemsTest

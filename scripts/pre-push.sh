#!/usr/bin/env bash
# Git invokes a copied hook from the checkout root, independent of the hook path.
set -euo pipefail
root=$(git rev-parse --show-toplevel)
exec bash "$root/scripts/run_before_push.sh"

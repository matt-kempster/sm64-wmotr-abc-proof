#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Shared Clight dependencies are audited in their original namespace.
bash ../../SSL-Coq/less-than-one-a-press/pipeline/check-link-hygiene.sh
# The two local wrappers contain only the PSS array and builtin declarations.
# Require exact reproduction from the revision used for shared physics.
bash pipeline/generate-clight.sh --check
for version in us jp; do
  unit="generated/${version}_pss_collision.v"
  grep -Fq '(_pss_seg7_collision, Gvar v_pss_seg7_collision)' "$unit"
  if grep -Eq 'Definition ___stringlit_|Gfun \(Internal ' "$unit"; then
    echo "unexpected private literal or function in $unit" >&2
    exit 1
  fi
done
echo "US and JP PSS collision units reproduce with no private literals or function bodies"

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Shared Clight dependencies are audited in their original namespace.
bash ../../SSL-Coq/less-than-one-a-press/pipeline/check-link-hygiene.sh
# The local collision wrappers contain only the PSS array and builtins.
# Camera code is the separate, stock translation unit for each version.
# Require exact reproduction from the revision used for shared physics.
bash pipeline/generate-clight.sh --check
for version in us jp; do
  unit="generated/${version}_pss_collision.v"
  grep -Fq '(_pss_seg7_collision, Gvar v_pss_seg7_collision)' "$unit"
  if grep -Eq 'Definition ___stringlit_|Gfun \(Internal ' "$unit"; then
    echo "unexpected private literal or function in $unit" >&2
    exit 1
  fi
  camera="generated/${version}_pss_camera.v"
  grep -Fq '(_gCameraMovementFlags, Gvar v_gCameraMovementFlags)' "$camera"
  for name in mode_slide_camera mode_c_up_camera update_camera; do
    grep -Fq "(_${name}, Gfun(Internal f_${name}))" "$camera"
  done
  if grep -Fq ': ident := $"__stringlit_' "$camera"; then
    echo "unprefixed private literal in $camera" >&2
    exit 1
  fi
done
python3 -B pipeline/check-camera-writes.py
echo "US and JP camera units reproduce with the expected functions"
echo "US and JP PSS collision units reproduce with no private literals or function bodies"

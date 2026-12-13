#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if grep -RInE --include='*.v' \
    '\b(Admitted|admit|Abort|Axiom|Conjecture|Parameter|sorry|give_up)\b' \
    proofs generated; then
  echo "forbidden proof hole or unconstrained declaration found" >&2
  exit 1
else
  [[ $? == 1 ]] || exit 2
fi
echo "no forbidden proof holes or unconstrained declarations found"

#!/usr/bin/env bash
# SSL assumption check adapted for PSS and the shared generated modules.
set -euo pipefail
cd "$(dirname "$0")/.."
if [ "$#" -ne 2 ]; then
  echo "usage: $0 <module> <theorem>" >&2
  exit 2
fi
source pipeline/env.sh
audit_dir="$(mktemp -d "$PWD/build/assumptions.XXXXXXXX")"
trap '[[ "$audit_dir" == "$PWD"/build/assumptions.???????? ]] && rm -rf -- "$audit_dir"' EXIT
tmp="$audit_dir/AssumptionAudit.v"
output="$audit_dir/AssumptionAudit.out"
{
  echo "Require Import $1."
  echo "Print Assumptions $2."
} > "$tmp"

if ! "${COQBIN:-}coqc" -q \
    -R ../../SSL-Coq/less-than-one-a-press/generated LessThanOneAPress.Generated \
    -R generated PSS.Generated -R proofs PSS.Proofs "$tmp" >"$output" 2>&1; then
  cat "$output"
  exit 1
fi
cat "$output"
if grep -Eq '^[[:space:]]*(PSS|LessThanOneAPress)\.' "$output"; then
  echo "project-local theorem assumption found" >&2
  exit 1
fi

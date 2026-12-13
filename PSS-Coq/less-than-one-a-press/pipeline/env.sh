#!/usr/bin/env bash
# Keep the PSS and SSL translation units on the same CompCert release.
set -euo pipefail
SSL_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../SSL-Coq/less-than-one-a-press" && pwd)"
source "$SSL_ROOT/pipeline/env.sh"
export TMPDIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)/build"
mkdir -p "$TMPDIR"
proof_memory_cap="${SM64_PROOF_VCAP_KB:-6815744}"
if [ "$proof_memory_cap" != 0 ]; then ulimit -S -v "$proof_memory_cap"; fi

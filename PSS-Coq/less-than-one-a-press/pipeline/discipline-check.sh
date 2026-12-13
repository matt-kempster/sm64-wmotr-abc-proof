#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source pipeline/env.sh
exec python3 pipeline/discipline_audit.py "$@"

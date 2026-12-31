#!/usr/bin/env bash
# Build build/patched/, the tree clightgen reads: a copy of vendor/sm64 with pipeline/patches/*.patch
# applied (TRUST.md 2.2).  vendor/sm64 itself is never edited.  The copy sits at build/patched/vendor/sm64
# and clightgen.sh runs inside build/patched, so every path written into generated/ is the vendor path.
# A patch that does not apply cleanly stops the build.
set -euo pipefail
cd "$(dirname "$0")/.."
if [ ! -f vendor/sm64/src/game/mario.c ]; then
  echo "vendor/sm64 is empty: git submodule update --init" >&2; exit 1
fi
T=build/patched
rm -f $T/.stamp
mkdir -p $T/vendor/sm64
rsync -a --delete --exclude=/.git vendor/sm64/ $T/vendor/sm64/
for d in pipeline experiments; do ln -sfn "../../$d" "$T/$d"; done
for p in pipeline/patches/*.patch; do
  patch -d $T/vendor/sm64 -p1 --fuzz=0 --no-backup-if-mismatch -s < "$p"
  echo "applied $p"
done
touch $T/.stamp

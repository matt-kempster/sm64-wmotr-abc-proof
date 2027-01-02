#!/usr/bin/env bash
# Rebuild the midair transfer cuboids. Static JP/US data only.
set -euo pipefail
cd "$(dirname "$0")/.."
src=instrumentation/fast-reset
data=build/t11-static
out=build/t11-midair
reuse=false
if [[ ${1:-} == --check-tables && $# -le 2 ]]; then
    reuse=true
    if [[ $# == 2 ]]; then
        [[ $2 =~ ^[a-zA-Z0-9_-]+$ ]] || exit 2
        out="$out/$2"
    fi
elif [[ $# != 0 ]]; then
    echo "Usage: $0 [--check-tables [subdirectory]]" >&2
    exit 2
fi
mkdir -p "$out"

nodejs=node
if ! command -v node >/dev/null; then nodejs=node.exe; fi
if [[ ! -e "$data/surfaces" && ! -e "$data/trig_tables.inc.c" ]]; then
    "$nodejs" "$src/t11_static.js"
fi
"$nodejs" "$src/t11_static.js" --check

for name in midair precursor; do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -I"$data" -I"$src" \
        "$src/t11_${name}.cpp" -o "$out/t11_${name}"
done
cd "$data"
dst="../${out#build/}"
ref="../../$src"

# The second file contains only additional vertical speeds, but the same
# velocity can come from two histories. Both sets use the union of the
# corresponding predecessor profiles in the final check.
checks=(t11-precursor.csv t11-precursor.txt t11-lastsix.txt)
if [[ $reuse == false ]]; then
    "$dst/t11_midair" "$dst" >"$dst/t11-midair.txt"
    "$dst/t11_midair" "$dst" --released >"$dst/t11-release.txt"
    "$dst/t11_precursor" "$dst/t11-midair-boxes.csv" "$dst/t11-release-boxes.csv" \
        "$dst/t11-precursor.csv" >"$dst/t11-precursor.txt"
    checks+=(t11-midair.txt t11-release.txt)
else
    echo "Reusing completed inverse and precursor tables from $out. Regenerating the sixth movement only."
fi
"$dst/t11_precursor" --last-six "$dst/t11-midair-boxes.csv" "$dst/t11-release-boxes.csv" \
    "$dst/t11-precursor.csv" | grep '^vy ' >"$dst/t11-lastsix.txt"
for file in "${checks[@]}"; do
    diff -u "$ref/$file" "$dst/$file"
    echo "Matched $file"
done

python3 ../../pipeline/verify-t11-midair.py "$dst"

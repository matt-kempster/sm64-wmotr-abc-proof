#!/usr/bin/env bash
# Recompute the PSS freefall screen. All comparisons must pass, including the
# legacy support mask. The latter records inputs to the strict drop test.
set -euo pipefail
cd "$(dirname "$0")/.."
src=instrumentation/fast-reset
data=build/t11-static
case "$*" in
    "") folder=t11-freefall ;;
    --timings) folder=t11-freefall-timings ;;
    --sweep) folder=t11-freefall-sweep ;;
    *) echo "Usage: bash pipeline/check-t11-freefall.sh [--timings|--sweep]" >&2; exit 2 ;;
esac
out=build/$folder
mkdir -p "$out"

nodejs=node
if ! command -v node >/dev/null; then nodejs=node.exe; fi
if [[ ! -e "$data/surfaces" && ! -e "$data/trig_tables.inc.c" ]]; then
    "$nodejs" "$src/t11_static.js"
fi
"$nodejs" "$src/t11_static.js" --check

checks=(fall drop join free_forward pass)
if [[ "$folder" == t11-freefall-sweep ]]; then checks+=(sweep sources forward_band forward_join); fi
for name in "${checks[@]}"; do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -I"$data" -I"$src" \
        "$src/t11_${name}.cpp" -o "$out/t11_${name}.new"
    mv -f "$out/t11_${name}.new" "$out/t11_${name}"
done

run_case() {
    local log="$1" tool="$2"
    shift 2
    (cd "$data" && "../$folder/$tool" "$@") >"$out/$log"
    diff -u "$src/$log" "$out/$log"
    printf 'Matched %s\n' "$log"
}
run_case t11-fall.txt t11_fall
run_case t11-fall-legacy.txt t11_fall --legacy
run_case t11-drop.txt t11_drop "../$folder/t11-drop.csv"
diff -u "$src/t11-drop.csv" "$out/t11-drop.csv"
run_case t11-free-forward.txt t11_free_forward
run_case t11-pass.txt t11_pass "../../$src/t11-pass.csv"
if [[ $# -eq 1 ]]; then
    run_case t11-join.txt t11_join --timings
else
    (cd "$data" && "../$folder/t11_join") >"$out/t11-seven.txt"
    awk '{print} /^ 7 \// {exit}' "$src/t11-join.txt" | diff -u - "$out/t11-seven.txt"
    echo 'Matched t11-join.txt through seven movements'
fi
printf '%s\n' 'Legacy input mask verified. None of the 25,941 columns gives the required aligned drop.' \
    'See docs/t11-drop.md and docs/t11-join.md for scope and remaining cases.'

if [[ "$folder" == t11-freefall-sweep ]]; then
    base="../$folder"
    run_case t11-sweep.txt t11_sweep "$base/t11-join.txt" "$base"
    for table in six mid coarse departures sweep; do
        diff -u "$src/t11-$table.csv" "$out/t11-$table.csv"
    done
    run_case t11-sources.txt t11_sources "$base/t11-join.txt" "$base" "$base/t11-departures.csv"
    run_case t11-forward-band.txt t11_forward_band "$base/post.csv" "$base/t11-six.csv"
    run_case t11-forward-join.txt t11_forward_join "$base"
    echo 'Matched 134 timing checks from 8 through 25 movements. See docs/t11-sources.md for scope.'
fi

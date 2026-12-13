#!/usr/bin/env bash
set -euo pipefail
if (( $# != 2 )); then
  echo "Usage: bash replay-braking.sh /path/to/baserom.jp.z64 /path/to/new-output-directory" >&2
  exit 2
fi
rom=$(realpath "$1")
digest=$(sha256sum "$rom" | cut -d' ' -f1)
[[ $digest == 9cf7a80db321b07a8d461fe536c02c87b7412433953891cdec9191bfad2db317 ]]
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$2"
out=$(realpath "$2")
session=$(mktemp -d)
trap 'rm -rf -- "$session"' EXIT
gcc -std=c99 -Wall -Wextra -Werror -fPIC -shared -O2 "$here/braking.c" -ldl -o "$session/braking.so"
plugins=$(dirname "$(find /usr/lib -name mupen64plus-video-rice.so -print -quit)")
run_case() {
    local mode=$1
    mkdir -p "$session/$mode/config" "$session/$mode/data" "$session/$mode/shots"
    printf 'run\n' | env XDG_CONFIG_HOME="$session/$mode/config" XDG_DATA_HOME="$session/$mode/data" \
        PSS_BRAKING_CASE="$mode" PSS_BRAKING_INPUTS="$here/braking-inputs.csv" \
        PSS_BRAKING_TRACE="$out/$mode.csv" LIBGL_ALWAYS_SOFTWARE=1 xvfb-run -a \
        /usr/games/mupen64plus --debug --emumode 0 --nosaveoptions --nospeedlimit --noosd \
        --audio dummy --input "$session/braking.so" --gfx "$plugins/mupen64plus-video-rice.so" \
        --rsp "$plugins/mupen64plus-rsp-hle.so" --cheats 6 --sshotdir "$session/$mode/shots" \
        --testshots 1700 "$rom" >"$out/$mode.log" 2>&1
    grep -Fq 'Captured screenshot for frame 1700' "$out/$mode.log"
}
run_case normal
run_case negative-z
run_case positive-z
run_case b-transfer
python3 "$here/verify-braking.py" "$out"

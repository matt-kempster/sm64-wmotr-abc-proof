#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then
    echo 'Usage: bash replay.sh /path/to/baserom.jp.z64 /path/to/new-output-directory' >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
rom=$(realpath "$1")
digest=$(sha256sum "$rom" | cut -d' ' -f1)
[[ $digest == 9cf7a80db321b07a8d461fe536c02c87b7412433953891cdec9191bfad2db317 ]] ||
    { echo 'This probe uses the original Japanese ROM addresses.' >&2; exit 1; }
mkdir "$2"
out=$(realpath "$2")
session=$(mktemp -d)
session=$(realpath "$session")
trap 'rm -rf -- "$session"' EXIT
gcc -O2 -std=c99 -Wall -Wextra -Werror -fPIC -shared "$here/probe.c" -ldl -o "$session/probe.so"
run_case() {
    local name=$1
    local dir="$session/$name"
    mkdir -p "$dir/config" "$dir/data" "$dir/shots"
    # Keep xvfb-run's temporary paths short even on a long WSL mount.
    # All files read or written by Mupen have absolute paths.
    printf 'run\n' | env --chdir="$dir" TMPDIR=. XDG_CONFIG_HOME="$dir/config" XDG_DATA_HOME="$dir/data" \
        LIBGL_ALWAYS_SOFTWARE=1 PSS_DX="$2" PSS_Y="$3" PSS_SECOND="$4" \
        PSS_TRACE="$out/$name.csv" xvfb-run -a /usr/games/mupen64plus --debug --emumode 0 \
        --nosaveoptions --nospeedlimit --noosd --audio dummy --input "$session/probe.so" \
        --gfx mupen64plus-video-rice.so --rsp mupen64plus-rsp-hle.so --cheats 6 \
        --sshotdir "$dir/shots" --testshots 665 "$rom" >"$out/$name.log" 2>&1
    grep -Fq 'Captured screenshot for frame 665' "$out/$name.log"
    grep -Fq 'activated cheat code 6: Have\Level Select' "$out/$name.log"
}
run_case side-pass 85 -4424 0
run_case side-miss 85 -4425 0
run_case top-neutral 0 -3950 0
run_case top-double 0 -3950 1
python3 "$here/verify.py" "$out"

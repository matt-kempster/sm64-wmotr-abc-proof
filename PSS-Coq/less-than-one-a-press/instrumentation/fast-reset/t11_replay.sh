#!/usr/bin/env bash
# Run from the workspace root. Existing input-only JP recorder as used for
# the 985 route. Only level select for entry. No state is supplied in PSS.
set -euo pipefail
p=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
out="$PWD/$p/build/t11-checks"
rom="$PWD/reference-sm64-decomp/baserom.jp.z64"
controller="$PWD/build/pss-tyler/kick-film/controller.so"
test -s "$controller"
test "$(sha256sum "$rom" | cut -d' ' -f1)" = 9cf7a80db321b07a8d461fe536c02c87b7412433953891cdec9191bfad2db317
for name in "$@"; do
    case "$name" in
        recorded|fastest) last=2940 ;;
        *) echo "Unknown input set $name" >&2; exit 2 ;;
    esac
    export PSS_BRAKING_INPUTS="$out/$name-pads.csv"
    test -s "$PSS_BRAKING_INPUTS"
    session=$(mktemp -d "$out/$name.XXXXXX")
    echo "Capture $session"
    export PSS_BRAKING_TRACE="$session/states.csv" PSS_BRAKING_CASE=access
    unset POSE
    mkdir "$session"/{config,data,shots,cache}
    export XDG_CONFIG_HOME="$session/config" XDG_DATA_HOME="$session/data" XDG_CACHE_HOME="$session/cache"
    export LIBGL_ALWAYS_SOFTWARE=1 LP_NUM_THREADS=2
    printf 'run\n' | env --chdir="$session" TMPDIR=. xvfb-run -a -s "-screen 0 640x480x24" \
        /usr/games/mupen64plus --debug --emumode 2 --nosaveoptions --nospeedlimit --noosd \
        --resolution 320x240 --audio dummy --input "$controller" \
        --gfx mupen64plus-video-rice.so --rsp mupen64plus-rsp-hle.so \
        --cheats 6 --sshotdir "$session/shots" --testshots "$last" "$rom" >"$session/play.log" 2>&1
    grep -F "Captured screenshot for frame $last." "$session/play.log"
    grep -F "Rom closed" "$session/play.log"
    wc -l "$PSS_BRAKING_TRACE"
done

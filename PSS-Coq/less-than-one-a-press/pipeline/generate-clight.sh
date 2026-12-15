#!/usr/bin/env bash
# Mirror the revision, compilation flags and wrapper in SSL's generate-clight.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
source pipeline/env.sh
case "${1:-}" in
  ""|--check) ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac
revision=9921382a68bb0c865e5e45eb594d9c64db59b1af
repo="$(cd "${SM64_SOURCE:-../../../reference-sm64-decomp}" && pwd)"
mkdir -p build generated
work="$(mktemp -d "$PWD/build/pss-clight.XXXXXXXX")"
trap '[[ "$work" == "$PWD"/build/pss-clight.???????? ]] && rm -rf -- "$work"' EXIT
export CLIGHTGEN_SOURCE_ROOT="$work/pinned-sm64"
export CLIGHTGEN_PROJECT_ROOT="$PWD"
mkdir -p "$CLIGHTGEN_SOURCE_ROOT"
git -c "safe.directory=$repo" -C "$repo" archive --format=tar "$revision" \
    include levels/pss/areas/1/collision.inc.c 'levels/*.h' 'src/*.h' \
    src/game/camera.c src/game/behaviors/intro_peach.inc.c src/game/behaviors/intro_lakitu.inc.c \
    src/game/behaviors/end_birds_1.inc.c src/game/behaviors/end_birds_2.inc.c \
    src/game/behaviors/intro_scene.inc.c | tar -xf - -C "$CLIGHTGEN_SOURCE_ROOT"

common=(
  -nostdinc -fstruct-passing
  "-I$CLIGHTGEN_SOURCE_ROOT/include" "-I$CLIGHTGEN_SOURCE_ROOT/src"
  "-I$CLIGHTGEN_SOURCE_ROOT/src/game" "-I$CLIGHTGEN_SOURCE_ROOT"
  "-I$CLIGHTGEN_SOURCE_ROOT/include/libc"
  -D_FINALROM=1 -DTARGET_N64=1 -DNON_MATCHING=1 -DAVOID_UB=1 -D_LANGUAGE_C=1
)
for version in us jp; do
  case "$version" in
    us) flags=(-DVERSION_US=1 -DF3DEX_GBI_2=1 -DF3DEX_GBI_SHARED=1) ;;
    jp) flags=(-DVERSION_JP=1 -DF3D_OLD=1) ;;
  esac
  file="${version}_pss_collision.v"
  bash "$SSL_ROOT/pipeline/clightgen.sh" "$PWD/inputs/pss_collision.c" \
    "levels/pss/areas/1/collision.inc.c (project wrapper)" "VERSION_${version^^}" \
    "$work/$file" "${common[@]}" "${flags[@]}"
  camera="${version}_pss_camera.v"
  bash "$SSL_ROOT/pipeline/clightgen.sh" "$CLIGHTGEN_SOURCE_ROOT/src/game/camera.c" \
    "src/game/camera.c" "VERSION_${version^^}" "$work/$camera" "${common[@]}" "${flags[@]}"
  for unit in "$file" "$camera"; do
    if [[ "${1:-}" == --check ]]; then
      cmp "$work/$unit" "generated/$unit"
    elif ! cmp -s "$work/$unit" "generated/$unit"; then
      cp "$work/$unit" "generated/$unit"
    fi
  done
done

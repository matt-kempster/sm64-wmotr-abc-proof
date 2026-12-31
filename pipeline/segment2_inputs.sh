#!/usr/bin/env bash
# Make the inputs of bin/segment2.c that the vendor build makes, in build/patched only:
#  - the encoded texts (text/us/define_text.inc.c, text/debug_text.raw.inc.c), the vendor Makefile's recipe;
#  - the textures, which come from a ROM and are in no repository: each is an array of zeros of the real
#    size (assets.json).  TRUST.md 2.2.
set -euo pipefail
cd "$(dirname "$0")/../build/patched/vendor/sm64"
B=build/us
[ -x tools/textconv ] || make -s -C tools textconv
mkdir -p $B/text/us $B/textures/segment2
D="-P -Wno-trigraphs -D_LANGUAGE_ASSEMBLY -DVERSION_US=1 -DBUILD_DIR=$B"
cpp $D -o $B/charmap.txt charmap.txt
cpp $D -DCHARMAP_DEBUG -o $B/charmap.debug.txt charmap.txt
cpp $D text/define_text.inc.c -I text/us/ | tools/textconv $B/charmap.txt - $B/text/us/define_text.inc.c
cpp $D text/debug_text.inc.c | tools/textconv $B/charmap.debug.txt - $B/text/debug_text.raw.inc.c
python3 -I - $B <<'PYEOF'
import json, sys
n = 0
for name, v in json.load(open('assets.json')).items():
    if name.startswith('textures/segment2/') and isinstance(v[-1], dict) and 'us' in v[-1]:
        # the initializer of an array of bytes whose last index is size - 1
        open(f'{sys.argv[1]}/{name[:-4]}.inc.c', 'w').write(f'[{v[-2] - 1}] = 0\n')
        n += 1
print(f'segment2: {n} zero textures')
PYEOF

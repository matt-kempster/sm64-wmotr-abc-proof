#!/usr/bin/env bash
# Make the inputs of bin/segment2.c and pipeline/tu/draw_tables.c that the vendor build makes, in build/patched only:
#  - the encoded texts (text/us/define_text.inc.c, text/debug_text.raw.inc.c), the vendor Makefile's recipe;
#  - the textures, which come from a ROM and are in no repository: each is an array of zeros of the real
#    size (assets.json);
#  - WMotR's sky: tools/skyconv, the vendor's tool, cuts a picture with 64 different tiles, and the tiles are
#    then made zeros.  The real picture has 64 different tiles too: its size in the ROM (assets.json) is
#    64 * 2048 bytes and a table of 80 pointers.  TRUST.md 2.2.
set -euo pipefail
cd "$(dirname "$0")/../build/patched/vendor/sm64"
B=build/us
[ -x tools/textconv ] && [ -x tools/skyconv ] || make -s -C tools textconv skyconv
mkdir -p $B/text/us $B/textures/segment2 $B/textures/skyboxes $B/actors/power_meter
D="-P -Wno-trigraphs -D_LANGUAGE_ASSEMBLY -DVERSION_US=1 -DBUILD_DIR=$B"
cpp $D -o $B/charmap.txt charmap.txt
cpp $D -DCHARMAP_DEBUG -o $B/charmap.debug.txt charmap.txt
cpp $D text/define_text.inc.c -I text/us/ | tools/textconv $B/charmap.txt - $B/text/us/define_text.inc.c
cpp $D text/debug_text.inc.c | tools/textconv $B/charmap.debug.txt - $B/text/debug_text.raw.inc.c
python3 -I - $B <<'PYEOF'
import json, re, struct, subprocess, sys, zlib
n = 0
assets = json.load(open('assets.json'))
for name, v in assets.items():
    if name.startswith(('textures/segment2/', 'actors/power_meter/')) and isinstance(v[-1], dict) and 'us' in v[-1]:
        # the initializer of an array of bytes whose last index is size - 1
        open(f'{sys.argv[1]}/{name[:-4]}.inc.c', 'w').write(f'[{v[-2] - 1}] = 0\n')
        n += 1
print(f'segment2 and power meter: {n} zero textures')

assert assets['textures/skyboxes/cloud_floor.png'][0] == 64 * 2048 + 80 * 4
def chunk(k, d):
    return struct.pack('>I', len(d)) + k + d + struct.pack('>I', zlib.crc32(k + d))
rows = b''.join(b'\0' + b''.join(bytes((x // 31 * 32, y // 31 * 32, 0)) for x in range(248)) for y in range(248))
sky = f'{sys.argv[1]}/textures/skyboxes'
open(f'{sky}/cloud_floor.png', 'wb').write(b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', struct.pack('>IIBBBBB', 248, 248, 8, 2, 0, 0, 0))
                                           + chunk(b'IDAT', zlib.compress(rows)) + chunk(b'IEND', b''))
subprocess.run(['tools/skyconv', '--type', 'sky', '--split', f'{sky}/cloud_floor.png', sky], check=True)
c = open(f'{sky}/cloud_floor_skybox.c').read()
# no initializer is zeros too, and one line in the generated file instead of 2048
c, k = re.subn(r'(static const Texture \w+)\[\] = \{\n.*?\};', r'\1[2048];', c, flags=re.S)
assert k == 64
open(f'{sky}/cloud_floor_skybox.c', 'w').write(c)
print('cloud_floor sky: 64 zero tiles')
PYEOF

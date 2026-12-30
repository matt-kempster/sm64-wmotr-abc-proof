"""Check logged PSS floor heights. A game package or video alone has no measurements."""
import argparse
import csv
import math
from pathlib import Path
import struct
import sys
from collections import Counter

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
BUILDS = PROJECT / "build"
TRACES = PROJECT.parents[2] / "build" / "pss-tyler"
FACE = "2872:6098:-5119:3072:6144:-5119:3072:6144:-6143"


def f32(x):
    return struct.unpack(">f", struct.pack(">f", x))[0]


def bits(x):
    return struct.pack(">f", x).hex()


def height(x, p):
    nx, ny, offset = p
    # Normal Z is exactly zero for both reconstructions of 788.
    return f32(-f32(f32(nx*x)+offset)/ny)


def load():
    with (BUILDS / "lift41cast" / "planes.csv").open() as data:
        face, = [r for r in csv.DictReader(data) if r["id"] == "788"]
    assert face["baseline_mask"] == "0"
    assert float(face["near_z"]) == float(face["trunc_z"]) == 0
    models = [tuple(f32(float(face[m+"_"+k])) for k in ("x", "y", "o"))
              for m in ("near", "trunc")]
    for x, expected in [(3033, ("45bfb83c", "45bfb83e")), (3067, ("45bff6cc", "45bff6ce"))]:
        assert tuple(bits(height(x, p)) for p in models) == expected
    return models


def classify(row, models):
    # Require identity of the static face in addition to a valid integer query.
    if row['floor'] not in ("788", FACE):
        return None
    x, z = (int(f32(float(row[k]))) for k in ("x", "z"))
    if not (2872 <= x <= 3072 and -6143 <= z <= -5119 and
            (x-2872)*1024 >= (-5119-z)*200):
        return None
    near, alt = [height(x, p) for p in models]
    h = f32(float(row['floor_y']))
    if not math.isfinite(h):
        raise ValueError("non-finite floor height")
    if h != near and h != alt:
        label = "neither"
    elif near == alt:
        label = "indistinguishable"
    else:
        label = "nearest" if h == near else "alternate"
    return label, x, z, h, near, alt


def check(name, rows, models):
    counts = Counter()
    for row in rows:
        found = classify(row, models)
        if found:
            label, x, z, h, near, alt = found
            print(name, row.get('sample', '?'), x, z, bits(h), label, near, alt)
            counts[label] += 1
    print(name, dict(counts) if counts else "no matched queries")
    return counts


def selftest(models):
    for name, file in [('US', '982route/stock-us.csv'), ('JP', 'arch985-film/carry.csv')]:
        with (TRACES/file).open() as data:
            counts = check(name, csv.DictReader(data), models)
            assert counts['nearest'] > 0 and not counts['neither'] and not counts['alternate']
    with (BUILDS/'cast_routes'/'walk').open() as data:
        rows = [dict(sample=p[0]+'/'+p[1], floor=p[3], x=p[4], z=p[6], floor_y=p[7])
                for p in map(str.split, data)]
        counts = check('JP-held/released', rows, models)
        assert counts['nearest'] >= 2 and not counts['neither'] and not counts['alternate']
    case = dict(floor='788', x=3033, z=-5631, floor_y=6135.0302734375)
    assert classify(case, models)[0] == 'alternate'
    assert classify(dict(case, floor_y=6135.03125), models)[0] == 'neither'
    assert classify(dict(case, floor='787'), models) is None
    assert classify(dict(case, x=2873), models) is None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--self-test', action='store_true')
    mode.add_argument('--trace', type=Path, help="CSV with floor,x,z,floor_y, optional sample")
    args = parser.parse_args()
    if not __debug__:
        sys.exit("Run with assertions enabled.")
    models = load()
    if args.self_test:
        selftest(models)
    else:
        with args.trace.open() as trace:
            counts = check('trace', csv.DictReader(trace), models)
            if not (counts['nearest'] or counts['alternate']) or counts['neither'] or (
                    counts['nearest'] and counts['alternate']):
                sys.exit("Missing, mixed or inconclusive measurements.")

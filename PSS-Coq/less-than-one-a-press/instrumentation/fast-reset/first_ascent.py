"""JP static geometry at the first crossing. No Mario state is supplied.

Read the level's planes after its normal window warp. Check every integer
cell in each candidate triangle, including those outside the Rocq rectangles.
Count triangle/cell pairs. Shared edges need not have unique floor priority.
"""
import csv
import re
from pathlib import Path
from struct import Struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import CREST, start

SOURCE = Path(__file__).resolve().parents[2] / "proofs/FirstAscent.v"
F = Struct(">f")


def single(x):
    return F.unpack(F.pack(x))[0]


def rectangles():
    body = SOURCE.read_text(encoding="utf8").split("Definition boxes := [")[1].split("].")[0]
    for entry in body.split(";"):
        fid, xmin, xmax, zmin, zmax, *_ = map(int, re.findall(r"-?\d+", entry))
        yield fid, xmin, xmax, zmin, zmax


def cells(g, fid):
    # These eight road faces precede the first omitted collision command.
    s = f"sSurfacePool[{fid - 683}]"
    verts = [g.read(s + f".vertex{i}") for i in (1, 2, 3)]
    a, b, c = [g.read(s + ".normal")[k] for k in "xyz"]
    d = g.read(s + ".originOffset")
    assert b > 0.01
    edges = [(p[0], p[2], q[0] - p[0], q[2] - p[2])
             for p, q in zip(verts, verts[1:] + verts[:1])]
    for x in range(min(v[0] for v in verts), max(v[0] for v in verts) + 1):
        # Solve the three integer edge inequalities for this X.
        lo, hi = min(v[2] for v in verts), max(v[2] for v in verts)
        for u, v, dx, dz in edges:
            n = v * dx - (u - x) * dz
            if dx > 0:
                hi = min(hi, n // dx)
            elif dx < 0:
                lo = max(lo, -((-n) // dx))
            elif n < 0:
                hi = lo - 1
                break
        for z in range(lo, hi + 1):
            h = single(-single(single(single(x * a) + single(z * c)) + d) / b)
            yield x, z, h


def scan():
    g, _ = start()
    boxes = list(rectangles())
    assert len(boxes) == len(set(t[0] for t in boxes)) == 8
    for fid, xmin, xmax, zmin, zmax in boxes:
        total = hits = 0
        least = closest = None
        for x, z, h in cells(g, fid):
            total += 1
            if fid == 1412 and (x, z) == (-5875, -2620):
                assert h == CREST
            if CREST < h <= CREST + 7.25:
                hits += 1
                assert xmin <= x <= xmax and zmin <= z <= zmax
                candidate = (h, x, z)
                least = min(least or candidate, candidate)
                offset = ((x + 5875)**2 + (z + 2620)**2, x, z, h)
                closest = min(closest or offset, offset)
        assert least and closest
        yield (fid, total, hits, *least, *closest)


if __name__ == "__main__":
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("face", "cells", "in_band", "lowest_y", "x", "z",
                  "nearest_sq", "nearest_x", "nearest_z", "nearest_y"))
    out.writerows(scan())

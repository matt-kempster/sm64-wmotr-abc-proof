"""Pack the calculator's outer enclosures for the finite Rocq check."""
import csv
import math
import struct
import sys
from pathlib import Path

here = Path(__file__).parent
proofs = here.parents[1] / "proofs"

def f32(value):
    return struct.unpack("<f", struct.pack("<f", float(value)))[0]


def table(name):
    with (here / name).open() as file:
        return list(csv.DictReader(file))


# Check the handoff from the forward boxes to the wider inverse inputs.
forward = table("rebound19forward.csv") + table("rebound19extra.csv")
assert len(forward) == 41
centers = table("spent1541-1606.csv")
centers.append(dict(floor="1601", air_update="2", x="4573.7959", z="5935.43066",
                    speed="305.363312", yaw="32573"))
log = here.parents[1] / "build" / "spent1541check.log"
aimed = log.read_text().split("trials ")[1]
for line in aimed.splitlines():
    if line.startswith("contact 1601 "):
        _, floor, age, x, z, speed, yaw = line.split()
        c = dict(floor=floor, air_update=age, x=x, z=z, speed=speed, yaw=yaw)
        if c != centers[18]:
            centers.append(c)
assert len(centers) == len(forward)
for i, (r, c) in enumerate(zip(forward, centers), 1):
    assert int(r["id"]) == i and r["age"] == c["air_update"]
    assert int(r["vy"]) == 2 * int(r["age"])
    assert all(f32(r[k]) == f32(c[k]) for k in ("speed", "yaw", "floor"))
    assert f32(r["speed"]) + .125 <= 360.4
    for k in ("x", "z"):
        x = f32(c[k])
        assert f32(x-1) <= f32(r[k+"lo"]) <= x <= f32(r[k+"hi"]) <= f32(x+1)

rows = []
with (here / "rebound19entry.csv").open() as f:
    for i, r in enumerate(csv.DictReader(f)):
        assert (int(r["id"]), int(r["q"])) == (i // 4 + 1, i % 4 + 1)
        goal = forward[i // 4]
        assert r["floor"] == goal["floor"] and r["age"] == goal["age"]
        assert r["screen"] in ("separated", "live", "road1602")
        # Truncate positive horizontal coordinates like the floor query.
        # Round feet height outwards. Include a possible previous support
        # exactly when a death-plane launch has not been ruled out.
        x, X, z, Z = (int(f32(r[k])) for k in ("xlo", "xhi", "zlo", "zhi"))
        y, Y = math.floor(f32(r["ylo"])), math.ceil(f32(r["yhi"]))
        p = "None"
        if r["screen"] == "separated":
            a, b, c, d, e, f0 = (int(r[k]) for k in
                                  ("sxlo", "sxhi", "sylo", "syhi", "szlo", "szhi"))
            p = f"(Some (Box {a} {b} ({c}) ({d}) {e} {f0}))"
        rows.append(f"  Entry {i} {r['age']} (Box {x} {X} ({y}) ({Y}) {z} {Z}) {p}")
assert len(rows) == 164
header = """(** Calculator enclosures, not game data. Regenerate with
    instrumentation/fast-reset/rebound19cells.py. The zero-based key
    is 4*(id-1)+(quarter-1). None means only live floors were seen. *)
From Coq Require Import List ZArith.
Import ListNotations.
Module Rebound19Cells.
Local Open Scope Z_scope.
Record rect := Box { xl:Z; xh:Z; yl:Z; yh:Z; zl:Z; zh:Z }.
Record row := Entry { key:nat; age:Z; launch:rect; prior:option rect }.
Definition rows : list row := [
"""
path = proofs / "Rebound19Cells.v"
body = header + ";\n".join(rows) + "].\nEnd Rebound19Cells.\n"
if sys.argv[1:] == ["--write"]:
    path.write_bytes(body.encode())
else:
    assert not sys.argv[1:] and path.read_text() == body
    print("41 forward boxes contained, 164 inverse cases match Rebound19Cells.v")

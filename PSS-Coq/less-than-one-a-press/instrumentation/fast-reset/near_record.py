"""Controller-only JP recording inputs and verifier for the 18.342-unit pass.

Kieran supplied the opening. nim identified T11. A is down before PSS entry.
Run with the workspace Wafel Python from the workspace root.
"""
import argparse
import csv
import json
from math import hypot
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from drop_checks import CASES, plan
from turn_before_drop import CENTER, _driver, advance
from controller_starts import Z
from near_pound import suffix, EVENTS

S = _driver()["S"]
E, A = S["E"], S["A"]
NEAR = json.loads(CASES.read_text())["near"]
KEYS = ("sample buttons stick_x stick_y action speed x y z floor_y face_yaw name floor "
        "wall pushes stars vx vy vz t11_xz events").split()


def inputs(movie, branch, end):
    result = dict(E["inputs"](E["pads"](movie)[:3584], True))
    walk, pads = plan(NEAR)
    assert walk == 3626
    for n in range(3585, end+1):
        b, x, y = pads.get(n, suffix(n) if branch == "pound" else CENTER)
        assert not b & A
        result[n] = (b | A, x, y)
    assert list(result) == list(range(34, end+1))
    assert all((b & A) and not (b & ~(A | 0x4000 | Z | 8)) for b, _, _ in result.values())
    return result


def export(movie, out, branch, end):
    out.mkdir(parents=True, exist_ok=True)
    pads = inputs(movie, branch, end)
    with (out/(branch+"-pads.csv")).open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["frames", "buttons", "stick_x", "stick_y"])
        w.writerows((1, *pad) for pad in pads.values())
        w.writerow((300, A, 0, 0))
    g = E["STAGE"]["enter_slide"](True)
    floors = {g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
              for i in range(1126)}
    prev = None
    turns = []
    with (out/(branch+".csv")).open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(KEYS)
        for n, (b, x, y) in pads.items():
            p = advance(g, floors, (b ^ A, x, y), True)
            assert p is not None, ("left level", n)
            d = hypot(p["x"]-919, p["z"]+5600)
            stars = g.read("gMarioState.numStars")
            if 3627 <= n <= 3714 and prev["speed"] * p["speed"] < 0:
                turns.append(p["wall"])
            if n == 3714:
                assert turns == NEAR["predicted"]["turns"] and p["action"] == "freefall"
                assert round(d,3) == 18.342 and p["yaw"] == -12126
                assert abs(p["speed"]-272.9493713)<.00001
                print("turns", turns, "distance", d)
            if n == 3730 and branch == "pound":
                assert p["floor"] == 1033 and p["speed"] == 0 and "air" not in p["events"]
            if n >= 3584 and (n in range(3710,3733) or n % 10 == 0 or p["action"] != prev["action"]):
                print(n, p["action"], p["floor"], p["wall"], p["yaw"],
                      *(round(p[k],3) for k in ("speed", "x", "y", "z")), round(d,3), p["events"])
            if n == 3977 and branch == "pound":
                assert round(hypot(p["x"]+6385,p["z"]-5770),3) == 8.097
            assert not stars and not EVENTS.intersection(p["events"])
            w.writerow([n,b,x,y,f"{p['act']:08x}",p["speed"],p["x"],p["y"],p["z"],p["floorHeight"],
                        p["yaw"],p["action"],p["floor"],p["wall"]," ".join(map(str,p["pushes"])),
                        stars,p["vx"],p["vy"],p["vz"],d," ".join(p["events"])])
            prev = p


def verify(out, branch, end):
    with (out/(branch+".csv")).open() as f, (out/branch/"states.csv").open() as capture:
        ref = csv.DictReader(f)
        got = csv.DictReader(capture)
        for _ in range(42):
            next(got)
        for n in range(34, end+1):
            r, p = next(ref), next(got)
            assert n == int(r["sample"]) == int(p["tick"])-8
            for field in ("action", "speed", "x", "y", "z", "floor_y", "face_yaw"):
                a, b = r[field], p[field]
                if field not in ("action", "face_yaw"):
                    a, b = struct.pack("f",float(a)), struct.pack("f",float(b))
                assert a == b, (branch,n,field,r[field],p[field])
    print(branch, end-33, "captured states matched")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("branch", choices=("pass","pound"))
    ap.add_argument("end", type=int)
    ap.add_argument("--verify", action="store_true")
    a = ap.parse_args()
    if a.verify:
        verify(a.out, a.branch, a.end)
    else:
        export(a.movie, a.out, a.branch, a.end)

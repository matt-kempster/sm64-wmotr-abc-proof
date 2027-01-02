"""Compare forward speed, stored slide velocity and travel on real JP inputs.

Run from the PSS project with the local Wafel Python. See docs/wall-carry.md.
Use the ordinary level menu and replay from the first controlled slide sample.
No mid-course state changes or restores. Keep the input archives local.
"""
import csv
from hashlib import sha256
from math import dist, hypot, isclose
from pathlib import Path
import runpy
from struct import pack
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
JP = runpy.run_path(str(HERE / "t11-rails-jp.py"))
from brush_alt784 import history
from climb_continuous import observe, read_csv, tick
from west_rhythm import DIGEST, PEAK


def load_inputs(case):
    if case == "west":
        raw = read_csv(Path("build/west-verified/west-183.csv"))
        pads = b"".join(pack(">Hbb", *p) for p in raw.values())
        assert sha256(pads).hexdigest() == DIGEST[183]
        return raw, {}
    if case == "trim":
        raw = {n: p for n, p in history("belly").items() if n < 6637}
        path = HERE / "turn784_trim_gain.csv"
        keys = "buttons", "sx", "sy"
    else:
        assert case in ("pass", "rail")
        raw = {}
        path = JP["CAPTURES"] / "near-film/pass.csv"
        keys = "buttons", "stick_x", "stick_y"
    with path.open(newline="") as f:
        rows = {int(r["sample"]): r for r in csv.DictReader(f)}
    raw.update({n: tuple(int(r[k]) for k in keys) for n, r in rows.items()})
    if case == "rail":
        # Repeat the same history from boot. Only one horizontal stick sample changes.
        raw = {n: pad for n, pad in raw.items() if n <= 3608}
        assert raw[3584] == (32768, 8, -128)
        raw[3584] = (32768, -7, -128)
    return raw, rows


def replay(case, windows):
    raw, rows = load_inputs(case)
    assert list(raw) == list(range(34, 1 + max(raw)))
    g = JP["boot"]()
    faces = {g.address(f"sSurfacePool[{i}]"):
             683 + i + sum(i >= cut for cut in (968, 970, 972, 974, 1094))
             for i in range(1126)}
    pts = {}
    for n, pad in raw.items():
        tick(g, pad)
        if n < 4245 and case not in ("pass", "rail"):
            continue
        p = observe(g, faces)
        sv = tuple(g.read("gMarioState.slideVel" + d) for d in "XZ")
        p["stored"] = hypot(*sv)
        if n in (4245, 4254):
            assert ("box" if n == 4245 else "child") in p["events"]
        if n >= 4254:
            assert "child" in p["events"] and "pickup" not in p["events"]
        if case == "trim" and n in rows:
            assert (p["x"], p["y"], p["z"], *sv) == tuple(
                float(rows[n][k]) for k in ("x", "y", "z", "vx", "vz"))
        if case == "pass" or (case == "rail" and n <= 3583):
            assert (p["x"], p["y"], p["z"], p["speed"]) == tuple(
                float(rows[n][k]) for k in ("x", "y", "z", "speed"))
            assert p["act"] == int(rows[n]["action"], 16)
            assert p["pushes"] == list(map(int, rows[n]["pushes"].split()))
        if n - 1 in pts:
            prev = pts[n - 1]
            p["travel"] = dist((p["x"], p["z"]), (prev["x"], prev["z"]))
        pts[n] = p
    print(case, len(raw), "controller updates, held A")
    for a, b in windows:
        print("sample | action | floor | pushes | Y | signed speed | slide length | travel")
        for n in range(a, b + 1):
            p = pts[n]
            values = (f"{p[k]:.6f}" for k in ("y", "speed", "stored", "travel"))
            print(n, p["action"], p["floor"], p["pushes"], *values, sep=" | ")
    return pts


def main():
    west = replay("west", [(6759, 6762), (7109, 7111)])
    run = [west[n] for n in range(6760, 7110)]
    assert all(p["wall"] in (785, 1130) and p["action"] == "stomach slide"
               and isclose(p["stored"], 4.0, abs_tol=1e-6) for p in run)
    assert all(west[n]["y"] > west[n - 1]["y"] for n in range(6760, 7110))
    assert west[7111]["y"] == PEAK
    print("west", len(run), "contacts, rise", west[7109]["y"] - west[6759]["y"],
          "horizontal travel", sum(p["travel"] for p in run))
    trim = replay("trim", [(6684, 6686)])
    assert all(trim[n]["action"] == "stomach slide" for n in range(6684, 6687))
    assert trim[6685]["wall"] == 784 and not trim[6686]["pushes"]
    line = replay("pass", [(3583, 3585), (3614, 3615), (3622, 3622),
                           (3679, 3681), (3699, 3701), (3707, 3708), (3713, 3718)])
    assert line[3583]["action"] == "freefall land"
    assert line[3584]["action"] == line[3585]["action"] == "freefall"
    assert line[3584]["pushes"] == [768, 768] and not line[3585]["pushes"]
    assert all(line[n]["action"] == "decelerating" for n in range(3679, 3682))
    print("two movements at 1203 and 1202, rise", line[3681]["y"] - line[3679]["y"])
    assert line[3700]["pushes"] == [1034] + [1038] * 4
    assert line[3700]["action"] == "decelerating" and not line[3701]["pushes"]
    near = line[3714]
    xz = (near["x"], near["z"])
    print("3714", xz, near["yaw"], near["vy"], "distances to T11 and rail patch",
          dist(xz, (919, -5600)), dist(xz, (680.34, -5775.43)))

    rail = replay("rail", [(3583, 3585), (3600, 3602), (3605, 3605), (3608, 3608)])
    assert rail[3583] == line[3583]
    assert rail[3584]["action"] == "stomach slide" and rail[3584]["pushes"] == [768] * 4
    assert [(n, rail[n]["pushes"]) for n in range(3585, 3609)
            if rail[n]["pushes"]] == [(3605, [1067])]
    assert rail[3585]["vz"] < 0 < line[3585]["vz"]
    assert {rail[n]["floor"] for n in range(3584, 3601)} == {981, 982, 983, 984}
    assert rail[3601]["action"] == "freefall" and rail[3608]["floor"] == 1412
    print("rail rise before box break", rail[3601]["y"] - rail[3584]["y"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Leave assertions enabled to verify the controller histories.")
    main()

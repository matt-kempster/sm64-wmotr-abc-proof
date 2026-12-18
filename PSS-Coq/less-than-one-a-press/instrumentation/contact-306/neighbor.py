"""JP probes for horizontal T11 overlaps. See neighbor.md for the scope.
nim identified T11. Kieran made the reference recordings.
"""
import argparse
from collections import Counter
from pathlib import Path
import runpy

BASE = runpy.run_path(str(Path(__file__).with_name("slide-components.py")))
E, ENTRY, LOW, observe = (BASE[k] for k in ("E", "ENTRY", "LOW", "observe"))
f32, bits = BASE["f32"], BASE["bits"]
# x, z, launch speed, yaw and a deliberately lowered starting Y.
CASES = [
    (942.0625, -5642., 195.947723388671875, -5280, -2442.603515625),
    (956.9375, -5664., 305.567901611328125, -5600, -2438.631103515625),
]


def rounded(x):
    return f32(bits(x))


def check(movie, held, sweep):
    g = E["STAGE"]["enter_slide"](held)
    surfaces = {g.address(f"sSurfacePool[{i}]"): 683+i for i in range(968)}

    def step(pad=(0, 0, 0)):
        b, x, y = pad
        assert not b & E["A"]
        E["advance"](g, held, (b | (E["A"] if held else 0), x, y))
        assert not g.read("gPlayer1Controller.buttonPressed") & E["A"]

    def write(key, v):
        g.write("gMarioState." + key, v)

    BASE["prepare"](g, step, held, movie)
    cp = g.save_state()

    def setup(x, z, floor, s, a, offset_y=None):
        g.load_state(cp)
        t = f"sSurfacePool[{floor-683}]"
        nx, ny, nz = [g.read(t + ".normal." + k) for k in "xyz"]
        numerator = rounded(rounded(rounded(int(x)*nx) + rounded(int(z)*nz))
                            + g.read(t + ".originOffset"))
        h = rounded(-numerator/ny)
        for i, v in enumerate((x, h if offset_y is None else offset_y, z)):
            write(f"pos[{i}]", v)
        write("floor", g.address(t))
        write("floorHeight", h)
        write("forwardVel", s+1)
        write("faceAngle[1]", a)
        if movie is None:
            assert g.read("gMarioState.action") == BASE["BUTT"]
            write("forwardVel", 311.25)
            write("slideVelX", f32(3272668040))
            write("slideVelZ", f32(1133163825))
        else:
            assert g.read("gMarioState.action") == E["DECEL"]
        step()
        p = observe(g, surfaces)
        print("start", floor, x, z, "height", h, "set Y", offset_y, "speed", s, "yaw", a,
              "post", p["action"], p["floor"], p["x"], p["z"], p["pushes"])
        return p, h

    if movie is None:
        start = (953.87298583984375, -5666., 1511, 305.9869384765625, -14109)
        y = -2439.449462890625
        for test in (None, f32(bits(y)-1)):
            p, h = setup(*start, test)
            assert "pair" not in p["events"]
        p, h = setup(*start, y)
        assert p["pushes"] == [903, 1038] and "pair" in p["events"]
        assert p["act"] == BASE["AIR_BUTT"] and p["floorHeight"] == -8191
        assert p["speed"] == start[3] and p["x"] == 919.00030517578125
        print("butt drop", h-y, "launch", p["speed"], p["yaw"], p["vx"], p["vz"])
        drop = g.save_state()
        step(LOW["TAILS"]["delayed"][0])
        p = observe(g, surfaces)
        print("butt next", held, p["action"], p["floor"], p["x"], p["z"], p["pushes"])
        assert p["floorHeight"] == -8191 and p["pushes"] == [903]
        if held and sweep:
            results = Counter()
            for sx in range(-128, 128):
                for sy in range(-128, 128):
                    g.load_state(drop)
                    step((0, sx, sy))
                    results[g.read("gMarioState.floorHeight"), tuple(e["surface"]+683 for e in ENTRY["pushes"](g))] += 1
            print("butt first-stick results", results)
            assert results == {(-8191.0, (903,)): 65536}
        return

    for x, z, s, a, y in CASES:
        p, h = setup(x, z, 1511, s, a)
        assert p["act"] == E["DECEL"] and "pair" not in p["events"] and p["pushes"][0] == 1038
        p, _ = setup(x, z, 1511, s, a, f32(bits(y)-1))
        assert p["act"] == E["DECEL"] and "pair" not in p["events"] and p["pushes"][0] == 1038
        p, _ = setup(x, z, 1511, s, a, y)
        assert p["act"] == E["AIR"] and p["floorHeight"] == -8191
        assert p["pushes"] == [903, 1038] and "pair" in p["events"]
        assert p["x"] >= 919 and p["speed"] == s and p["yaw"] == a
        assert sum(e["type"] == "FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log()) == 1
        print("drop", h-y, "first query", ENTRY["pushes"](g)[0]["from"])
        drop = g.save_state()
        step(LOW["TAILS"]["delayed"][0])
        p = observe(g, surfaces)
        print("return", held, p["action"], p["floor"], p["x"], p["z"], p["pushes"])
        assert p["act"] == E["LAND"] and p["floor"] == 1511
        if held and sweep:
            counts = Counter()
            for sx in range(-128, 128):
                for sy in range(-128, 128):
                    g.load_state(drop)
                    step((0, sx, sy))
                    key = g.read("gMarioState.action"), surfaces.get(g.read("gMarioState.floor"))
                    counts[key] += 1
            print("first-stick sweep", s, counts)
            assert counts == {(E["LAND"], 1511): 65536}
    p, _ = setup(994., -5613., 1515, 305.98699951171875, -14480)
    assert "pair" not in p["events"]


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--sweep", action="store_true", help="Check each raw first stick with A inherited")
    args = ap.parse_args()
    for held in (False, True):
        check(None, held, args.sweep)
        check(args.movie, held, args.sweep)

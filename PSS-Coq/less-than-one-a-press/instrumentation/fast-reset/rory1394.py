"""JP controls crossing beneath wall 765 from the arch and elevated platform.

Use Kieran's opening, then rory_arch's ordinary warp and charge inputs.
The platform (1391, 1393, 1394 and 1395) is separate from Rory Coughlan's pin.
"""
import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_arch import charged, advance, check_a, B, CENTER, compact, tick
from rory_bounces import aim
from rory_arch_model import model_tick
from controller_transitions import alternatives

START = 2068
BRANCHES = (0, 27, 28, 30, 31, 32, 38, 39, 40, 41, 42)


def control(g, t):
    if t == 0:
        return B, 100, 67
    return aim(g, 19200 if t <= 14 else 17024 if t <= 27 else
               16384 if t <= 30 else -16384 if t == 40 else 0)


def compare(g, s, roots, pads, held):
    actions = Counter()
    events = Counter()
    entered = fast = 0
    for t in BRANCHES:
        for family, label, seq in alternatives(pads[t]):
            g.load_state(roots[t])
            peaks = []
            for u in range(t, 47):
                pad = seq[u-t] if u-t < len(seq) else pads[u]
                p = advance(g, s, pad, held(u))
                if p is None:
                    break
                check_a(g, held(u))
                events.update({"box", "child", "pickup"}.intersection(p["events"]))
                if (-6869 <= p["x"] <= -5845 and p["z"] > -1778 and
                        p["action"] == "freefall"):
                    peaks.append((u, p["speed"]))
            actions[p["action"] if p else "left"] += 1
            entered += bool(peaks)
            fast += any(u >= 43 and v >= 150 for u, v in peaks)
    print("alternatives", sum(actions.values()), actions, entered, fast, events, flush=True)
    assert sum(actions.values()) == 30*len(BRANCHES) and not events
    assert entered == (3 if held(28) else 59) and not fast


def all_sticks(g, cp):
    """Vary only poll 2109, then center on 2110. No A in either input."""
    z = 0x2000
    read = lambda field: g.read("gMarioState." + field)
    for buttons, expected in (
        (0, ("0x8a7", "0x10208b0", -16.0)),
        (B, ("0x10208b0", "0x10208b0", -16.0)),
        (z, ("0x8008a9", "0x8008a9", 0.0)),
        (B|z, ("0x10208b0", "0x10208b0", -16.0)),
    ):
        outcomes = Counter()
        walls = Counter()
        for x in range(-128, 128):
            for y in range(-128, 128):
                g.load_state(cp)
                tick(g, (buttons, x, y), False)
                action = read("action")
                walls[read("pos[0]")] += 1
                tick(g, CENTER, False)
                outcomes[(hex(action), hex(read("action")), read("forwardVel"))] += 1
        print("sticks", buttons, outcomes, len(walls), min(walls), max(walls), flush=True)
        assert outcomes == {expected: 65536}
        assert walls == {(-6810.20166015625 if buttons == z else -6819.0): 65536}


def geometry(g, surfaces):
    """Finite numeric checks for the conditional yaw argument in rory1394.md."""
    sine = [g.read(f"gSineTable[{i}]") for i in range(4096)]
    dx = lambda a: sine[(a & 65535) >> 4]
    dz = lambda a: dx(a + 16384)

    # Maximum 27-step west travel if the touchdown speed were only 178.
    assert 27*178 + 351*2.86 + 2 < 1390 + 4433
    assert 178 - 26*.16 > 173
    assert 274 + 31*.16 < 279

    # If unwrapped yaw at touchdown were <= -24000, every Z projection
    # has a negative sign. Use the most favorable cosine from each interval.
    zmax = -1610 + 2
    for j in range(1, 28):
        lo = -25080 - 512*j
        hi = min(-24069 + 512*j, -24000 + 512*(27-j))
        upper = max(map(dz, range(lo, hi+1)))
        assert upper < 0
        if j < 27:  # the partial landing update can only decrease Z
            zmax += 173*upper
    assert zmax < -3253

    lo, hi = -24000-4*512, -24069+31*512
    assert hi == -8197
    assert max(map(dx, range(lo, hi+1))) <= -.60
    assert min(map(dz, range(lo, hi+1))) >= -.80
    # Remaining turns within these four displacements are at most 3*512.
    bins = sorted(set(a & ~15 for a in range(lo, hi+1)))
    dot = min(dx(a)*dx(b) + dz(a)*dz(b) for a in bins for b in bins
              if abs(a-b) <= 3*512+16)
    assert dot > .98 and max(dx(a)**2 + dz(a)**2 for a in bins) < 1.001**2

    speed_sum = 4*178 - 10*2.86
    assert -4433 - .6*speed_sum + 2 < -4840
    assert -5049 - 4*279 - 2 > -6170
    assert -3252 - .8*4*279 - 2 > -4150
    assert -2718 + 4*279 + 2 < -1596

    # Floor footprint uses truncated coordinates. Include slack in the box.
    proposed = set()
    vertices = set()
    with surfaces.open() as f:
        rows = [row.split() for row in f]
    assert len(rows) == 1126
    for row in rows:
        face = int(row[0])
        if float(row[2]) <= .01:
            continue
        vs = [tuple(map(int, row[i:i+3])) for i in (5, 8, 11)]
        X, Y, Z = zip(*vs)
        if (max(X) < -6171 or min(X) > -4839 or max(Z) < -4151 or
                min(Z) > -1595 or max(Y) < -3505 or min(Y) > -2849):
            continue
        # A separating plane excludes the uphill end of 1137 and 1138.
        if max(z+5*y for x, y, z in vs) < -4151-5*3505:
            continue
        proposed.add(face)
        vertices.update((x, z) for x, y, z in vs)
    assert proposed == {1391, 1393, 1394, 1395}
    assert all(-5048 <= x <= -4434 and -3251 <= z <= -2719 for x,z in vertices)
    diameter2 = max((x-u)**2+(z-v)**2 for x,z in vertices for u,v in vertices)
    assert diameter2 < 615**2
    # Project onto the first direction, allowing 2 axis units of drift
    # and <1 per axis at each endpoint for floor-coordinate truncation.
    assert .98*speed_sum - 4 > 1.001*(615+3)
    print("geometry", zmax, hi, dot, speed_sum, sorted(proposed), flush=True)

def direct(g, s, root, held):
    """Use the original west face 1394 with a late B press."""
    from rory_arch import archpad, RELEASE

    g.load_state(root)
    for n in range(START, 2100):
        tick(g, archpad(n), held(0))
        check_a(g, held(0))
    for t in range(43):
        if t == 0:
            pad = RELEASE
        elif t == 34:
            pad = B, 0, 120
        else:
            pad = aim(g, 13312 if t <= 27 else 16384)
        p = advance(g, s, pad, held(t))
        check_a(g, held(t))
        if t in (27, 34, 42):
            print("direct", t+2100, pad, compact(p), flush=True)
        if t == 27:
            assert p["floor"] == 1394 and p["vy"] == 37.5
        if t == 34:
            assert p["action"] == "dive" and abs(p["speed"]-48.15) < .00001
    assert p["floor"] == (1389 if held(28) else 1410)
    assert p["action"] == "dive" and 37 < p["speed"] < 38
    assert (p["z"] > -1778) == (not held(28))


def run(movie, exhaustive, surfaces):
    pads = []
    baseline = []
    for case in ("release", "down", "up"):
        def held(t):
            return case == "down" or (case == "release" and t <= 27)

        g, s = charged(movie, held(0), START)
        if case == "release" and surfaces:
            geometry(g, surfaces)
        roots = {}
        for t in range(47):
            if case == "release":
                pads.append(control(g, t))
            if t in BRANCHES:
                roots[t] = g.save_state()
            previous = p if t else None
            p = advance(g, s, pads[t], held(t))
            assert p and not {"box", "child", "pickup"}.intersection(p["events"])
            check_a(g, held(t))
            if case == "release":
                baseline.append(compact(p))
            if case == "up":
                assert compact(p) == baseline[t]
            if t in (0, 27, 28, 30, 31, 39, 40, 41, 42):
                print(case, t+START, pads[t], compact(p), flush=True)
            if t == 27:
                assert p["floor"] == 1395 and p["vy"] == 37.5
                assert -24000 <= p["yaw"] <= -10245
                x0,z0 = int(p["x"]),int(p["z"])
                total = dx = dz = 0
            if 28 <= t <= 30:
                assert p["action"] == "butt slide air"
                dz += model_tick(g,previous,p)
                dx += p["speed"] * g.read(f"gSineTable[{(p['yaw'] & 65535) >> 4}]")
                total += p["speed"]
            if t == 30:
                assert 655 <= total <= 1116 and -3005 <= p["y"] <= -2930
                assert abs(int(p["x"])-x0-dx) <= 4 and abs(int(p["z"])-z0-dz) <= 4
                assert p["yaw"] < -8192 and p["floor"] == 1653 and p["y"]-p["floorHeight"] > 501
                print("platform",case,total,dx,dz,p["y"]-p["floorHeight"],flush=True)
            if t == 28:
                assert p["vy"] == (33.5 if held(t) else 9.375)
            if t == 31:
                assert p["action"] == "freefall" and p["yaw"] == -9931
            if t == 40:
                assert p["action"] == "freefall"
                if case == "down":
                    assert p["z"] == -1828 and p["floor"] == 1408
                else:
                    assert p["floor"] == 1417 and p["y"] == -3171
                    assert p["speed"] == 219.5218963623047 and p["yaw"] == -9931
                    assert p["x"] == -6810.20166015625 and p["z"] == -1768.4609375
            if t == 41 and case != "down":
                assert p["action"] == "air hit wall" and 772 in p["pushes"]
            if t == 42 and case != "down":
                assert p["action"] == "backward air kb" and p["speed"] == -16
        compare(g, s, roots, pads, held)
        direct(g, s, roots[0], held)
        if case == "release" and exhaustive:
            all_sticks(g, roots[41])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--all-sticks", action="store_true")
    ap.add_argument("--surfaces", type=Path)
    args = ap.parse_args()
    run(args.movie, args.all_sticks, args.surfaces)

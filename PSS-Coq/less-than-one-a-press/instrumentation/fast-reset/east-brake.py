"""Controller-only late braking and B at the 1129/1136 corner, JP."""
import argparse
from collections import Counter
from itertools import product
from math import hypot
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
I = HERE.parent
R = runpy.run_path(str(I / "rear-walk/alternatives.py"))
S, N = R["S"], R["N"]
B, BRAKE, SLIDE = 0x4000, 0x04000445, 0x00840452
TURN = ((96, -78), (88, -87), (80, -94), (71, -101), (61, -107), (32, -118))


def run(movie, held, sweep, late):
    g, floors = S["start"](movie, held)

    def tick(pad=N):
        S["tick"](g, pad, held)

    def read(field):
        return g.read("gMarioState." + field)

    def grounded():
        return read("pos[1]") == read("floorHeight") and read("vel[1]") == 0

    def show(n, stick):
        vx, vy, vz = read("vel")
        sx, sz = read("slideVelX"), read("slideVelZ")
        print(n, "stick", stick, "action", hex(read("action")), "speed", read("forwardVel"),
              "yaw", read("faceAngle[1]"), "floor", floors[read("floor")], "pos", read("pos"),
              "vel", (vx, vy, vz), "xz magnitude", hypot(vx, vz), "slide", (sx, sz),
              "stored magnitude", hypot(sx, sz), "slide yaw", read("slideYaw"),
              "input", hex(read("input")), "camera", read("area.camera.mode"), read("area.camera.yaw"),
              "request", bool(g.read("gCameraMovementFlags") & 0x2000),
              "pushes", [p["surface"] + 683 for p in S["ENTRY"]["pushes"](g)], flush=True)

    prefix = S["paths"]()["fast44"][:25] + [(0, x, y) for x, y in R["EAST"][:20]]
    assert len(prefix) == 3629 - 3584
    turn = ((99,-74), (94,-80), (87,-88), (75,-98), (53,-111)) if late else TURN
    zstick = (38,-117) if late else (21,-120)
    zsample = 3629 + len(turn) + 1
    press = zsample + 25
    for pad in prefix + [(0, x, y) for x, y in turn]:
        tick(pad)
    tick((0x2008, *zstick))
    print("A held" if held else "A up")
    show(zsample, zstick)
    for n in range(zsample+1, press):
        tick()
        assert read("action") == BRAKE and grounded()
        if n in (zsample+1, press-1):
            show(n, (0, 0))
    assert read("faceAngle[1]") == (2478 if late else 1507)
    initial = read("pos")
    cp = g.save_state()

    def example(x, y, button=B):
        g.load_state(cp)
        tick((button, x, y))
        print("B" if button else "no B")
        show(press, (x, y))
        tick()
        show(press+1, (0, 0))

    stick = (73,26) if late else (42,-115)
    example(*stick, button=0)
    example(*stick)
    if not sweep:
        return
    # The old direction grid used the first position. Check the other
    # branch at this exact braking prefix, and sample simultaneous buttons.
    if not late:
        masks = runpy.run_path(str(HERE / "controls.py"))["MASKS"]
        assert tuple(initial) == (-6551.490234375, -3762.90185546875, -3623.48681640625)
        def one(buttons, x, y):
            g.load_state(cp)
            tick((buttons, x, y))
            assert grounded()
            if buttons & B:
                assert read("action") == SLIDE and floors[read("floor")] == 1414
            else:
                assert read("forwardVel") == 0
            return read("action"), floors[read("floor")], tuple(read("pos")), read("vel[0]"), read("vel[2]")
        stop = one(0, 0, 0)
        for x, y in product(range(-128, 128), repeat=2):
            assert one(0, x, y) == stop
        for buttons, x, y in product(masks, (-120, 0, 120), (-120, 0, 120)):
            one(buttons, x, y)
        print("65536 unbuttoned stops", stop, "mask trials", len(masks)*9, flush=True)
    outcomes = Counter()
    fastest = closest = west = None
    vals = {}
    probes = Counter()
    nearest = None
    def span(key, value):
        lo, hi = vals.get(key, (value, value))
        vals[key] = min(lo, value), max(hi, value)

    for x, y in product(range(-128, 128), repeat=2):
        g.load_state(cp)
        tick((B, x, y))
        a, f = read("action"), floors[read("floor")]
        assert grounded() and a == SLIDE
        px, _, pz = read("pos")
        speed, face = read("forwardVel"), read("faceAngle[1]")
        tag = x, y, px, pz, speed, face
        distance = hypot(px + 6564, pz + 3761)
        if fastest is None or speed < fastest[4]:
            fastest = tag
        if closest is None or distance < closest[0]:
            closest = distance, tag
        if pz <= -3761 and (west is None or px < west[2]):
            west = tag
        # Compare each intended probe with the first wall push. Wafel
        # records the Y of the wall query, so only X and Z are used.
        steps = {}
        q = 0
        for e in g.frame_log():
            if e["type"] == "FLT_BEGIN_MOVEMENT_STEP":
                q = e["stepNum"]
                steps[q] = []
            if e["type"] == "FLT_WALL_PUSH" and q:
                steps[q].append(e)
        assert len(steps) == 4 and all(steps.values())
        last_x, _, last_z = initial
        passed = False
        for q, writes in steps.items():
            x0, _, z0 = writes[0]["from"]
            span("dx", x0-last_x)
            span("dz", z0-last_z)
            if not passed:
                span("entry support",964*(last_x+6564)+277*(last_z+3761))
                if z0 <= -3761:
                    passed = True
                    span("first across X", x0)
                    span("first across Z", z0)
                    probes[q, writes[0]["surface"]+683] += 1
                    pt = (x0+6564, x, y, q, last_x, last_z, x0, z0)
                    if nearest is None or pt < nearest:
                        nearest = pt
            last_x, _, last_z = writes[-1]["to"]
        if not passed:
            probes[0, 0] += 1
        span("speed", speed)
        span("yaw", face)
        span("x", px)
        span("z", pz)
        span("horizontal", hypot(read("vel[0]"), read("vel[2]")))
        span("stored", hypot(read("slideVelX"), read("slideVelZ")))
        tick()
        outcomes[f, hex(read("action")), floors[read("floor")], grounded()] += 1
        span("next speed", read("forwardVel"))
        span("next horizontal", hypot(read("vel[0]"), read("vel[2]")))
    print("first probes", probes, "closest", nearest, flush=True)
    print("outcomes", outcomes, "fastest", fastest, "closest", closest, "west", west,
          "ranges", vals, flush=True)
    assert sum(outcomes.values()) == sum(probes.values()) == 65536
    assert vals["entry support"][0] >= 50150
    if late:
        assert vals["dx"][0] >= -22 and vals["dz"][0] >= -78
        assert probes == {(4, 1136): 52064, (0, 0): 13472}
        assert nearest[:3] == (8.60791015625, 73, 26)
        assert vals["yaw"] == (1966, 2990)
    else:
        assert probes == {(2, 1136): 65536}
        assert nearest[:3] == (16.53076171875, 67, 27)
        assert vals["dx"][0] >= -16 and vals["dz"][0] >= -80
        assert vals["yaw"] == (995, 2019)
    assert outcomes == {(1414, hex(SLIDE), 1414, True): 65536}
    assert 89.999 < vals["horizontal"][0] <= vals["horizontal"][1] < 90.001
    assert vals["next horizontal"][1] < 89
    for pair in dict.fromkeys(row[:2] for row in (fastest, closest[1], west, nearest[1:]) if row):
        example(*pair)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--sweep", action="store_true")
    ap.add_argument("--late", action="store_true", help="aim for crossing on quarter four")
    args = ap.parse_args()
    for held in (False, True):
        run(args.movie, held, args.sweep, args.late)

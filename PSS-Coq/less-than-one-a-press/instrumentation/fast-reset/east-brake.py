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


def run(movie, held, sweep):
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
    for pad in prefix + [(0, x, y) for x, y in TURN]:
        tick(pad)
    tick((0x2008, 21, -120))
    print("A held" if held else "A up")
    show(3636, (21, -120))
    for n in range(3637, 3661):
        tick()
        assert read("action") == BRAKE and grounded()
        if n in (3637, 3660):
            show(n, (0, 0))
    assert floors[read("floor")] == 1416 and read("faceAngle[1]") == 1507
    cp = g.save_state()

    def example(x, y, button=B):
        g.load_state(cp)
        tick((button, x, y))
        print("B" if button else "no B")
        show(3661, (x, y))
        tick()
        show(3662, (0, 0))

    example(42, -115, 0)
    example(42, -115)
    if not sweep:
        return
    outcomes = Counter()
    fastest = closest = west = None
    vals = {}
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
    print("outcomes", outcomes, "fastest", fastest, "closest", closest, "west", west,
          "ranges", vals, flush=True)
    assert outcomes == {(1414, hex(SLIDE), 1414, True): 65536}
    assert vals["yaw"] == (995, 2019)
    assert 89.999 < vals["horizontal"][0] <= vals["horizontal"][1] < 90.001
    assert vals["next horizontal"][1] < 89
    for pair in dict.fromkeys(row[:2] for row in (fastest, closest[1], west) if row):
        example(*pair)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--sweep", action="store_true")
    args = ap.parse_args()
    for held in (False, True):
        run(args.movie, held, args.sweep)

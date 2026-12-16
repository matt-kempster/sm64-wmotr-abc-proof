"""JP floor 982 return. Replay braking through the bend and vary the B press."""
import argparse
from collections import Counter
from math import cos, hypot, pi, sin
from pathlib import Path
import runpy

WALK, BRAKE, CROUCH, SLIDE = 0x04000440, 0x04000445, 0x04808459, 0x00840452
Z_UP, B, N = 0x2008, 0x4000, (0, 0, 0)
EXAMPLE = [(0, -71, -84), (0, -63, -90), (0, -54, -96), (0, -44, -101),
           (Z_UP, -31, -106)] + [N] * 28


def replay(S, movie, held, sweep):
    g, ids = S["start"](movie, held)

    def tick(pad=N):
        S["tick"](g, pad, held)

    def m(k):
        return g.read("gMarioState." + k)

    def aim(angle, buttons=0):
        d = (angle - m("area.camera.yaw")) * (2*pi/65536)
        return buttons, round(110*sin(d)), round(-110*cos(d))

    def flags():
        return bool(g.read("gCameraMovementFlags") & 0x2000), bool(m("input") & 16)

    def horizontal():
        return hypot(m("vel[0]"), m("vel[2]"))

    def grounded():
        assert m("pos[1]") == m("floorHeight") and m("vel[1]") == 0

    def show(n):
        print(held, n, hex(m("action")), ids[m("floor")], *m("pos"),
              m("forwardVel"), m("faceAngle[1]"), *m("vel"), horizontal(), flags())

    for p in S["paths"]()["fast44"][:38]:
        tick(p)
    start = g.save_state()  # completed 3622
    for i, p in enumerate(EXAMPLE, 3623):
        tick(p)
        grounded()
        if i >= 3628:
            assert m("action") == BRAKE and flags() == (True, True)
        if i in (3627, 3628, 3655):
            show(i)
    assert i == 3655 and m("forwardVel") == -328.0050354003906
    assert ids[m("floor")] == 1423 and m("faceAngle[1]") == -4412
    bend = g.save_state()
    tick()
    show(3656)
    assert m("action") == 0x0C00023D and m("forwardVel") == 0
    g.load_state(bend)
    tick((B, 97, -52))
    show(3656)
    grounded()
    assert m("action") == SLIDE and flags() == (True, True)
    assert m("forwardVel") == -320.78533935546875 and abs(horizontal() - 90) < 0.001
    assert ids[m("floor")] == 1429 and m("faceAngle[1]") == -3972
    print("wall pushes", [p["surface"]+683 for p in S["ENTRY"]["pushes"](g)])
    tick()
    show(3657)
    grounded()
    assert m("action") == SLIDE and flags() == (False, False)
    assert m("forwardVel") == 88.51350402832031
    if not sweep:
        return

    counts, stops, seen = Counter(), Counter(), set()
    max_horizontal = max_forward = 0.0
    for target in range(-1000, -6501, -40):
        g.load_state(start)
        for n in range(3623, 3643):
            x, _, z = m("pos")
            if m("action") != WALK or z < 4067:
                break
            # One representative per observed group. Camera and animation
            # history can differ even when these attributes match.
            key = round(x, 2), round(z, 2), m("faceAngle[1]"), m("forwardVel"), m("area.camera.yaw")
            if x > -7200 and key not in seen:
                seen.add(key)
                before_z = g.save_state()
                for k in (0, -16384, 16384):
                    g.load_state(before_z)
                    tick(aim(m("faceAngle[1]") + k, Z_UP))
                    counts["Z"] += 1
                    if m("action") != CROUCH or m("pos[2]") < 4067:
                        continue
                    tick()
                    if m("action") != BRAKE or m("pos[2]") >= 4067:
                        continue
                    counts["cross"] += 1
                    first = True
                    for j in range(n+2, n+45):
                        if m("pos[2]") < -2600:
                            if first:
                                counts["bend"] += 1
                                first = False
                            before_b = g.save_state()
                            counts["positions"] += 1
                            for h in [None] + list(range(-32768, 32768, 4096)):
                                g.load_state(before_b)
                                tick((B, 0, 0) if h is None else aim(m("faceAngle[1]") + h, B))
                                counts["B"] += 1
                                grounded()
                                assert m("action") == SLIDE and flags() == (True, True)
                                tick()
                                grounded()
                                assert m("action") == SLIDE and flags() == (False, False)
                                max_horizontal = max(max_horizontal, horizontal())
                                max_forward = max(max_forward, abs(m("forwardVel")))
                            g.load_state(before_b)
                        tick()
                        if m("action") != BRAKE:
                            assert m("action") == 0x0C00023D and m("forwardVel") == 0
                            stops[S["ENTRY"]["pushes"](g)[-1]["surface"]+683] += 1
                            break
                g.load_state(before_z)
            tick(aim(target))
    print(len(seen), counts, stops, "max after neutral", max_horizontal, max_forward)
    assert len(seen) == 347
    assert counts == dict(Z=1041, cross=160, bend=145, positions=938, B=15946)
    assert stops == {1140: 76, 1139: 50, 1212: 19, 770: 15}
    assert max_forward < 96.769 and max_horizontal < 96.769


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--sweep", action="store_true", help="also test the A-up grid")
    args = ap.parse_args()
    driver = runpy.run_path(str(Path(__file__).resolve().parents[1] / "air-1044/starts.py"))
    for held in (False, True):
        replay(driver, args.movie, held, args.sweep and not held)

"""Two controller routes through the west gap beside wall 1136, JP Wafel."""
import argparse
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE.parent / "rear-walk/alternatives.py"))
S, N = R["S"], R["N"]
AIR, KB, POUND = 0x0100088C, 0x010208B0, 0x008008A9
B, Z = 0x4000, 0x2000
# Raw sticks from sample 3630. Tap C-up on the last listed stick.
SHORT = [(60,-71), (37,-30), (49,-50), (32,-37), (59,-63)]
LONG = [(48,-71), (24,-41), (27,-59), (29,-86), (19,-66), (11,-29),
        (11,-29), (8,-15), (56,-33), (50,-35), (27,-23), (53,-60)]
CASES = {
    "783": (SHORT, 3662, -326.08380126953125, 5354, 3,
            (-6566.99560546875, -3751.89697265625, -3766.49365234375),
            [779, 770, 779, 783]),
    "1066": (LONG, 3679, -308.3837585449219, 9066, 4,
             (-6564.0205078125, -3743.5498046875, -3794.700439453125),
             [779, 770, 779, 770, 779, 770, 1128, 1066]),
}


def inputs(sticks):
    fast = S["paths"]()["fast44"]
    pads = fast[:25] + [(0, x, y) for x, y in R["EAST"][:20]]
    assert len(pads) == 3629 - 3584
    return pads + [(0, x, y) for x, y in sticks[:-1]] + [(8, *sticks[-1]), (0, 0, -120)]


def replay(movie, held, sweep):
    g, ids = S["start"](movie, held)
    base = g.save_state()

    def tick(p=N):
        S["tick"](g, p, held)
        assert not S["ENTRY"]["pair"](g)

    def r(k):
        return g.read("gMarioState." + k)

    def flags():
        return bool(g.read("gCameraMovementFlags") & 0x2000), bool(r("input") & 16)

    def walls():
        return [w["surface"]+683 for w in S["ENTRY"]["pushes"](g)]

    def describe(n):
        return (n, hex(r("action")), ids.get(r("floor")), *r("pos"), r("forwardVel"),
                r("faceAngle[1]"), *r("vel"), flags(), walls())

    for name, (sticks, leave, speed, yaw, steps, point, expected) in CASES.items():
        g.load_state(base)
        pads = inputs(sticks)
        cross = 3584 + len(pads)
        turns = []
        print("via", name, "held", held, flush=True)
        for n in range(3585, leave+1):
            before = r("forwardVel")
            tick(pads[n-3585] if n <= cross else N)
            if n < cross:
                continue
            assert r("action") == (AIR if n == leave else S["E"]["DECEL"])
            assert flags() == (True, True)
            assert abs(r("forwardVel")) == abs(speed) + leave - n
            if n == cross:
                assert -6869 <= r("pos[0]") <= -5845 and r("pos[2]") <= 4067
            if before * r("forwardVel") < 0:
                turns.append(walls()[-1])
            if n == cross or before * r("forwardVel") < 0 or n >= leave-1:
                print(*describe(n))
        assert turns == expected and ids[r("floor")] == 1653
        assert r("forwardVel") == speed and r("faceAngle[1]") == yaw
        assert tuple(r("pos")) == point and r("vel[1]") == 0
        quarters = [e["stepNum"] for e in g.frame_log() if e["type"] == "FLT_BEGIN_MOVEMENT_STEP"]
        assert quarters == list(range(1, steps+1))
        print("quarter count", steps, flush=True)
        cp = g.save_state()
        for b in (0, B, Z, B | Z):
            g.load_state(cp)
            tick((b, 0, 0))
            print("buttons", b, *describe(leave+1))
            assert flags() == (False, False)
            if b & B:
                assert r("action") == KB and walls() == [943] and r("forwardVel") > 290
                tick()
                print(*describe(leave+2))
                assert r("forwardVel") == -16
            elif b == Z:
                assert r("action") == POUND and r("forwardVel") == 0
                for j in range(2, 26):
                    tick()
                    if not r("action") & 0x800:
                        print("land", *describe(leave+j))
                        break
            else:
                assert r("action") == AIR and walls() == [943]
        if not sweep:
            continue
        ranges = {}
        for x, y in product(range(-128,128), repeat=2):
            g.load_state(cp)
            tick((0, x, y))
            assert r("action") == AIR and flags() == (False, False)
            assert r("faceAngle[1]") == yaw and walls() == [943]
            assert r("pos[0]") < point[0] and r("pos[2]") < point[2]
            assert r("vel[0]") < 0 and r("vel[2]") < 0
            for k in ("forwardVel", "vel[0]", "vel[2]", "pos[0]", "pos[2]"):
                v = r(k)
                lo, hi = ranges.get(k, ((v,x,y), (v,x,y)))
                ranges[k] = min(lo, (v,x,y)), max(hi, (v,x,y))
        print("65536 sticks", name, "held", held, ranges, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--sweep", action="store_true")
    args = ap.parse_args()
    for held in (False, True):
        replay(args.movie, held, args.sweep)

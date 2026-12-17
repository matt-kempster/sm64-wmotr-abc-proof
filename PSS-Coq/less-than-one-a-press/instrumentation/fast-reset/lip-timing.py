"""JP input tests for a delayed C-up at the flat lip. See lip-timing.md."""
from collections import Counter
from itertools import product
from pathlib import Path
import argparse
import runpy

A = runpy.run_path(str(Path(__file__).with_name("aim-control.py")))
S, wrap, WALK, W = [A[k] for k in ("S", "wrap", "WALK", "W")]
DECEL, LAND = S["E"]["DECEL"], S["E"]["LAND"]
C_UP, B = 8, 0x4000
N = (0, 0, 0)
MOVE = (0, 0, -120)
WALK_PADS = [(-15,-121), (-127,-121), (-124,-98), (-120,-78), (-127,-67),
             (-128,-53), (-126,-39), (-122,-26), (-100,-68), (-126,-65),
             (-121,-49), (-119,-36), (-110,-23), (-127,-91), (-123,-72),
             (-126,-59), (-94,-35)]
KICK_PADS = [(60,95), (24,109), (19,110), (14,111), (9,112), (3,112),
             (-2,112), (-8,112), (-13,111), (-18,110), (-23,110)]
AIM = (13, -21)


def play(movie, held, sweep):
    g, floors = S["start"](movie, held)

    def r(field):
        return g.read("gMarioState."+field)

    def tick(p=N):
        S["tick"](g, p, held)

    def obs():
        return (floors.get(r("floor")), r("action"), r("faceAngle[1]"), r("forwardVel"),
                tuple(r("pos")), r("actionState"), r("actionArg"),
                r("input") & 16, g.read("gCameraMovementFlags") & 8192)

    def snapshot(tag, n):
        floor, action, yaw, v, xyz, *flags = obs()
        print(tag, n, floor, hex(action), yaw, v, *xyz, *flags)

    for p in A["FAST"]:
        tick(p)
    for xy in WALK_PADS:
        tick((0, *xy))
    snapshot("walk", 3623)
    assert r("action") == WALK and r("faceAngle[1]") == -1098
    before = g.save_state()

    def trial(label, tap, stick=AIM, kick=B | C_UP):
        g.load_state(before)
        rows = {}
        for n in range(3624, 3642):
            b = kick if n == 3624 else (C_UP if n == tap else 0)
            if n <= 3634:
                xy = KICK_PADS[n-3624]
            elif n == 3638:
                xy = stick
            elif n == 3639:
                xy = MOVE[1:]
            else:
                xy = (0, 0)
            tick((b, *xy))
            rows[n] = obs()
            if n in (3624, 3634, 3637, 3638, 3639, 3640, 3641):
                snapshot(label, n)
        return rows

    route = trial("hold" if held else "up", 3638)
    if not held:
        return
    assert route[3624][1] == 0x018008ac
    assert route[3634][:3] == (1790, LAND, -1098)
    assert all(route[n][3] == route[3634][3] for n in range(3635, 3638))
    assert route[3638][:3] == (1783, WALK, -626)
    assert route[3638][5:] == (0, 0, 0, 8192)
    assert route[3639][:3] == (778, DECEL, -626)
    assert route[3639][7] == 16
    for tap in (3634, 3635, 3636, 3637, 3639, None):
        trial("tap-"+str(tap), tap)
    bare = trial("bare", 3638, kick=B)
    assert bare[3624][:7] == route[3624][:7]
    assert bare[3638][:3] == (778, WALK, -688)
    assert bare[3639][1] == 0x00840452
    trial("same kick no B", 3638, kick=C_UP)
    trial("another steering angle", 3638, (-128, -128))
    g.load_state(before)
    for j, xy in enumerate(KICK_PADS):
        tick((B | C_UP if not j else 0, *xy))
    for n in range(3):
        tick()
    assert obs() == route[3637]
    cp = g.save_state()
    face, cam = r("faceAngle[1]"), r("area.camera.yaw")
    if sweep:
        pairs = product(range(-128, 128), repeat=2)
    else:
        candidates = {}
        for a, xy in W["sticks"](g).items():
            yaw = wrap(face+max(-2048, min(2048, wrap(a+cam-face))))
            candidates.setdefault(yaw, xy)
        pairs = candidates.values()
    counts = Counter()
    paths = {}
    for x, y in pairs:
        g.load_state(cp)
        tick((C_UP, x, y))
        a = obs()
        tick(MOVE)
        b = obs()
        same = a[2] == b[2]
        counts[(a[0], hex(a[1]), a[5], a[6], b[0], hex(b[1]), same)] += 1
        if a[1] == WALK and b[1] == DECEL and same:
            paths.setdefault(a[2], (x, y))
    print("trials", sum(counts.values()), counts)
    print("preserved", len(paths), sorted(paths))
    assert len(paths) == 27
    hits, turns = Counter(), Counter()
    for yaw, xy in paths.items():
        g.load_state(cp)
        tick((C_UP, *xy))
        tick(MOVE)
        assert obs()[:3] == (778, DECEL, yaw)
        history = []
        for n in range(3640, 3796):
            prev = r("forwardVel")
            tick()
            walls = tuple(p["surface"]+683 for p in S["ENTRY"]["pushes"](g))
            hits.update(set(walls))
            if prev*r("forwardVel") < 0:
                history.append((n, r("forwardVel"), r("faceAngle[1]"), walls))
                turns.update(walls[-1:])
            if r("action") != DECEL or abs(r("forwardVel")) < 230:
                break
        if yaw in (-626, -526, -592):
            print("route", yaw, xy, history[:7])
            snapshot("end", n)
    print("turn walls", turns)
    print("all push walls", hits)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--sweep", action="store_true")
    args = ap.parse_args()
    play(args.movie, True, args.sweep)
    play(args.movie, False, False)

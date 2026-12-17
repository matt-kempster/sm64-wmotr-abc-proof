"""Controller replays of a jump kick to a flat landing, then a second walk."""
import argparse
from math import cos, pi, sin
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
W = runpy.run_path(str(HERE.parent / "rear-walk/walk.py"))
S, wrap = W["S"], W["wrap"]
B, Z, UP = 0x4000, 0x2000, 8
N = (0, 0, 0)
WALK, KICK, PUNCH, LAND = 0x04000440, 0x018008AC, 0x00800457, 0x04000471
DECEL, SLIDE = 0x0400044A, 0x00840452
WEST = [(29,108), (24,109), (18,111), (12,111), (7,112), (1,112),
        (-5,112), (-10,112), (-16,111), (-21,110), (-26,109)]


def check(movie, held, scan):
    g, floors = S["start"](movie, held)
    tick = lambda pad=N: S["tick"](g, pad, held)
    m = lambda field: g.read("gMarioState."+field)
    bits = lambda: (bool(g.read("gCameraMovementFlags") & 8192), bool(m("input") & 16))

    def show(n):
        print(held, n, hex(m("action")), bits(), m("forwardVel"), m("faceAngle[1]"),
              floors.get(m("floor")), *m("pos"), *m("vel"))

    def kick(qs, n):
        for i, xy in enumerate(qs):
            tick(((B | UP) if i == 0 else 0, *xy))
            assert bits() == (i == 0, False)
            assert m("action") == ((KICK if i < 10 else LAND) if held else PUNCH)
            if i in (0, 1, 10):
                show(n+i)
        speed = m("forwardVel")
        for i in range(3):
            tick()
            assert bits() == (False, False)
            if held:
                assert m("action") == LAND and m("forwardVel") == speed
        show(n+13)

    fast = S["paths"]()["fast44"]
    for pad in fast[:22]:
        tick(pad)
    base = g.save_state()
    tick((0, 8, -56))
    kick([(0, 127)]*11, 3608)
    tick((UP, 0, 127))
    show(3622)
    if held:
        assert m("action") == WALK and bits() == (True, False)
        turns = []
        for n in range(3623, 3691):
            old = m("forwardVel")
            tick((0, 0, -120) if n == 3623 else N)
            assert m("action") == DECEL and bits() == (True, True)
            walls = [e["surface"]+683 for e in S["ENTRY"]["pushes"](g)]
            assert not any(x == 903 and y in (1034,1038) for x,y in zip(walls,walls[1:]))
            if old*m("forwardVel") < 0:
                turns.append(walls[-1])
            if n in (3629, 3679, 3688):
                show(n)
            if n == 3629:
                assert m("forwardVel") == -366.3310546875 and floors[m("floor")] == 782
        assert turns == [1135,1008,1199,1194,1188]
    else:
        assert m("action") == PUNCH and abs(m("forwardVel")) < 264

    g.load_state(base)
    for pad in fast[22:38]:
        tick(pad)
    start = g.save_state()
    tick((0, -52, -128))
    kick(WEST, 3624)
    checkpoint = g.save_state()
    for x, y, yaw in [(0, 127, 901), (-127, 0, -3195)]:
        g.load_state(checkpoint)
        tick((0, x, y))
        show(3638)
        assert bits() == (False, False)
        if not held:
            assert m("action") == PUNCH and abs(m("forwardVel")) < 247
            continue
        assert m("action") == WALK and floors[m("floor")] == 778
        assert m("forwardVel") == -355.716583251953125 and m("faceAngle[1]") == yaw
        tick((0, 0, -120))
        show(3639)
        assert m("action") == SLIDE and m("forwardVel") < -353
        tick()
        show(3640)
        assert m("action") == SLIDE and abs(m("forwardVel")) < 98

    if not (scan and held):
        return
    g.load_state(start)
    cam = m("area.camera.yaw")
    first = {max(-2048, min(2048, wrap(a+cam))): xy for a,xy in W["sticks"](g).items()}
    hits, trials, peak = 0, 0, 0
    for a,xy in first.items():
        g.load_state(start)
        tick((0,*xy))
        assert m("faceAngle[1]") == a
        for j in range(11):
            angle = (a + 32768 - m("area.camera.yaw")) * pi / 32768
            tick(((B | UP) if j == 0 else 0, round(112*sin(angle)), round(-112*cos(angle))))
        if m("action") != LAND:
            continue
        for _ in range(3):
            tick()
        if m("forwardVel") >= -355 or m("pos[2]") <= 4067:
            continue
        cp = g.save_state()
        for stick in ((0,127),(-127,0),(127,0),(0,-127)):
            g.load_state(cp)
            for j in range(6):
                tick((0,*stick))
                if m("action") != WALK:
                    break
                if not (-6869 <= m("pos[0]") <= -5845 and m("pos[2]") <= 4067):
                    continue
                assert bits() == (False, False)
                hits += 1
                mouth = g.save_state()
                for b in (0, B, Z, UP, B|Z, B|UP, Z|UP, B|Z|UP):
                    g.load_state(mouth)
                    tick((b, 0, -120))
                    assert m("action") == SLIDE
                    tick()
                    assert m("action") == SLIDE
                    peak = max(peak, abs(m("forwardVel")))
                    trials += 1
                break
    print("initial facings, entries, continuations, peak", len(first), hits, trials, peak)
    assert (len(first), hits, trials) == (426, 523, 4184) and peak < 100


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--scan", action="store_true")
    args = ap.parse_args()
    for held in (True, False):
        check(args.movie, held, args.scan)

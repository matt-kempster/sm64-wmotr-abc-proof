"""Controller-only delayed C-up and braking-B branches in JP PSS."""
import argparse
from collections import Counter
from math import cos, hypot, pi, sin
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE.parent / "rear-walk/alternatives.py"))
S, N = R["S"], R["N"]
WALK, CROUCH, BRAKE, BUTT = 0x4000440, 0x4808459, 0x4000445, 0x840452


def run(movie, held):
    g, ids = S["start"](movie, held)
    base = g.save_state()

    def m(k):
        return g.read("gMarioState." + k)

    def tick(pad=N):
        S["tick"](g, pad, held)
        assert not S["ENTRY"]["pair"](g)

    def stick(h, b=0):
        a = (h - m("area.camera.yaw")) * (2*pi/65536)
        return b, round(120*sin(a)), round(-120*cos(a))

    def state():
        return (hex(m("action")), ids.get(m("floor")), *m("pos"), m("forwardVel"),
                m("faceAngle[1]"), *m("vel"))

    def slide(kind, name, path, before, n):
        for h in [None] + list(range(-32768, 32768, 4096)):
            g.load_state(before)
            b = 0x4000 if kind == "brake" else 0
            pad = (b,0,0) if h is None else stick(m("faceAngle[1]")+h,b)
            tick(pad)
            stats[kind, "tests"] += 1
            stats[kind, hex(m("action"))] += 1
            if m("pos[1]") > m("floorHeight"):
                print("AIR", held, kind, name, path, n, pad, state(), flush=True)
                stats[kind, "air"] += 1
            first = state()
            tick()
            speed = hypot(m("vel[0]"),m("vel[2]"))
            if speed > best.get(kind, (-1,))[0]:
                best[kind] = (speed, name, path, n, pad, first, state())

    fast = S["paths"]()["fast44"]
    for name, prefix, angles in (
        ("east", fast[:25] + [(0,*xy) for xy in R["EAST"][:20]], range(100,7901,130)),
        ("west", fast[:38], range(-7400,-399,140)),
    ):
        stats, stops, best = Counter(), Counter(), {}
        g.load_state(base)
        for p in prefix:
            tick(p)
        start = g.save_state()
        seen = set()
        for target in angles:
            g.load_state(start)
            walk = []
            for n in range(3585+len(prefix), 3646):
                x,y,z = m("pos")
                if m("action") != WALK or z < 4067:
                    break
                key = (*m("pos"), m("forwardVel"), m("faceAngle[1]"), m("area.camera.yaw"))
                if -7300 < x < -5550 and z < 4950 and key not in seen:
                    seen.add(key)
                    cp = g.save_state()
                    for b in (8,0x2008):
                        for offset in range(-32768,32768,8192):
                            g.load_state(cp)
                            pad = stick(m("faceAngle[1]")+offset, b)
                            tick(pad)
                            stats["tested", b] += 1
                            if b == 8:
                                if m("action")==WALK and m("pos[2]")<4067 and m("pos[1]")>-4600:
                                    slide("delay", name, walk+[pad], g.save_state(), n+1)
                                continue
                            if m("action")!=CROUCH or m("pos[2]")<4067:
                                continue
                            tick()
                            if m("action")!=BRAKE or m("pos[2]")>=4067 or m("pos[1]")<-4600:
                                continue
                            stats["cross"] += 1
                            for k in range(n+2,n+48):
                                if m("pos[2]") < -3000:
                                    before = g.save_state()
                                    slide("brake", name, walk+[pad], before, k)
                                    g.load_state(before)
                                tick()
                                if m("action")!=BRAKE:
                                    walls = S["ENTRY"]["pushes"](g)
                                    stops[hex(m("action")), walls[-1]["surface"]+683 if walls else None] += 1
                                    break
                    g.load_state(cp)
                p = stick(target)
                tick(p)
                walk.append(p)
        print("result", held, name, len(seen), stats, stops, best, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    for held in (True, False):
        run(args.movie, held)

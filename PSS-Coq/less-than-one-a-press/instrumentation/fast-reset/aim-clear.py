"""Check actual high-speed XZ displacement against each chosen walking yaw."""
import argparse
from bisect import bisect
from collections import Counter
from math import hypot
from pathlib import Path
from random import Random
import runpy

AIM = runpy.run_path(str(Path(__file__).with_name("aim-control.py")))
S, W, WALK, FAST, wrap = (AIM[k] for k in ("S", "W", "WALK", "FAST", "wrap"))
EXACT = (12878, 18735, 18416, -7554, -6650, -6858, -19890, -14033, -14352)


def check(movie, held):
    g, _ = S["start"](movie, held)
    def tick(pad):
        S["tick"](g, pad, held)
    def r(field):
        return g.read("gMarioState." + field)

    for pad in FAST:
        tick(pad)
    assert r("forwardVel") == -384.88397216796875
    start = g.save_state()
    sticks = W["sticks"](g)
    angles = sorted(sticks)
    sine = [g.read("gSineTable[%d]" % i) for i in range(4096)]
    def nearest(theta):
        i = bisect(angles, theta)
        return min(angles[i-1], angles[i % len(angles)], key=lambda a: abs(wrap(a-theta)))

    def match(pos, yaw):
        x, y, z = r("pos")
        speed = r("forwardVel")
        sx, sz = sine[(yaw >> 4) % 4096], sine[((yaw >> 4)+1024) % 4096]
        error = hypot(x-pos[0]-speed*sx, z-pos[2]-speed*sz)
        return speed < -350 and r("faceAngle[1]") == yaw and error <= .02

    # Sample each attainable bin once per prefix. Prioritize an exact
    # target inside a bin when available. Do not keep testing successes.
    rng = Random(1181044)
    def approaches():
        for switch in (30, 0, 4, 6, 8, 12, 16, 20):
            yield (-8192 if switch else 8192), switch
        for _ in range(120):
            yield rng.randrange(-2048, 2049), rng.randrange(31)

    walk, lock, both = {}, {}, {}
    tries = 0
    for trial, (first, switch) in enumerate(approaches()):
        g.load_state(start)
        path = []
        for n in range(30):
            cam = r("area.camera.yaw")
            face = r("faceAngle[1]")
            before = tuple(r("pos"))
            speed = r("forwardVel")+1.1
            cp = g.save_state()
            lo = wrap(face-2048-cam)
            ix = bisect(angles, lo)
            candidates = {}
            for i in range(ix, ix+len(angles)):
                a = angles[i % len(angles)]
                if (a-lo) % 65536 >= 4096:
                    break
                h = wrap(a+cam)
                candidates.setdefault(h >> 4, (h, a))
            for d in (-2048, 2048):
                h = wrap(face+d)
                candidates.setdefault(h >> 4, (h, nearest(wrap(face+4*d-cam))))
            for h in EXACT:
                if abs(wrap(h-face)) < 2048 and wrap(h-cam) in sticks:
                    candidates[("exact", h)] = (h, wrap(h-cam))
            for key,(h,a) in candidates.items():
                if key in both:
                    continue
                # Prune predicted room-boundary crossings. All retained
                # displacements are independently measured in JP.
                x = before[0]+speed*sine[(h >> 4) % 4096]
                z = before[2]+speed*sine[((h >> 4)+1024) % 4096]
                if not (-7536.1 <= x <= -5177.9 and z <= 6517):
                    continue
                g.load_state(cp)
                pad = (8, *sticks[a])
                tries += 1
                tick(pad)
                if r("action") != WALK or not match(before,h):
                    continue
                xyz = tuple(r("pos"))
                v = r("forwardVel")
                record = (h, v, before, xyz, tuple(path+[pad]))
                walk.setdefault(key, record)
                tick(AIM["MOVE"])
                if (r("action") != AIM["E"]["DECEL"] or r("input") & 16 == 0
                        or r("faceAngle[1]") != h or r("forwardVel") >= -350):
                    continue
                lock.setdefault(key, record)
                if match(xyz,h):
                    both[key] = record
            g.load_state(cp)
            turn = first if n == 0 else (-8192 if n < switch else 8192)
            pad = (0, *sticks[nearest(wrap(face+turn-cam))])
            tick(pad)
            path.append(pad)
            if r("action") != WALK:
                break
        if trial in (0, 1, 7, 31, 127):
            print("prefixes",trial+1,"tries",tries,"bins",*[sum(type(k) is int for k in d) for d in (walk,lock,both)], flush=True)
    for name, d in (("walk",walk),("lock",lock),("both",both)):
        print(name, "quadrants",sorted(Counter(k//1024 for k in d if type(k) is int).items()))
        print(name, "exact", [k[1] for k in d if isinstance(k,tuple)])
    for h in EXACT:
        key = ("exact",h)
        for name, d in (("both",both), ("lock",lock), ("walk",walk)):
            if key in d:
                print(name, d[key])
                break
    return walk, lock, both


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("movie", type=Path)
    p.add_argument("--a-up", action="store_true")
    p.add_argument("--compare", action="store_true")
    args = p.parse_args()
    rows = check(args.movie, not args.a_up)
    if args.compare:
        assert rows == check(args.movie, args.a_up)
        print("identical witnesses for both A histories")

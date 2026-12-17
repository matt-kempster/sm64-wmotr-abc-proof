"""Produce JP stick witnesses for individual 16-bit rear-walk facings."""
import argparse
from bisect import bisect
from collections import Counter
from pathlib import Path
from random import Random
import runpy

AIM = runpy.run_path(str(Path(__file__).with_name("aim-control.py")))
S, W, WALK, FAST, wrap = (AIM[k] for k in ("S", "W", "WALK", "FAST", "wrap"))


def check(movie, held, target=None):
    g, _ = S["start"](movie, held)
    def tick(pad):
        S["tick"](g, pad, held)
    def r(field):
        return g.read("gMarioState." + field)

    for pad in FAST:
        tick(pad)
    assert r("forwardVel") == -384.88397216796875
    assert r("faceAngle[1]") == -32768 and r("action") == AIM["E"]["LAND"]
    start = g.save_state()
    sticks = W["sticks"](g)
    angles = sorted(sticks)
    print("nonzero stick angles", len(angles), flush=True)
    def nearest(theta):
        i = bisect(angles, theta)
        return min(angles[i-1], angles[i % len(angles)], key=lambda a: abs(wrap(a-theta)))

    # All non-clipped final turns at this camera, represented as a bit set.
    mask = (1 << 65536) - 1
    raw = sum(1 << (a & 65535) for a in angles)
    left = mask if target is None else 1 << (target & 65535)
    def rotate(bits, count):
        n = count & 65535
        return mask & ((bits << n) | (bits >> (65536 - n)))

    results = {}
    rng = Random(1181044)
    def approaches():
        for switch in (30, 0, 4, 6, 8, 12, 16, 20):
            yield (-8192 if switch else 8192), switch
        for _ in range(1800):
            yield rng.randrange(-2048, 2049), rng.randrange(31)

    for trial, (first, switch) in enumerate(approaches()):
        g.load_state(start)
        path = []
        for n in range(30):
            cam = r("area.camera.yaw")
            face = r("faceAngle[1]")
            # Include both saturated turns even if no pad maps to the exact angle.
            region = rotate((1 << 4097) - 1, face-2048)
            ends = rotate((1 << 4096) | 1, face-2048)
            candidates = left & region & (rotate(raw, cam) | ends)
            if candidates:
                cp = g.save_state()
                before = r("pos")
                while candidates:
                    bit = candidates & -candidates
                    candidates ^= bit
                    angle = wrap(bit.bit_length()-1)
                    delta = wrap(angle-face)
                    intended = wrap(face+4*delta-cam) if abs(delta)==2048 else wrap(angle-cam)
                    pad = (8, *sticks[nearest(intended)])
                    g.load_state(cp)
                    tick(pad)
                    if r("action") != WALK or r("faceAngle[1]") != angle or r("forwardVel") >= -350:
                        continue
                    left ^= bit
                    xyz = tuple(r("pos"))
                    results[angle] = (r("forwardVel"), xyz, tuple(path+[pad]),
                                      (before[0], before[2]) == (xyz[0], xyz[2]))
                g.load_state(cp)
                if not left:
                    break
            turn = first if n == 0 else (-8192 if n < switch else 8192)
            pad = (0, *sticks[nearest(wrap(face+turn-cam))])
            tick(pad)
            path.append(pad)
            if r("action") != WALK:
                break
        if trial in (0,1,7,31,127,511) or not left:
            print("paths", trial+1, "verified", len(results), "missing", bin(left).count("1"), flush=True)
        if not left:
            break
    print("examples missing", [i for i in range(-32768,32768) if left & (1 << (i&65535))][:20])
    if results:
        print("speeds", min(v[0] for v in results.values()), max(v[0] for v in results.values()))
        print("stationary", sum(v[3] for v in results.values()))
        print("samples", sorted(Counter(3606+len(v[2]) for v in results.values()).items()))
    if target is not None and target in results:
        speed, xyz, path, stationary = results[target]
        print("facing", target, "speed", speed, "position", xyz, "stationary", stationary)
        g.load_state(start)
        print("sample,buttons_excluding_A,x,y")
        for n, (b, x, y) in enumerate(path, 3607):
            before = tuple(r("pos"))
            print(n, b, x, y, sep=",")
            tick((b, x, y))
        assert r("action") == WALK and r("faceAngle[1]") == target
        assert r("forwardVel") == speed and tuple(r("pos")) == xyz
        print("final walk displacement XZ", xyz[0]-before[0], xyz[2]-before[2])
        tick(AIM["MOVE"])
        print("next poll (0,-120)", hex(r("action")), r("faceAngle[1]"),
              r("forwardVel"), tuple(r("pos")))
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("movie", type=Path)
    p.add_argument("--facing", type=int)
    p.add_argument("--a-up", action="store_true")
    p.add_argument("--compare", action="store_true")
    args = p.parse_args()
    target = None if args.facing is None else wrap(args.facing)
    rows = check(args.movie, not args.a_up, target)
    assert set(rows) == (set(range(-32768, 32768)) if target is None else {target})
    if args.compare:
        other = check(args.movie, args.a_up, target)
        assert rows == other
        print("identical with both A histories")

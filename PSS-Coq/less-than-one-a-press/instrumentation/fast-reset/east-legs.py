"""Vary the 1140 departure and allow one change to the three remaining turns.

Conditional geometry screen, separate from the Rocq result. Last headings
must permit an unmodified floor 1510 probe. Between successive turns allow
a nonnegative multiple of the tabulated unit direction plus an error budget
in each coordinate, using generous rectangles around each projected wall.
"""
from pathlib import Path
import runpy

B = runpy.run_path(str(Path(__file__).with_name("east-bound.py")))
S, f, step, plane, wrap, turn = (B[k] for k in ("S", "f", "step", "plane", "wrap", "turn"))
WALLS = B["C"]["W"]
BOX = {i:tuple((min(p[k] for p in vs), max(p[k] for p in vs)) for k in (0,2))
       for i, (_,vs) in WALLS.items()}


def leg(i, k, h, sign, pad):
    j = (h & 65535) >> 4
    # Extract the allowed interval of ray parameters for each coordinate.
    # Compare endpoints by cross multiplication. Integer distances here
    # have at most 15 bits and the direction terms have at most 24.
    low, high = [], []
    for (u,v), (a,b), d in zip(BOX[i], BOX[k], (sign*S[j], sign*S[(j+1024)%4096])):
        l, r = a-v-pad, b-u+pad
        if not d:
            if not l <= 0 <= r:
                return False
            continue
        if d < 0:
            d, l, r = -d, -r, -l
        if r < 0:
            return False
        low.append((l,d))
        high.append((r,d))
    return all(l*q <= r*p for l,p in low for r,q in high)


def candidates(speed, sign):
    # Bound the components independently in the direction most favorable
    # for the X edge and the 903 plane, as in east-bound.py.
    for j in range(4096):
        vx, vz = sign*S[j], sign*S[(j+1024)%4096]
        x = step(993, f(speed*min(vx,0)))
        z = step(-5614, f(speed*max(vz,0)))
        if x <= 919 and plane(x,z) >= -50:
            assert vx < 0 and vz >= 0
            yield from (wrap(16*j+i) for i in range(16))


def viable(seq, possible, pad, changed):
    # The last negative-X and positive-Z travel must admit starting
    # X >= 993 and Z <= -5614, even with pad units of help.
    if BOX[seq[-1]][0][1] < 993-pad or BOX[seq[-1]][1][0] > -5614+pad:
        return
    for y in possible:
        # A mirror is its own inverse. The glancing test uses the
        # absolute difference and gives the same result on either side.
        a = turn(y, reversed(seq))
        if a is None or not 6614 <= a <= 14228:
            continue
        h, previous, sign = a, 1140, 1
        for w in seq:
            if not leg(previous, w, h, sign, pad):
                break
            if w == changed:
                j = (h & 65535) >> 4
                normal = WALLS[w][0]
                dot = sign*(S[j]*float(normal[0])+S[(j+1024)%4096]*float(normal[2]))
            previous, h, sign = w, turn(h,[w]), -sign
        else:
            assert h == y
            yield a, dot


def screen():
    tail = [1001,1198,1189]
    for extra in (False, True):
        for speed in (310,334):
            possible = list(candidates(speed, 1 if extra else -1))
            assert len(possible) == (752 if speed == 310 else 3472)
            for i in range(4 if extra else 3):
                found = {}
                for wall, (_,vs) in WALLS.items():
                    # Turning wall has at least one vertex at or below zero.
                    if min(p[1] for p in vs)>0:
                        continue
                    seq = tail[:i]+[wall]+tail[i if extra else i+1:]
                    hits = list(viable(seq, possible, 400, wall))
                    if hits:
                        headings, dots = zip(*hits)
                        found[wall] = min(headings), max(headings), min(dots), max(dots)
                        assert min(dots) > 0
                print("insert" if extra else "replace", speed, i, found, flush=True)


if __name__ == "__main__":
    screen()

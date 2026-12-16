"""Finite JP angle and rounded arithmetic check for four ground turns.

Run from the workspace with Wafel. This is outside Rocq. No candidate
positions or velocities are injected. Uses the same 903 and 1510 constants
as T11Ground and the normal-yaw calculation from controller-routing.
"""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE.parent/"controller-routing/turns.py"))
G, A, f, wrap, turn = (C[k] for k in ("G", "A", "f", "wrap", "turn"))
S = [G.read(f"gSineTable[{i}]") for i in range(4096)]
GRADE = 0.9835166335105896


def step(p, v):
    return f(p + f(GRADE * f(v / 4)))


def plane(x, z):
    return f(f(f(-0.46720826625823975*x) + f(0.8841472864151001*z)) + 5331.07666015625)


def check():
    for i,j,n in [(1139,1140,3307), (997,1001,-27572),
                  (1197,1198,7037), (1189,1190,-10825)]:
        assert A[i] == A[j] == n

    for sign in [1,-1]:  # speed sign after first reflection
        plus, minus, east = [], [], []
        for incoming in range(-32768,32768):
            a = turn(incoming,[1140])
            if a is None:
                continue
            b = turn(a,[1001,1198,1189])
            if b is None:
                continue
            # After three further reversals the sign is -sign.
            j = (b & 65535) >> 4
            west = sign*S[j]
            south = -sign*S[(j+1024)%4096]
            (plus if south>=0 else minus).append((west,south))
            if sign == 1 and 0<a<=14228:
                east.append((a,wrap(b+32768)))
        assert len(plus) == len(minus) == 9031
        if sign == 1:
            assert len(east)==6890 and min(east)==(7339,97) and max(east)==(14228,-6792)
            assert all(d==7436-a for a,d in east)

        w = max(x for x,z in plus)
        # With nonnegative Z velocity, even the fastest westward case
        # misses the X edge using the maximum allowed speed.
        x0 = step(993, f(-496*w))
        assert x0 == 919.0054931640625 and x0>919
        # With negative Z velocity, split the magnitude at 300.
        w = max(x for x,z in minus)
        south = max(z for x,z in minus)
        x1 = step(993, f(-300*w))
        x2 = step(993, f(-496*w))
        z2 = step(-5614, f(300*south))
        d = plane(x2,z2)
        assert x1==922.749267578125 and x1>919
        assert d==-62.08544921875 and d < -50
        print("first sign",sign,"passing all four angle tests",len(plus)+len(minus),
              "min X with nonnegative Z",x0,"min X with negative Z up to 300",x1,
              "max 903 distance with negative Z from 300",d)


def variants():
    """Grant any of the static wall normals even if the wall is too far away."""
    assert len(A) == 606
    tail = [1001, 1198, 1189]
    for extra in (True, False):
        rows = []
        for i in range(4 if extra else 3):
            passed = 0
            reached = []
            for wall in A:
                seq = tail[:i] + [wall] + tail[i if extra else i+1:]
                y = turn(11589, seq)
                if y is None:
                    continue
                passed += 1
                j = (y & 65535) >> 4
                sign = 1 if extra else -1
                # Favor each component independently over magnitudes 0..334.
                x = step(993, f(334 * min(sign*S[j], 0)))
                z = step(-5614, f(334 * max(sign*S[(j+1024)%4096], 0)))
                if x <= 919:
                    reached.append((plane(x,z), wall, y))
            hits = [r for r in reached if r[0] >= -50]
            rows.append((passed, len(reached), len(hits)))
            print("insert" if extra else "replace", i, rows[-1], max(reached,default=None), hits)
        if extra:
            assert [sum(col) for col in zip(*rows)] == [898, 62, 0]
        else:
            assert [r[-1] for r in rows] == [0, 0, 20]
            assert min(p[2] for _,w,_ in hits for p in C["W"][w][1]) == -4825
            assert all(S[(((y & 65535) >> 4)+1024)%4096] < 0 for _,_,y in hits)


if __name__=="__main__":
    check()
    variants()

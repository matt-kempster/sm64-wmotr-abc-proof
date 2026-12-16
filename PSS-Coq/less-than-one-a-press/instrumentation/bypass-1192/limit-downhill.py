"""JP replay of the 1192 return, controller and altered entry."""
from pathlib import Path
import runpy
import argparse
from fractions import Fraction as F

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE.parent/"near-charge/road.py"))
S = R["S"]


def run(movie, held):
    g, floors = S["start"](movie, held)
    _, name, n, x, y, u, v, *_ = R["CASES"][1]
    def read(k):
        return g.read("gMarioState."+k)
    pads = list(S["paths"]()[name])
    pads[n-3585] = (pads[n-3585][0], x, y)
    pads[-2] = (8, u, v)
    for k in range(3585, 3672):
        S["tick"](g, pads[k-3585] if k-3585 < len(pads) else S["N"], held)
    print("before", held, read("pos"), read("forwardVel"), read("faceAngle[1]"), floors[read("floor")])
    base = g.save_state()
    tests = [(0, 0, 0, 0, 0, -5926.346),
             (742., -2373.423828125, -6604., 1494, 21336, -5887.050),
             (760., -2344.266357421875, -6738., 1493, 21336, -5887.102),
             (778., -2364.78076171875, -6622., 1494, 21564, -5926.249)]
    for px, py, pz, floor, yaw, expected in tests:
        g.load_state(base)
        assert read("forwardVel") == 316.9427185058594
        crossing = None
        if floor:
            for i, val in enumerate((px, py, pz)):
                g.write(f"gMarioState.pos[{i}]", val)
            g.write("gMarioState.floor", g.address(f"sSurfacePool[{floor-683}]"))
            g.write("gMarioState.floorHeight", py)
            g.write("gMarioState.faceAngle[1]", yaw)
        for k in range(3672, 3683):
            x, _, z = read("pos")
            S["tick"](g, S["N"], held)
            walls = [p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]
            a, _, b = read("pos")
            assert read("action") == S["E"]["DECEL"] and not S["ENTRY"]["pair"](g)
            if k in (3672, 3676, 3679):
                assert walls[-1] == {3672:1192, 3676:1038, 3679:1190}[k]
                print(px, k, read("pos"), read("forwardVel"), read("faceAngle[1]"), walls)
            if k>=3679 and a<993<=x:
                assert not walls
                crossing = z + (993-x)*(b-z)/(a-x)
                print("cross", k, crossing)
        assert abs(crossing-expected) < .002


def limit():
    # Real coordinates and exact rational ratios of direction-table
    # values. See limit-downhill.md for the projected error budgets.
    D = runpy.run_path(str(HERE.parent/"fast-reset/east-legs.py"))
    W, sine, turn = D["WALLS"], D["S"], D["turn"]

    def z_at(w, x, d):
        (nx, ny, nz, k), _ = W[w]
        assert ny == 0
        return (d-nx*x-k)/nz

    def ray(yaw, sign):
        j = (yaw & 65535) >> 4
        return F(sign*sine[j]), F(sign*sine[(j+1024) % 4096])

    for w, twin in [(1038, 1034), (1190, 1189), (1192, 1191)]:
        assert W[w][0] == W[twin][0]
    assert D["step"](993,-323)>913 and D["plane"](913,D["step"](-5640,120)) < -50
    alpha = -W[1190][0][0]/W[1190][0][2]
    beta = z_at(1190,993,F(501,10))+5614
    for speed in (310,316,320,323):
        for sign in (-1,1):
            rows = []
            for yaw in D["candidates"](speed,sign):
                vx,vz = ray(yaw,sign)
                assert vx < 0 < vz and 323*vz < 120
                approach = turn(yaw,[1190])
                if approach is None:
                    continue
                ux,uz = ray(approach,-sign)
                assert uz < 0 < ux
                p,q = -uz/ux,-vz/vx
                assert p > q > 0
                a = z_at(1038,1041,F(499,10))+5614+48*p
                b = z_at(1192,1683,F(501,10))+5614+690*p
                def bound(error):
                    u = (max(a,b)+error-beta)/(alpha+p)
                    return beta+(alpha+q)*u+error
                rows.append((bound(2),bound(128)))
            hi,lo = (max(col) for col in zip(*rows))
            print("limit",speed,sign,len(rows),float(hi-5614),float(lo-5614))
            assert hi < -288 and lo < -26


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("movie",type=Path)
    args = parser.parse_args()
    limit()
    for held in (True,False):
        run(args.movie,held)

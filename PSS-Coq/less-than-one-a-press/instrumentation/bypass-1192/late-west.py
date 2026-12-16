"""JP finite tests of late turns after 1192, outside Rocq.

No edits to gameplay state. Uses the local PSS surface dump and JP angle tables.
See late-west.md for the grounding, reflection, speed and displacement assumptions.
"""
from fractions import Fraction as F
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
D = runpy.run_path(str(HERE.parent / "fast-reset/east-legs.py"))
BOX, W, turn, candidates, leg, S, step, plane = (
    D[k] for k in ("BOX", "WALLS", "turn", "candidates", "leg", "S", "step", "plane"))
A = D["B"]["C"]["A"]
LOW = [i for i, (_, vs) in W.items() if min(y for x, y, z in vs) <= 0]
ENDS = {sign: set(candidates(320, sign)) for sign in (-1, 1)}
TARGET = "probe start"


def ray(h, sign):
    j = (h & 65535) >> 4
    return sign * S[j], sign * S[(j + 1024) % 4096]


def bounds():
    assert len(W) == 606
    for i, j in [(1034, 1038), (1037, 1042), (1189, 1190), (1191, 1192)]:
        assert A[i] == A[j] and BOX[i] == BOX[j]
    for i, pts in {
        1038: {(656, -5798), (993, -5614)},
        1037: {(993, -5614), (1280, -5272)},
        1189: {(1683, -6267), (2085, -5586)},
        1192: {(999, -6723), (1683, -6267)},
    }.items():
        assert {(x, z) for x, _, z in W[i][1]} == pts
    for sign, headings in ENDS.items():
        assert len(headings) == 2112
        assert max(ray(k, sign)[1] for k in headings) < .34
        assert all(ray(k, sign)[0] < 0 < ray(k, sign)[1] for k in headings)
        print("sign", sign, "necessary yaws", len(headings), min(headings), max(headings))
    # At X >= 999 even pure west motion misses. At X >= 993 the raw
    # point has X > 914. At Z <= -5634 even the maximum Z movement then
    # leaves it out of range of the 903 plane.
    assert step(999, -320) > 919 and step(993, -320) > 914
    assert plane(914, step(-5634, 109)) < -50  # 109 > 320 * .34
    BOX[TARGET] = ((993, 999), (-5634, -5614))


def single_turn():
    # For either sign the incoming movement required by a single turn
    # on 1038 or 1037 goes in the wrong Z direction, even if no normal
    # direction is imposed on the 1192 departure.
    for w in (1038, 1037):
        incoming = [ray(turn(k, [w]), -sign)[1]
                    for sign, headings in ENDS.items() for k in headings]
        assert max(incoming) < -.86
        print("last wall", w, "maximum incoming unit Z", max(incoming),
              "minimum Z gap", BOX[w][1][0] - BOX[1192][1][1])

    # More generally grant any outward 1192 departure and any later
    # turning wall with a vertex at Y <= 0. No outward test on that wall.
    pad = 300
    nx, _, nz, _ = W[1192][0]
    for sign, headings in ENDS.items():
        for w in LOW:
            if BOX[w][0][1] < 993 - pad or BOX[w][1][0] > -5614 + pad:
                continue
            for k in headings:
                h = turn(k, [w])
                if h is None or turn(h, [1192]) is None or not leg(1192, w, h, -sign, pad):
                    continue
                x, z = ray(h, -sign)
                assert F(x)*nx + F(z)*nz < 0
    print("one later turn with outward 1192 departure", len(LOW), "low walls, no survivors")


def measured():
    # Measured yaw and sign, granting any initial position in the
    # 1192 projection. No test on the direction relative to normals.
    pad = 300
    totals = [0] * 4

    def visit(i, h, sign, n):
        totals[n] += 1
        assert h not in ENDS[sign] or not leg(i, TARGET, h, sign, pad)
        if n < 3:
            for w in LOW:
                k = turn(h, [w])
                if k is not None and leg(i, w, h, sign, pad):
                    visit(w, k, -sign, n + 1)

    visit(1192, 31702, -1, 0)
    print("31702 prefixes by number of further turns", totals, "no direct finish")


def double_turn(w, sign):
    # Assume speed <= 319 on 1192, loss one per ground update,
    # at most 318 tabulated units per subsequent update and up to
    # 150 additive displacement per axis per leg. The distance to the
    # first turn, to 1189, and back to the probe each costs >= 2 updates.
    pad = 150
    assert BOX[w][1][0] - BOX[1192][1][1] - pad > 318
    assert BOX[1189][0][0] - BOX[TARGET][0][1] - pad > 318
    for k in ENDS[sign]:
        h = turn(k, [1189])
        assert BOX[1189][0][0] - BOX[w][0][1] - pad > 318 * ray(h, -sign)[0]

    # 319 - 6 - 1 = 312, including the actual launch update.
    # Work relative to (993,-5614). All slopes use exact ratios of the
    # JP floating-point direction samples. See late-west.md for derivation.
    s, t = F(342, 287), F(681, 402)
    gaps = []
    for k in candidates(312, sign):
        h = turn(k, [1189])
        a = turn(h, [w])
        dx, dz = ray(a, sign)
        ux, uz = ray(h, -sign)
        vx, vz = ray(k, sign)
        assert dx < 0 < dz and uz < 0 < ux and vx < 0 < vz
        r0, r1, r2 = -F(dx)/F(dz), -F(uz)/F(ux), -F(vz)/F(vx)
        p = 0
        if w == 1037:
            p = min(287, (690 + pad - r0*(653 - pad)) / (1 + s*r0))
            if p < 0:
                continue
        upper = (653 - 690*r1 + (s+r1)*p + pad*(1+r1)) / (t+r1)
        lower = (633 - 690*r2 + pad*(-1-r2)) / (t+r2)
        gaps.append((lower - upper, a, k, upper, lower))
    gap, a, k, upper, lower = min(gaps)
    print(w, "via 1189, sign", sign, "min gap", float(gap),
          "1192 yaw", a, "probe yaw", k, "1189 X bounds", float(1683+upper), float(1683+lower))
    assert gap > (37 if w == 1038 else 8)


if __name__ == "__main__":
    bounds()
    single_turn()
    measured()
    for wall in (1038, 1037):
        for sign in (-1, 1):
            double_turn(wall, sign)

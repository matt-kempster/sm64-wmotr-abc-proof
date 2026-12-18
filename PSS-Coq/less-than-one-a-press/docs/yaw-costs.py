"""Filter a fixed ordinary wall order for one walk or ground-slide turn.

Reads the same JP/US arctan initializers and Rocq wall table as the study.
Supplies neither collision geometry nor a controller state. The sign column
assumes each ordinary turn flips speed and the edit preserves its sign.
"""
import argparse
from pathlib import Path
import runpy
from wall_geometry import MATH, _shared_words

SHORT = [770,779,770,779,783,1129,1209,1054,1156,997,1195,1014,1201]
FAST = [1135,1007,1204,1015,1201]


def wrap(h):
    return (h + 32768) % 65536 - 32768


def turn(h, n):
    if h is None or 10922 <= abs(wrap(h-n)) <= 21845:
        return None
    return wrap(2*n-h)


def reflect(h, normals):
    for n in normals:
        h = turn(h, n)
    return h


def slide(h, s):
    d = wrap(h-s)
    if 0 < d <= 16384:
        d = max(0, d-512)
    elif -16384 < d < 0:
        d = min(0, d+512)
    elif 16384 < d < 32768:
        d = min(32768, d+512)
    elif -32768 < d < -16384:
        d = max(-32768, d-512)
    return wrap(s+d), abs(d) > 16384


def arctan_outputs():
    table = _shared_words(MATH, "math_util", "gArctanTable", 1025,
                          r"Init_int16 \(Int\.repr \(?(-?\d+)\)?\)")
    return sorted({wrap(k*16384+j*a) for k in range(4) for j in (-1,1) for a in table})


def evaluate(walls, angles, order, start, targets, negative):
    ns = [walls[i][0] for i in order]
    for k in range(len(ns)+1):
        h = reflect(start,ns[:k])
        backwards = negative ^ bool(k % 2)
        if h is None:
            break
        # Select one parallel or antiparallel vector witness per output.
        vectors = {}
        for s in angles:
            y, back = slide(h,s)
            if back == backwards:
                vectors.setdefault(y,s)
        options = {}
        for aim in targets:
            need = reflect(aim,reversed(ns[k:]))
            if need is None:
                continue
            delta = wrap(need-h)
            assert reflect(need,ns[k:]) == aim
            options[aim] = (delta, abs(delta) <= 2048, vectors.get(need))
        yield k, h, backwards, options


def check(walls, angles):
    rows = list(evaluate(walls, angles, SHORT, -7498, range(20560,20576), True))
    assert len(rows) == 14
    possible = set()
    for k,h,back,options in rows:
        assert options[20560][:2] == (404 if k%2 else -404, True)
        for t,(delta,_,s) in options.items():
            if s is not None:
                assert slide(h,s) == (wrap(h+delta),back)
                possible.add(t)
    assert set(range(20560,20576))-possible == {20560,20566,20571,20575}
    assert rows[0][3][20562][2] == 24864
    assert [t for t,(_,_,s) in rows[5][3].items() if s is not None] == [20562,20568,20574]
    fast = list(evaluate(walls, angles, FAST, 0, range(20560,20576), True))
    assert len(fast) == 6
    assert all(not walk and s is None for *_,opts in fast for _,walk,s in opts.values())
    assert 7290 not in angles and slide(7400,7290)[0] == 7290
    assert slide(9448,-24576) == (8936,True) and -24576 in angles
    assert turn(0,10922) is None and turn(0,21845) is None
    assert turn(0,10921) is not None and turn(0,21846) is not None
    # The joint 3603/3607 search hits the position of the 6249 exit.
    # Ordinary reflections preserve the size of an inserted angular edit.
    order = FAST[:-1] + [1200,1018,1199,1026,1196,1031,1184,1034,1189]
    exits = list(evaluate(walls, angles, order, 0, range(-14048,-14032), True))
    assert len(exits) == 14 and exits[-1][1] == -5792
    assert walls[1189][0] == -10825 and turn(-7617, -10825) == -14033
    assert turn(-24158, -10825) is None
    for i, _, _, options in exits:
        assert options[-14033][0] == (-8241 if i % 2 else 8241)
        assert all(abs(delta) > 4*2048 and not walk and vector is None
                   for delta, walk, vector in options.values())
    print("Checked three wall orders, signed slide vectors and guard endpoints.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--walls", type=int, nargs="+", default=SHORT)
    parser.add_argument("--start", type=int, default=-7498)
    parser.add_argument("--target", type=int, default=20560)
    parser.add_argument("--bin", action="store_true", help="Try the whole sine-table bin.")
    parser.add_argument("--positive", action="store_true", help="Start at positive speed.")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    walls = runpy.run_path(str(Path(__file__).with_name("wall-orders.py")))["read_table"]()
    angles = arctan_outputs()
    if args.check:
        check(walls, angles)
    if not all(-32768 <= h <= 32767 for h in (args.start,args.target)):
        parser.error("Use signed 16-bit headings.")
    if any(w not in walls for w in args.walls):
        parser.error("Use PSS wall IDs from the static wall table.")
    base = args.target // 16 * 16
    targets = range(base,base+16) if args.bin else [args.target]
    print("After | facing | sign | delta to exact target | flat charged walk | slide exit target @ vector yaw")
    for k,h,back,opts in evaluate(walls, angles, args.walls, args.start, targets, not args.positive):
        exact = opts.get(args.target)
        walk = ("suffix blocked" if not exact else "out of range" if not exact[1] else
                "no edit needed" if exact[0] == 0 else "test input" if back else "capped at 48")
        vectors = " ".join(f"{t}@{s}" for t,(_,_,s) in opts.items() if s is not None)
        print(k, args.walls[k-1] if k else "start", "|", h, "|", "-" if back else "+",
              "|", exact[0] if exact else "blocked", "|", walk,
              "|", vectors or "none")

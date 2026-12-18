"""JP inputs from the 13292 prefix. See reset5673.md."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fast1001 import controls
from controller_starts import _driver, tick, MOVE, CENTER, UP, B, Z
from controller_observe import observe


def sweep(g, s, held, pads, before, sample):
    """Vary one raw pair. Compare the rear contact, not just the final angle."""
    g.load_state(before)
    for i in range(3603, sample):
        tick(g, pads[i-3585], held)
    cp = g.save_state()
    groups = Counter()
    aims = set()
    nearest = (float("inf"),)
    fastest = (float("inf"),)
    read = lambda key: g.read("gMarioState." + key)
    for x, y in product(range(-128, 128), repeat=2):
        g.load_state(cp)
        tick(g, (pads[sample-3585][0], x, y), held)
        for i in range(sample+1, 3608):
            tick(g, pads[i-3585], held)
        walk = read("action") == 0x04000440
        sidled = read("actionState") == 1 and read("actionArg") == 0 and s.get(read("wall")) == 735
        if walk:
            aims.add(read("faceAngle[1]"))
        tick(g, MOVE, held)
        key = (walk, sidled, hex(read("action")), read("faceAngle[1]"))
        groups[key] += 1
        if walk and sidled:
            v = read("forwardVel")
            px = read("pos[0]")
            nearest = min(nearest, (abs(px+5939.36962890625), x, y, v, px))
            fastest = min(fastest, (v, x, y, px))
    if sample == 3603:
        assert groups == {(True, True, "0x400044a", 0): 65536} and len(aims) == 1
        assert nearest[1:3] == (-117, -14) and fastest[1:3] == (-30, -128)
    else:
        assert groups[True, True, "0x400044a", 0] == 65311 and len(aims) == 372
        assert sum(n for k, n in groups.items() if not k[0]) == 225
    print("sweep", sample, groups.most_common(8), "categories", len(groups),
          "walk yaws", len(aims), "nearest", nearest, "fastest", fastest, flush=True)


# Last air input, sidestep X, reset X/Z, reset speed, X/Z on 3618
STARTS = [
    ((-100,-14), -5939.2451171875, -5939.2451171875, 6093.357421875,
     -381.6427001953125, -5923., 2339.44775390625),
    ((-117,-14), -5939.36572265625, -5939.36572265625, 6093.375,
     -381.625, -5923., 2339.64111328125),
    ((-30,-128), -5903.3623046875, -5903.3623046875, 6092.2734375,
     -382.7271423339844, -5903.3623046875, 2327.543701171875),
]


def replay(g, s, held, pads, before):
    history = []
    for pair, side, rx, rz, v, x, z in STARTS:
        g.load_state(before)
        for i in range(3603, 3691):
            pad = (0,*pair) if i == 3603 else (pads[i-3585] if i <= 3608 else CENTER)
            tick(g, pad, held)
            assert not g.read("gPlayer1Controller.buttonPressed") & 0x8000
            p = observe(g, s)
            history.append(tuple(p[k] for k in ("x","y","z","speed","yaw","act","pushes","first","request")))
            if i == 3607:
                assert p["wall"] == 735 and p["x"] == side and g.read("gMarioState.actionState")==1
                assert g.read("gMarioState.actionArg") == 0
            if i == 3608:
                assert (p["x"],p["y"],p["z"],p["speed"]) == (rx,-4587.,rz,v)
            if i == 3609:
                assert p["pushes"] == ([1648,1648,1648,1647] if side < -5923 else [])
            if i == 3618:
                assert (p["x"],p["z"],p["speed"]) == (x,z,v+10)
            if 3608 <= i < 3637:
                assert p["first"] and p["request"] and p["yaw"] == 0 and p["action"]=="decelerating"
            if i == 3637:
                assert p["wall"] == 1135 and p["speed"] > 0
            if i in (3607,3608,3618,3637):
                print("prefix", held, pair, i, p["x"], p["y"], p["z"], p["speed"], p["yaw"])
            assert "pair" not in p["events"]
            if i >= 3608 and (p["action"] != "decelerating" or abs(p["speed"]) <= 300):
                break
    return history


def window(g, s, held, pads, before):
    # One C-up tap and independently one B/Z combination, or omit either.
    attacks = [(0,0)] + list(product(range(3603,3608), (B,Z,B|Z)))
    stats, rapid, best = Counter(), Counter(), {}
    for cu, (t,b), mask, after in product([0,*range(3603,3608)], attacks, range(8), (CENTER,MOVE)):
        g.load_state(before)
        for i in range(3603,3619):
            if i <= 3607:
                xy = pads[i-3585][1:]
                if 3604 <= i <= 3606 and mask & (1 << (i-3604)):
                    xy = (-112,-124)
                pad = ((UP if i==cu else 0) | (b if i==t else 0),*xy)
            else:
                pad = after if i==3608 else CENTER
            tick(g,pad,held)
        p = observe(g,s)
        stats[p["action"]] += 1
        if p["speed"] <= -368.75 and p["z"] <= 3000:
            rapid[(p["action"],p["yaw"])] += 1
            best.setdefault((cu,t,b,mask,after), p["speed"])
    assert sum(stats.values()) == 1536 and rapid == {("decelerating", 0): 10}
    assert all(cu == 3607 and mask == 0 and after == MOVE for cu, _, _, mask, after in best)
    print("choices", held, sum(stats.values()), stats.most_common(), rapid, list(best.items())[:4])


def run(movie, held, samples):
    g, s = _driver()["S"]["start"](movie, held)
    pads = controls(13292)
    for pad in pads[:18]:
        tick(g, pad, held)
    before = g.save_state()
    history = replay(g, s, held, pads, before)
    window(g, s, held, pads, before)
    for sample in samples:
        sweep(g, s, held, pads, before, sample)
    return history


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("movie", type=Path)
    parser.add_argument("--sweep", type=int, choices=(3603, 3607), nargs="+", default=[])
    args = parser.parse_args()
    held = run(args.movie, True, args.sweep)
    up = run(args.movie, False, [])
    assert held == up

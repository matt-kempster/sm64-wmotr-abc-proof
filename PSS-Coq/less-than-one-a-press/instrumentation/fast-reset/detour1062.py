"""JP verification of the 1062 line and two shorter alternatives.
Use the local Wafel Python with -B and the JP opening movie.
"""
from collections import Counter
from pathlib import Path
import argparse
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import begin, tick, CENTER, MOVE, UP
from controller_observe import observe

W = runpy.run_path(str(HERE.parent/'rear-walk/walk.py'))
WRAP = W["wrap"]


def walk(pairs):
    return [(0,x,y) for x,y in pairs]


# The 3610..3631 walk is shared with early1136.py.
START = walk([
    (8,-49), (40,-63), (73,-67), (67,-35), (24,-11), (59,-16), (41,-14),
    (29,-17), (65,-62), (15,-13), (46,-55), (32,-27), (55,-37), (121,-64),
    (19,-11), (95,-84), (80,-59), (39,-25), (48,-25), (62,-25), (25,-11), (35,-55)])
ALTERNATE = walk([
    (10,-63), (28,-41), (44,-39), (82,-41), (45,-17), (50,-15), (62,-21),
    (17,-12), (53,-54), (43,-37), (66,-47), (48,-29), (53,-26), (41,-17),
    (63,-41), (43,-24), (33,-16), (18,-23), (57,-65), (26,-25), (119,-94), (25,-18)])
ORDERS = {
    "closer": [1136,1062,1211,1054,1192,1034,1191,1037,1189],
    "shorter": [1136,997,1194,1030,1193,1038,1190],
    "east": [1136,1009,1200,1192,1037],
}
LINES = {
    "closer": START + walk([(18,-31),(8,-19)]) + [(UP,-33,-86), MOVE],
    "shorter": START + walk([(13,-54),(8,-50),(-12,-123),(-24,-125)]) + [(UP,-50,-123), MOVE],
    "east": ALTERNATE + walk([(21,-58),(-14,-125)]) + [(UP,-44,-128), MOVE],
}
END = {
    "closer": (3707,281.08380126953125,-8228),
    "shorter": (3705,282.8837890625,-10678),
    "east": (3695,293.08380126953125,15022),
}


def setup(movie, held):
    g,s,base = begin(movie, held, "rear-aim")
    for n in range(3607,3610):
        tick(g, base(n), held)
    return g, s


def replay(movie, held):
    g,s = setup(movie, held)
    root = g.save_state()
    results = {}
    for name,pads in LINES.items():
        g.load_state(root)
        entry = 3609 + len(pads)
        turns = []
        for n in range(3610, entry+121):
            tick(g, pads[n-3610] if n<=entry else CENTER, held)
            p = observe(g,s)
            assert not set(p["events"]).intersection({"pair","box","child","pickup"})
            results[name,n] = tuple(p[k] for k in
                ("x","y","z","yaw","speed","action","floor","wall","pushes"))
            if n < entry:
                continue
            if n > entry and v*p["speed"] < 0:
                turns.append(p["wall"])
                show = True
            else:
                show = n == entry or p["action"] != "decelerating" or 903 in p["pushes"]
            v = p["speed"]
            if held and show:
                print(name,n,p["action"],p["wall"],p["x"],p["z"],v,p["yaw"],p["pushes"])
            if n == END[name][0]:
                assert turns == ORDERS[name] and (n,v,p["yaw"]) == END[name]
            if p["action"] != "decelerating":
                break
        assert n >= END[name][0]
    return results



def sweep(movie):
    """Branch on walking and C-up polls, then check the first two turns in JP."""
    g, surfaces = setup(movie, True)
    sticks = W["sticks"](g)
    read = lambda k: g.read("gMarioState." + k)
    root = g.save_state()

    def aim(h, button=0):
        h = WRAP(h - read("area.camera.yaw"))
        for d in range(180):
            for sign in (1, -1):
                xy = sticks.get(WRAP(h + sign*d))
                if xy is not None:
                    return (button, *xy)
        raise ValueError(h)

    def choices(lo, hi):
        out = {}
        cam, h = read("area.camera.yaw"), read("faceAngle[1]")
        for a, xy in sticks.items():
            sel = WRAP(h + max(-2048, min(2048, WRAP(a + cam - h))))
            if lo <= sel <= hi:
                out.setdefault(sel, xy)
        return out

    def finish(entries, pads, targets):
        pre = g.save_state()
        for lo, hi, final in targets:
            g.load_state(pre)
            tick(g, final, True)
            if surfaces.get(read("floor")) != 1783 or read("actionState") != 0:
                continue
            tick(g, MOVE, True)
            h = read("faceAngle[1]")
            if read("action") == W["E"]["DECEL"] and lo <= h <= hi:
                key = (*read("pos"), read("forwardVel"), h)
                entries.setdefault(key, pads + [final, MOVE])

    for p in START:
        tick(g, p, True)
    cp = g.save_state()
    near, late, east = {}, {}, {}
    for a, xy in choices(4200, 5400).items():
        g.load_state(cp)
        first = (0, *xy)
        tick(g, first, True)
        base = g.save_state()
        for b in [a-2048, 3250, 3570, 3900]:
            g.load_state(base)
            pad = aim(b)
            tick(g, pad, True)
            if -5790 < read("pos[0]") < -5680:
                finish(near, START + [first, pad],
                       [(h, h, (UP, *sx)) for h, sx in choices(450, 2500).items()])
    print("near", len(near), flush=True)
    for n in [3, 4, 5]:
        for a in range(900, 4000, 5):
            g.load_state(cp)
            pads = []
            for _ in range(n):
                pad = aim(a)
                pads.append(pad)
                tick(g, pad, True)
            if -5790 < read("pos[0]") < -5710:
                finals = dict.fromkeys(aim(h, UP) for h in range(530, 680, 3))
                finish(late, START + pads, [(520, 690, final) for final in finals])
    print("late", len(late), flush=True)
    for off in range(980, 1860, 8):
        g.load_state(root)
        pads = []
        for i in range(22):
            pad = aim(26624 + off if i == 0 else read("faceAngle[1]") + 4096)
            tick(g, pad, True)
            pads.append(pad)
        if read("action") != W["WALK"] or read("pos[2]") > 4200:
            continue
        base = g.save_state()
        for a in range(3900, 4790, 28):
            g.load_state(base)
            first = aim(a)
            tick(g, first, True)
            second = aim(a - 2600)
            tick(g, second, True)
            if -5790 < read("pos[0]") < -5710:
                finish(east, pads + [first, second],
                       [(h, h, (UP, *sx)) for h, sx in choices(330, 695).items()])
    print("east", len(east), flush=True)
    assert [len(near), len(late), len(east)] == [4096, 268, 1496]
    for name, entries, kind in [("closer",near,1062), ("shorter",late,997), ("east",east,1009)]:
        counts, routes = Counter(), Counter()
        assert LINES[name] in entries.values()
        for key, pads in entries.items():
            g.load_state(root)
            for pad in pads:
                tick(g, pad, True)
            v = read("forwardVel")
            assert (*read("pos"), v, read("faceAngle[1]")) == key
            turns = []
            for _ in range(80):
                tick(g, CENTER, True)
                if read("action") != W["E"]["DECEL"]:
                    break
                now = read("forwardVel")
                if v*now < 0:
                    turns.append(surfaces.get(read("wall")))
                    if len(turns) == 2:
                        counts[turns[1]] += 1
                        if turns[1] != kind:
                            break
                    if len(turns) == len(ORDERS[name]):
                        break
                v = now
            if turns[1:2] == [kind]:
                routes[tuple(turns)] += 1
        print(name, counts, routes.most_common(5), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--sweep", action="store_true")
    args = parser.parse_args()
    assert replay(args.movie, True) == replay(args.movie, False)
    print("Both histories match on the checked samples.")
    if args.sweep:
        sweep(args.movie)

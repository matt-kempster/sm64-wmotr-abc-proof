"""JP controller replay of the near drop, immediate Z and slide under the box.
Kieran made the input opening, nim identified T11. No state fields are set.
"""
import argparse
from collections import Counter
import csv
import json
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import Z, CENTER, _driver
from controller_transitions import alternatives
from drop_checks import CASES, fields, plan
from movement1512 import advance

DROP = 3714
WINDOWS = (3714, 3715, 3716, 3730, 3731, 3743, 3752, 3960, 3966, 3970,
           3972, 3973, 3974, 3975, 3976, 3977)
EVENTS = {"pair", "box", "child", "pickup"}


def suffix(n):
    if n == 3715:
        return Z, 0, 0
    if 3731 <= n <= 3915:
        return 0, 0, 127
    if 3916 <= n <= 3977:
        return 0, 23, 127
    return CENTER


def hitboxes(g):
    path = "gMarioState.marioObj"
    for j in range(240):
        box = f"gObjectPool[{j}]"
        if (g.read(box+".behavior") == g.address("bhvExclamationBox")
                and g.read(box+".oPosX") == -6385 and g.read(box+".oPosZ") == 5770):
            return path, box
    raise AssertionError("Expected the active PSS box")


def separation(g, mario, box):
    def get(obj, name):
        return g.read(obj+"."+name)
    dx = get(mario,"oPosX")-get(box,"oPosX")
    dz = get(mario,"oPosZ")-get(box,"oPosZ")
    floor = get(box,"oPosY")-get(box,"hitboxDownOffset")
    top = get(mario,"oPosY")-get(mario,"hitboxDownOffset")+get(mario,"hitboxHeight")
    return (hypot(dx,dz), get(mario,"hitboxRadius")+get(box,"hitboxRadius"),
            top, floor, floor-top)


def replay(movie, held, out):
    case = json.loads(CASES.read_text())["near"]
    walk, pads = plan(case)
    expected = case["predicted"]
    g, s = _driver()["S"]["start"](movie, held)
    obj = hitboxes(g)
    rows = []
    turns = []
    checkpoints = {}
    for n in range(3585, 4041):
        if n in WINDOWS or 3709 <= n <= DROP:
            checkpoints[n] = g.save_state()
        pad = pads.get(n, suffix(n))
        p = advance(g,s,pad,held)
        assert p and not EVENTS.intersection(p["events"])
        if walk < n < DROP and p["speed"]*prev["speed"] < 0:
            turns.append(p["wall"])
        prev = p
        if n == DROP:
            assert turns == expected["turns"] and turns[-3:] == [1190,1037,1190]
            assert p["action"] == "freefall" and abs(hypot(p["x"]-919,p["z"]+5600)-18.342) < .001
            assert abs(p["speed"]-expected["speed"]) < .00001 and p["yaw"] == expected["yaw"]
        if n == 3730:
            assert p["action"] == "ground pound land" and p["floor"] == 1033 and p["speed"] == 0
        if n in (3714,3715,3716,3724,3730,3731,3752,3977,4040):
            print("sample", held, n, p["action"], fields(p), flush=True)
        if n >= 3704:
            sep = separation(g,*obj)
            rows.append((n, *pad, p["action"], *fields(p), p["vx"], p["vy"], p["vz"], *sep))
            if sep[0] < sep[1]:
                print("inside radius", n, sep, flush=True)
    closest = min(rows, key=lambda row:row[-5])
    assert closest[0] == 3977 and closest[-1] == 114 and abs(closest[-5]-8.097) < .001
    if out:
        out.mkdir(parents=True, exist_ok=True)
        with (out / ("held.csv" if held else "released.csv")).open("w",newline="") as file:
            writer = csv.writer(file)
            writer.writerow(("sample","buttonsWithoutA","stickX","stickY","action","x","y","z",
                             "speed","yaw","floor","vx","vy","vz","distBox","radiusSum",
                             "marioTop","boxBottom","gap"))
            writer.writerows(rows)

    for n in range(3709,3726):
        start = min(n,DROP+1)
        g.load_state(checkpoints[start])
        actions = []
        for t in range(start,3771):
            p = advance(g,s,(Z,0,0) if t == n else CENTER,held)
            assert p and not EVENTS.intersection(p["events"])
            if t == start or actions[-1][1] != p["action"]:
                actions.append((t,p["action"],p["floor"]))
            if t > DROP and "air" not in p["events"]:
                break
        print("Z", held, n, actions, flush=True)

    for n in WINDOWS:
        summary = Counter()
        near = []
        for _,_,seq in alternatives(suffix(n)):
            g.load_state(checkpoints[n])
            tags = set()
            for t in range(n, n+28):
                pad = seq[t-n] if t-n < len(seq) else suffix(t)
                p = advance(g,s,pad,held)
                assert p
                tags.update(EVENTS.intersection(p["events"]))
                if p["floor"] == 1033 and "air" not in p["events"]:
                    tags.add("ground1033")
                if t == n:
                    tags.add(p["action"])
                if t >= 3950:
                    d,r,top,bottom,gap = separation(g,*obj)
                    if d < r:
                        near.append(gap)
                        tags.add("insideRadius")
            summary.update(tags)
        print("window",held,n,summary,"minimum vertical gap",min(near,default=None),flush=True)
    return rows


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--out",type=Path)
    args = ap.parse_args()
    held = replay(args.movie, True, args.out)
    released = replay(args.movie, False, args.out)
    print("Identical traces", held == released)

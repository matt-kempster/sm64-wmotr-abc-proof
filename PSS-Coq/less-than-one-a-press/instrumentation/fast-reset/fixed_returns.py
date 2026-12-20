"""Compare JP returns selected from the Fixed R camera experiment."""
import argparse
from collections import Counter
import json
from itertools import zip_longest
from math import hypot
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import CENTER, UP
from fixed_r import R, start
from fixed_walk import OUT, wrap
from heading_replays import late_choices, remaining_choices
from movement1512 import advance


def route(name, first, end, x, y):
    choices = dict(late_choices())
    choices.update({n:p for n,p,_,_ in remaining_choices()})
    pads = choices[name].copy()
    last = max(pads)-1
    assert pads[last][0] == UP and end < last
    for t in range(first,end+1):
        b,sx,sy = pads[t]
        pads[t] = (b|R,sx,sy)
    pads[last] = (UP,x,y)
    return pads


def compare(movie, held, rows):
    g, floors = start(movie, held)
    root = g.save_state()
    for i, name, window, xy, t, h, v, x, z, order in rows:
        g.load_state(root)
        pads = route(name, *window, *xy)
        seen, tags = [], set()
        prev = None
        for n in range(3585,3731):
            p = advance(g,floors,pads.get(n,CENTER),held)
            if p is None:
                assert n > t
                break
            tags.update(set(p["events"])-{"air"})
            if n > max(pads) and p["wall"] and p["speed"]*prev["speed"] < 0:
                seen.append(p["wall"])
            if n == t:
                assert seen == list(order) and p["wall"] == 1189
                assert p["yaw"] == h and abs(p["speed"]-v)<.001
                assert hypot(p["x"]-x,p["z"]-z)<.001
                print("JP",held,i,name,window,xy,t,p["yaw"],p["speed"],p["x"],p["z"])
            prev = p
        assert not tags, tags


def study():
    m = runpy.run_path(str(HERE.parents[1]/"docs/wall-ranges.py"))
    walls = m["base"]["read_table"]()
    old = {tuple(q["order"]) for q in json.loads(
           (HERE.parents[1]/"docs/wall-range-orders.json").read_text(encoding="utf8"))}
    for ext in ("pads","starts"):
        assert (OUT/("held."+ext)).read_bytes() == (OUT/("up."+ext)).read_bytes()
    counts, orders, picks = Counter(), {}, {}
    with (OUT/"held.pads").open() as pads, (OUT/"held.turns").open() as turns, \
            (OUT/"held.starts").open() as starts:
        for pad,line,seed in zip_longest(pads,turns,starts):
            assert pad and line and seed
            i,name,a,b,sx,sy,goal,fresh = pad.split()
            batch,index,*events = line.split()
            assert index == i and seed.split()[:2] == [batch,i] and batch=="11"
            counts["starts"] += 1
            if not int(fresh):
                continue
            counts["added"] += 1
            order = []
            yaw = int(seed.split()[-2])
            for item in events:
                if item == "pair":
                    counts["pairs"] += 1
                    continue
                k,t,h,s,x,_,z,_ = item.split(",")
                k,t,h,s,x,z = int(k),int(t),int(h),float(s),float(x),float(z)
                assert m["turn"](yaw,walls[k][0]) == h
                yaw = h
                order.append(k)
                if k != 1189:
                    continue
                counts["positive" if s>0 else "negative"] += 1
                target = -14033 if s>0 else 18735
                orders[tuple(order)] = m["diagnose"](walls,order,target)
                scores = {"nearest angle":abs(wrap(h-target)), "fastest":-abs(s),
                          "nearest position":hypot(x-m["X"],z-m["Z"])}
                if s>0:
                    scores["fastest positive"] = -s
                if tuple(order) not in old:
                    scores["new order"] = -abs(s)
                for key, score in scores.items():
                    if key not in picks or score < picks[key][0]:
                        picks[key] = score,(i,name,(int(a),int(b)),(int(sx),int(sy)),t,h,s,x,z,tuple(order))
    print(counts, "orders",len(orders),"ordinary survivors",
          sum("entry" in q for q in orders.values()),"new orders",len(set(orders)-old))
    assert counts == {"starts":13246,"added":11247,"positive":565,"negative":370}
    for label,(score,row) in picks.items():
        print(label,score,row)
    return list(dict.fromkeys(row for _,row in picks.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    rows = study()
    for held in (True,False):
        compare(args.movie,held,rows)

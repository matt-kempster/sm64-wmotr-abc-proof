"""Controller checks on both sides of the 1026 crossing. See air1026.md."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from air1026 import DIRECT
from movement1512 import advance, _driver, CENTER, MOTION, alternatives, WIDTH, in_goal


def schedules():
    # fast1205 row 779 uses the high approach and C-left on 3604.
    fast = dict(DIRECT)
    fast.update({3601:(0,-5,-118),3602:(0,-17,-118),3603:(0,-28,-117),
                 3604:(2,-6,-5),3607:(8,-102,-128)})
    return {"fast":fast,
            "single":{**DIRECT,3603:(0,-36,-125)},
            "wide":{**DIRECT,3603:(0,17,68)}}


EVENTS = {"pair","box","child","pickup"}
WINDOWS = [*range(3601,3609),*range(3658,3676)]


def trace(movie, key, held, compare):
    g,s = _driver()["S"]["start"](movie,held)
    path = schedules()[key]
    saves, original = {}, {}
    drop = None
    for t in range(3585,3701):
        if t in WINDOWS:
            saves[t] = g.save_state()
        p = advance(g,s,path.get(t,CENTER),held)
        if p is None:
            break
        original[t] = p
        assert EVENTS.isdisjoint(p["events"])
        if t>=3658 and drop is None and "air" in p["events"]:
            drop = t
        if t>=3658 and (p["wall"] or t in (3674,drop) or drop and t==drop+1):
            print(key,held,t,p["wall"],p["floor"],p["x"],p["y"],p["z"],p["speed"],
                  p["yaw"],p["action"],p["first"],p["request"],flush=True)
    assert all(original[t]["first"] and original[t]["request"] for t in range(3658,3675))
    if key=="wide":
        assert [(t,original[t]["wall"]) for t in range(3672,3691) if original[t]["wall"]] == [
            (3672,1026),(3675,1196),(3678,1031),(3682,1184),(3686,1034),(3690,1189)]
        assert (original[3690]["speed"],original[3690]["yaw"])==(297.81390380859375,-5792)
    else:
        assert drop==3688 and not original[3689]["first"] and not original[3689]["request"]
        assert original[3665]["wall"]==1026 and original[3669]["wall"]==1184
        assert original[3665]["yaw"]==-2582 and original[3674]["yaw"]==8508
        assert original[3669]["speed"]=={"fast":321.7839660644531,"single":321.76373291015625}[key]
    if not compare:
        return
    counts, last = Counter(), {}
    for start in WINDOWS:
        for family,label,seq in alternatives(path.get(start,CENTER)):
            g.load_state(saves[start])
            tags = set()
            near = any(original[t]["wall"] in (1022,1026) for t in range(3658,start))
            far = any(original[t]["wall"] in (1184,1196) for t in range(3658,start))
            for t in range(start,3701):
                pad = seq[t-start] if t-start<len(seq) else path.get(t,CENTER)
                p = advance(g,s,pad,held)
                if p is None:
                    break
                tags.update(EVENTS.intersection(p["events"]))
                if t not in original or any(p[k]!=original[t][k] for k in MOTION):
                    tags.add("motion")
                    if t==3674:
                        tags.add("different3674")
                if t==3674 and in_goal(14485,p):
                    tags.add("goal")
                if p["wall"] in (1022,1026):
                    near=True
                if p["wall"] in (1184,1196):
                    far=True
                if 3658<=t<=3673 and "air" in p["events"] and abs(p["speed"])>=306:
                    tags.add("fastAir")
                    if near and not far:
                        tags.add("duringCrossing")
                if t<3674 and t>=3658 and not p["first"] and not p["request"] and abs(p["speed"])>=306:
                    tags.add("unlocked")
            if tags.intersection(EVENTS | {"goal","duringCrossing","fastAir","unlocked"}):
                print("inspect",start,family,label,tags,flush=True)
            counts.update(tags)
            counts["tested"]+=1
            last.update({k:start for k in tags})
    assert counts["tested"]==len(WINDOWS)*WIDTH
    assert last["motion"]==3608 and not any(counts[k] for k in EVENTS | {"goal","fastAir","unlocked"})
    print(key,held,sorted(counts.items()),sorted(last.items()),flush=True)


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("key",choices=schedules())
    parser.add_argument("--compare",action="store_true")
    args=parser.parse_args()
    for held in (True,False):
        trace(args.movie,args.key,held,args.compare)

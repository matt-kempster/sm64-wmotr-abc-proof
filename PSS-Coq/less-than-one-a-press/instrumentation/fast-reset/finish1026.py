"""Fixed pickup tail and a separate supplied-heading comparison after 1201."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import B, Z, tick
from check_air1026 import DIRECT, schedules, advance, _driver, CENTER, alternatives, EVENTS


def check_boxes(g,s,held,root):
    # Independently check the sample windows used in Crossing1026.v.
    fork=_driver()["S"]["paths"]()["fork"]
    cases={"original":DIRECT, **schedules()}
    del cases["wide"]
    for name,a,b in [("36145",(61,-71),(-76,-51)),("36437",(97,-114),(-116,23))]:
        path=dict(enumerate(fork[:24],3585))
        for t,xy in ((3602,a),(3607,b)):
            path[t]=(path[t][0],*xy)
        cases[name]=path
    for name,path in cases.items():
        g.load_state(root)
        points=[]
        for t in range(3585,3675):
            p=advance(g,s,path.get(t,CENTER),held)
            if t>=3669:
                assert p["yaw"]==8508 and p["action"]=="decelerating"
                assert p["wall"]==(1184 if t==3669 else None)
                points.append((int(p["x"]),int(p["z"])))
        assert abs(points[0][0]-93)<=10 and abs(points[0][1]+6731)<=10
        assert abs(points[-1][0]-1222)<=10 and abs(points[-1][1]+5667)<=10
        assert all(max(abs(x-a),abs(z-b))<=425 for (x,z),(a,b) in zip(points,points[1:]))
        print("boxes",held,name,points)


def finish(g,s,held,root):
    tail = runpy.run_path(str(HERE.parent/"bypass-1192/positive-join.py"))["TAIL"]
    tail[:3] = [(0,-109,56), (0,8,39), (0,-115,-23)]
    for key,path in {"original":DIRECT, **schedules()}.items():
        g.load_state(root)
        for t in range(3585,3675):
            p=advance(g,s,path.get(t,CENTER),held)
            assert p is not None and EVENTS.isdisjoint(p["events"])
        for j,pad in enumerate([CENTER]+tail,3675):
            p=advance(g,s,pad,held)
            if p is None:
                break
            assert EVENTS.isdisjoint(p["events"]), (key,j,p)
        print("controller",held,key,"last poll",j)


def first_air(g,cp,button):
    # All sticks at the first unlocked poll of the assisted comparison.
    counts=Counter()
    min_x=float("inf")
    min_fast=float("inf")
    max_fast=float("-inf")
    read=lambda k:g.read("gMarioState."+k)
    names=g.mario_action_names()
    for x,y in product(range(-128,128),repeat=2):
        g.load_state(cp)
        tick(g,(button,x,y),True)
        counts[names[read("action")]]+=1
        end=read("pos[0]")
        min_x=min(min_x,end)
        if abs(read("forwardVel"))>=306:
            counts["fast"]+=1
            min_fast=min(min_fast,end)
            max_fast=max(max_fast,end)
    assert counts[{0:"ACT_FREEFALL",B:"ACT_DIVE",Z:"ACT_GROUND_POUND"}[button]]==65536
    assert counts["fast"]==(0 if button else 65536)
    if not button:
        assert min_x==2049.63671875 and max_fast==2056.612548828125
    span=(min_fast,max_fast) if counts["fast"] else None
    print("assisted stick",button,sorted(counts.items()),min_x,"fast X",span,flush=True)


def assisted(g,s,held,root,button):
    g.load_state(root)
    for t in range(3585,3662):
        p=advance(g,s,DIRECT.get(t,CENTER),held)
    assert (p["wall"],p["speed"],p["yaw"])==(1201,329.58746337890625,18402)
    # One supplied facing, solely to diagnose an early departure.
    g.write("gMarioState.faceAngle[1]",19296)
    states={}
    for t in range(3662,3676):
        states[t]=g.save_state()
        p=advance(g,s,CENTER,held)
        if t==3666:
            assert p["pushes"]==[1026,1026,1026,1027] and p["yaw"]==19296
        if t==3672:
            assert p["pushes"]==[1190,1191] and p["first"] and p["request"]
            assert p["action"]=="freefall" and p["speed"]==318.58746337890625
        if t==3673:
            assert not p["first"] and not p["request"]
        if t>=3672:
            print("assisted",held,t,p["x"],p["z"],p["yaw"],p["speed"],p["pushes"])
    if held and button is not None:
        first_air(g,states[3673],button)
    hits=Counter()
    for start in range(3671,3675):
        for family,label,seq in alternatives(CENTER):
            g.load_state(states[start])
            events=set()
            for t in range(start,3691):
                pad=seq[t-start] if t-start<len(seq) else CENTER
                p=advance(g,s,pad,held)
                if p is None:
                    break
                events.update(EVENTS.intersection(p["events"]))
                if t>=3673 and p["floor"]==1033:
                    events.add("1033")
                if t==3673:
                    events.add(p["action"])
                    if p["x"]<1692:
                        events.add("west")
                if t>=3673 and p["x"]<1692 and abs(p["speed"])>=306:
                    events.add("fastReturn")
            hits.update(events)
            hits["runs"]+=1
    assert hits["runs"]==96 and not any(hits[k] for k in EVENTS | {"1033","fastReturn"})
    print("assisted",held,sorted(hits.items()))


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--assisted",action="store_true")
    parser.add_argument("--air-stick",choices=("free","b","z"))
    args=parser.parse_args()
    if args.air_stick and not args.assisted:
        parser.error("--air-stick requires --assisted")
    for held in (True,False):
        g,s=_driver()["S"]["start"](args.movie,held)
        root=g.save_state()
        check_boxes(g,s,held,root)
        finish(g,s,held,root)
        if args.assisted:
            assisted(g,s,held,root,{"free":0,"b":B,"z":Z}.get(args.air_stick))

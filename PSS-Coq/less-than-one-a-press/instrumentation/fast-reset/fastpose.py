"""Controller checks for the fixed speed 13292 reset and the 1189 target."""
import argparse
from collections import Counter
from itertools import product
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from fast1001 import controls
from controller_starts import _driver,tick,CENTER,MOVE
from controller_observe import observe
from controller_transitions import original_alternatives as alternatives

SPEED = 315.6427001953125
GOAL = (1903.3, -5795.4)
KEYS = ("x","y","z","speed","yaw","act","floor","wall","pushes","request","first")

def dist(p):
    return hypot(p["x"]-GOAL[0], p["z"]-GOAL[1])


def tuned():
    pads = dict(enumerate(controls(13292),3585))
    pads.update({3601:(0,-128,-127), 3602:(0,-52,-41), 3603:(0,-55,-125), 3607:(8,-18,-128)})
    return pads


def checks(movie,held):
    g,s = _driver()["S"]["start"](movie,held)
    pads=tuned()
    before={}
    original={}
    for t in range(3585,3687):
        if t>=3601:
            before[t]=g.save_state()
        tick(g,pads.get(t,CENTER),held)
        p=observe(g,s)
        assert not g.read("gPlayer1Controller.buttonPressed")&0x8000
        original[t]=p
        if t in (3603,3607,3608,3637,3669,3671,3674,3678):
            print("tuned",held,t,p["x"],p["z"],p["speed"],p["yaw"],p["action"],p["wall"],p["floor"])
    assert (original[3608]["x"], original[3608]["speed"],original[3608]["z"],original[3608]["yaw"]) == (
        -5898.25732421875,-SPEED-66,6093.357421875,0)
    assert (original[3674]["x"],original[3674]["z"],original[3674]["speed"],original[3674]["yaw"]) == (
        1206.2626953125,-5667.05859375,SPEED,8508)
    stats=Counter()
    latest=0
    best={}
    for start in range(3601,3675):
        for family,label,poll in alternatives(pads.get(start,CENTER)):
            stats["attempts"]+=1
            g.load_state(before[start])
            prev=original[start-1]
            flags=set()
            for t in range(start,3687):
                pad=poll[t-start] if t-start<len(poll) else pads.get(t,CENTER)
                try:
                    tick(g,pad,held)
                except AssertionError:
                    if g.read("gCurrLevelNum")==27:raise
                    break
                if g.read("gCurrentArea").is_null():break
                assert not g.read("gPlayer1Controller.buttonPressed")&0x8000
                p=observe(g,s)
                if p["act"]!=original[t]["act"]:flags.add("action")
                if any(p[k]!=original[t][k] for k in KEYS[:5]):
                    flags.add("motion")
                    latest=max(latest,start)
                if p["speed"]*prev["speed"]<0 and p["wall"] in (1041,1189):
                    flags.add("turn"+str(p["wall"]))
                    print("turn",held,start,family,label,t,p["action"],p["wall"],p["x"],p["z"],p["speed"],p["yaw"])
                if "pair" in p["events"]:flags.add("pair")
                if t==3674:
                    for category,ok in [("speed",p["speed"]==SPEED),("fast",p["speed"]>=306),("any",True)]:
                        if not ok: continue
                        flags.add(category)
                        item=(dist(p),start,family,label,p["x"],p["z"],p["speed"],p["yaw"])
                        best[category]=min(best.get(category,(float("inf"),)),item)
                    if p["speed"]==SPEED and p["yaw"]==-14322:flags.add("target_yaw")
                prev=p
            stats.update(flags)
    print("checks",held,stats,"last motion change",latest,"nearest",best)
    return [tuple(p[k] for k in KEYS) for p in original.values()]


def play(movie,held,choices=None):
    g,s = _driver()["S"]["start"](movie,held)
    pads = dict(enumerate(controls(13292),3585))
    for t in range(3585,3607):
        tick(g,pads[t],held)
    root = g.save_state()
    read=lambda k:g.read("gMarioState."+k)
    positions={}
    count=0
    yaws=set()
    if choices is None:
        choices=product(range(-128,128),repeat=2)
    for x,y in choices:
        g.load_state(root)
        tick(g,(8,x,y),held)
        if max(abs(x),abs(y)) < 8:
            assert read("action")!=0x04000440
            continue
        assert read("action")==0x04000440 and read("actionState")==1
        assert read("actionArg")==0 and s.get(read("wall"))==735
        assert read("forwardVel")==-SPEED-67 and read("pos[2]")==6475
        yaws.add(read("faceAngle[1]"))
        count+=1
        positions.setdefault(read("pos[0]"),(x,y))
    print("walk",held,count,len(yaws),len(positions),min(positions),max(positions))
    nearest = (float("inf"),)
    signs=Counter()
    history={}
    for px,(x,y) in positions.items():
        g.load_state(root)
        tick(g,(8,x,y),held)
        tick(g,MOVE,held)
        p=observe(g,s)
        assert (p["x"],p["y"],p["z"],p["speed"],p["yaw"])==(px,-4587.,6093.357421875,-SPEED-66,0)
        assert p["action"]=="decelerating" and p["first"] and p["request"]
        hist=[]
        for t in range(3609,3685):
            tick(g,CENTER,held)
            p=observe(g,s)
            hist.append(tuple(p[k] for k in KEYS))
            if p["action"]!="decelerating":
                if t<=3674: signs["break",t,p["action"]]+=1
                break
            assert "pair" not in p["events"]
            if t==3674:
                signs["3674",p["yaw"]]+=1
                if p["speed"]==SPEED:
                    nearest=min(nearest,(dist(p),px,x,y,p["x"],p["z"],p["yaw"]))
        history[px]=hist
    print("replays",held,signs,"nearest",nearest)
    return list(positions.values()),history


# Two supplied facings only in the optional assisted comparison.
TAIL = [(74,79),(70,83),(35,-102),(95,-53),(92,-57),(99,-43),(102,-32),(76,-78),
        (106,15),(106,-7),(53,95),(7,106),(12,106),(-29,103),(-29,103),(-54,93),
        (-68,85),(-64,88),(-89,62),(-95,53),(-99,43),(-101,36),(-77,77),(-69,84),
        (-69,84),(-73,81),(-69,84),(-73,81),(-77,77),(-73,81),(-80,73),(-81,73),
        (-87,65),(-83,70),(-92,57),(-90,61),(-83,69),(-80,73),(-100,41),(-51,-95),
        (-56,-93),(-51,-95),(-56,-93),(-51,-95),(-46,-98),(-81,-73)] + [(-106,-11)]*12


def prepared(movie,held):
    g,s=_driver()["S"]["start"](movie,held)
    pads=tuned()

    def advance(pad):
        tick(g,pad,held)
        assert not g.read("gPlayer1Controller.buttonPressed")&0x8000
        return observe(g,s)

    for t in range(3585,3634):
        advance(pads.get(t,CENTER))
    state=g.save_state()
    for first,yaw in [(3651,32155),(3654,-6768),(3652,-12387),(3634,-11076)]:
        g.load_state(state)
        prev=g.read('gMarioState.forwardVel')
        turns=[]
        late={}
        for t in range(3634,3675):
            if first==3634 and t>=3668:
                late[t]=g.save_state()
            p=advance(CENTER)
            if prev*p["speed"]<0:
                turns.append(p["wall"])
            if t in (3671,3674):
                print("supplied",held,first,t,p["wall"],p["x"],p["z"],p["speed"],p["yaw"])
            if t==first:
                g.write("gMarioState.faceAngle[1]",yaw)
            if first==3651 and t==3671:
                assert (p["wall"],p["yaw"],p["speed"])==(1041,-17751,-SPEED-3)
            prev=p["speed"]
        if first!=3634:
            continue
        assert turns==[1210,1056,1014,1200,1190,1042,1189]
        assert (p["x"],p["z"],p["speed"],p["yaw"])==(1903.3868408203125,-5795.2998046875,SPEED,-10420)
        cp=g.save_state()
        late[3675]=cp
        for start,branch in late.items():
            g.load_state(branch)
            ref=[advance(CENTER) for t in range(start,3679)]
            for family,label,trial in alternatives(CENTER):
                g.load_state(branch)
                for i,r in enumerate(ref):
                    q=advance(trial[i] if i<len(trial) else CENTER)
                    assert all(q[k]==r[k] for k in KEYS)
        print("no late motion change",held,len(late)*24)
        for second in (False,True):
            g.load_state(cp)
            if second:
                g.write("gMarioState.faceAngle[1]",-14322)
            events={}
            for t in range(3675,3852):
                pad=(0,*TAIL[t-3679]) if 3679<=t<=3736 else ((8192,0,0) if t==3737 else CENTER)
                tick(g,pad,held)
                if g.read("gCurrLevelNum")!=27 or g.read("gCurrentArea").is_null():
                    break
                assert not g.read("gPlayer1Controller.buttonPressed")&0x8000
                q=observe(g,s)
                if second and t==3680:
                    assert q["floor"]==1033 and "land" in q["action"]
                for tag in ("pair","box","child","pickup"):
                    if tag in q["events"]: events.setdefault(tag,t)
            print("assisted",held,second,events)
            expected={"pair":3678} if second else {}
            if second and held:
                expected.update(box=3739,child=3748,pickup=3851)
            assert events==expected


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--sweep",action="store_true",help="Also sweep all C-up sticks on row 13292")
    parser.add_argument("--angles",action="store_true",help="Run the separate assisted comparisons only")
    args=parser.parse_args()
    if args.angles:
        prepared(args.movie,True)
        prepared(args.movie,False)
        sys.exit(0)
    held=checks(args.movie,True)
    assert checks(args.movie,False)==held
    if args.sweep:
        choices,hist=play(args.movie,True)
        assert play(args.movie,False,choices)[1]==hist

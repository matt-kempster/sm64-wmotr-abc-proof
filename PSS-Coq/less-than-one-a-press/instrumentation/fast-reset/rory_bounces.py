"""JP bounce alternatives from two prepared Rory launches, with no later edits."""
import argparse
from collections import Counter
from pathlib import Path
import math
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from air_landing import air_sticks
from controller_transitions import alternatives
from movement1512 import observe
from rory_landing import prepare, steer, compact
from rory_short import S, start, advance, CENTER, LAUNCH

tick=S["tick"]


def setup(movie,held,short):
    g,s=S["start"](movie,held)
    root=g.save_state()
    if short:
        start(g,s,root,held,True)
        launch=LAUNCH
    else:
        prepare(g,s,root,0,0)
        for pad in ((0,-89,86),(0,-96,77),(0,-103,68),(0,-108,58)):
            p=advance(g,s,pad,held)
        assert p["action"]=="freefall land" and p["floor"]==1541
        launch=(0,-43,-115)
    p=advance(g,s,launch,held)
    print("launch",held,compact(p),flush=True)
    assert p["action"]=="butt slide air"
    return g,s,p["act"]


def aim(g,rel):
    return steer(g.read("gMarioState.faceAngle[1]")+rel,g.read("gMarioState.area.camera.yaw"))


def decision(g,s,act):
    if g.read("gMarioState.action")!=act:
        return "lost"
    if g.read("gMarioState.vel[1]")>0:
        p=observe(g,s)
        assert p["vy"]==37.5 and p["y"]==p["floorHeight"]
        return p
    return None


def survey(movie,short):
    g,s,act=setup(movie,True,short)
    base=g.save_state()
    counts=Counter()
    best={}
    first=range(11008,16641,128) if short else range(10880,18177,64)
    second=range(-6144,19457,1024) if short else range(-2048,21505,512)
    rails=Counter()
    after=Counter()
    sample={}
    roads=Counter()
    bestgap=(0,)
    menu=list(air_sticks())+[seq[0] for _,_,seq in alternatives(CENTER)]
    for early in first:
        g.load_state(base)
        for t in range(155,188):
            tick(g,aim(g,early),True)
            if t not in (177,181,184,187):
                continue
            pivot=g.save_state()
            for late in second:
                g.load_state(pivot)
                for u in range(t+1,195):
                    tick(g,aim(g,late),True)
                    if u<184:continue
                    p=decision(g,s,act)
                    if p:break
                else:
                    counts["none"]+=1
                    continue
                if p=="lost":
                    counts["lost"]+=1
                    continue
                f=p["floor"]
                counts[f]+=1
                row=(p["speed"],early,t,late,u,compact(p))
                if f not in best or row[0]>best[f][0]:best[f]=row
                if f in (1131,1133):
                    point=g.save_state()
                    for pad in menu:
                        g.load_state(point)
                        tick(g,pad,True)
                        action=g.read("gMarioState.action")
                        rails[f,hex(action)]+=1
                        if action==act:
                            for j in range(2,10):
                                tick(g,aim(g,16384),True)
                                action=g.read("gMarioState.action")
                                if action!=act:break
                            dest=s.get(g.read("gMarioState.floor"))
                            key=(j,hex(action),dest)
                            after[key]+=1
                            if key not in sample:sample[key]=(early,t,late,u,pad,compact(observe(g,s)))
                if f!=1417:continue
                assert p["speed"]<259 and -16384<=p["yaw"]<=-6500 if not short else p["speed"]<248
                point=g.save_state()
                for target in (-800,0,1100,2400):
                    for duration in (10,13,16,19):
                        g.load_state(point)
                        yaw=p['yaw']
                        for n in range(1,27):
                            rate=(target-yaw)/(512*max(1,duration+1-n))
                            off=round(math.asin(max(-1,min(1,rate)))*32768/math.pi)
                            tick(g,aim(g,off),True)
                            pos=g.read("gMarioState.pos")
                            gap=pos[1]-g.read("gMarioState.floorHeight")
                            yaw=g.read("gMarioState.faceAngle[1]")
                            if n==1:roads[s[g.read("gMarioState.floor")]]+=1
                            if g.read("gMarioState.action")!=act:
                                roads[hex(g.read("gMarioState.action"))]+=1
                                break
                            if gap>bestgap[0]:
                                bestgap=(gap,early,t,late,u,target,duration,n,compact(observe(g,s)))

            g.load_state(pivot)
    print("grid",short,counts,"fastest",best,flush=True)
    print("rail",rails,"road",roads,"best",bestgap,flush=True)
    print("follow",after,sample,flush=True)
    expected={1585:563,1417:33,1131:18,1133:153,"lost":3913} if short else {1585:4268,1417:70,"lost":17282}
    assert counts==expected and roads=={1585:counts[1417]*16}
    assert abs(bestgap[0]-(466.560059 if short else 472.986816))<.00001


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    movie=ap.parse_args().movie
    for short in (True,False):
        survey(movie,short)

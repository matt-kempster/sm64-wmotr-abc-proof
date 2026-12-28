"""Controller-only JP replay of both upper arch banks toward the 1510 descent.
Run arch_incoming from the corner-study folder with each input file and 768.
Redirect to the project build directory as arch_incoming_left.txt and
arch_incoming_right.txt. Then pass Kieran's fast44.m64 to this script.
"""
import csv
from collections import Counter, defaultdict
from itertools import groupby
from math import dist
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from arch_edge import charged, archpad, B, aim, tick, check_a, steer, step
from right_inside import hold, rightpad

BUILD = Path(__file__).resolve().parents[2]/"build"
AIR = 0x0300088e
GROUND = 0x00840452
TARGET = (1596.4561767578125,-2270.000244140625,-5740.78564453125)
LAND = (993.0001220703125,-2369.000244140625,-5614.00048828125)


def candidates(side):
    source = BUILD / ("arch_incoming_"+side+".txt")
    by = defaultdict(list)
    with source.open() as f:
        for line in f:
            r=line.split()
            plan=tuple(map(int,r[2:11]))
            if not plan[-1]:
                plan=(*plan[:6],0,0,0)
            by[r[0]].append((float(r[1]),plan))
    plans=set()
    for group in by.values():
        plans.update(p for score,p in sorted(group)[:40])
    return sorted(plans)


def replay(movie,side,writer):
    start,prefix=(charged,archpad) if side=="left" else (hold,rightpad)
    plans=candidates(side)
    now=plans[0][0]
    g,s=start(movie,True,now)
    counts=Counter()
    best={}
    def save(name,score):
        if name not in best or score<best[name][0]:
            best[name]=(score,row)
    for n,group in groupby(plans,lambda p:p[0]):
        while now<n:
            tick(g,prefix(now),True)
            check_a(g,True)
            now+=1
        cp=g.save_state()
        for plan in group:
            g.load_state(cp)
            _,x,y,r,t,b,rel,c,m=plan
            p=step(g,s,(B,x,y),True)
            assert p["act"]==AIR and p["vy"]==0
            counts["plans"]+=1
            for leg in range(1+bool(m)):
                launch=g.read("gMarioState.slideYaw")
                for age in range(1,66):
                    tick(g,aim(g,c if leg else r if age<=t else b),True)
                    check_a(g,True)
                    act=g.read("gMarioState.action")
                    if act not in (GROUND,AIR):
                        break
                    xyz=g.read("gMarioState.pos")
                    speed=g.read("gMarioState.forwardVel")
                    yaw=g.read("gMarioState.faceAngle[1]")
                    stored=g.read("gMarioState.slideYaw")
                    vy=g.read("gMarioState.vel[1]")
                    floor=s.get(g.read("gMarioState.floor"))
                    timer=g.read("gMarioState.actionTimer")
                    assert launch==stored
                    row=(side,*plan,leg,age,*xyz,speed,yaw,stored,vy,floor,timer)
                    if act==GROUND:
                        counts["land"]+=1
                        counts["on1510"]+=floor==1510
                        save("land",dist(xyz,LAND))
                        break
                    d=dist(xyz,TARGET)
                    counts["over1510"]+=floor==1510
                    counts["near"]+=d<300
                    save("air",d)
                    if leg: save("again",d)
                    if abs(xyz[1]-TARGET[1])<100: save("height",d)
                    if vy==-48: save("vy",d)
                    if speed>200: save("fast",d)
                if act!=GROUND or not m or leg:break
                pad=steer(stored+rel,g.read("gMarioState.area.camera.yaw"))
                p=step(g,s,pad,True)
                if p["act"]!=AIR or p["speed"]<=200:break
                counts["again"]+=1
            # End of each branch, restoring a checkpoint from the same run.
        g.load_state(cp)
    print(side,counts,flush=True)
    for key,(score,row) in sorted(best.items()):
        writer.writerow((key,score,*row))
        print(key,round(score,3),*row,flush=True)


if __name__=="__main__":
    with (BUILD/"arch_incoming_jp.csv").open("w",newline="") as out:
        writer=csv.writer(out)
        writer.writerow("metric distance side release stickX stickY first through second rel next modelRestart leg age X Y Z speed facing slideYaw vy floor timer".split())
        for side in ("left","right"):
            replay(Path(sys.argv[1]),side,writer)

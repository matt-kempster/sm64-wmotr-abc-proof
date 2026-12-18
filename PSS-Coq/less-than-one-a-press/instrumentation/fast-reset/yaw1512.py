"""JP controller search for the west turn at the rear wall after charging 982."""
import json
from collections import Counter
from pathlib import Path
from random import Random
from bisect import bisect_left
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from controller_starts import _driver, tick, CENTER, MOVE
from controller_observe import observe

def generate(movie,out):
    driver=_driver()["S"]
    g,floors=driver["start"](movie,True)
    read=lambda k:g.read("gMarioState."+k)
    lookup=runpy.run_path(str(HERE.parent/"rear-walk/walk.py"))
    wrap=lookup["wrap"]
    sticks=lookup["sticks"](g)
    keys=sorted(sticks)
    def turn(delta,buttons):
        a=wrap(read("faceAngle[1]")+delta-read("area.camera.yaw"))
        i=bisect_left(keys,a)
        return (buttons,*sticks[min((keys[i-1],keys[i%len(keys)]),key=lambda b:abs(wrap(a-b)))])
    fast=driver["paths"]()["fast44"]
    rng=Random(15121041)
    seen=set()
    counts=Counter()
    root=g.save_state()
    out.mkdir(exist_ok=True,parents=True)
    with (out/"starts").open("w") as rows, (out/"pads.jsonl").open("w") as pads:
        for n in range(2200):
            path=list(fast[:22])
            if n%4==1:
                path[:14]=[(0,rng.randrange(-75,-14),-120)]*14
            if n%4==2:
                path[14]=(0,rng.randrange(-88,0),-117)
            if n:
                path[16:19]=[(0,rng.randrange(-120,90),rng.randrange(-128,-42)) for _ in range(3)]
            g.load_state(root)
            for u in path:tick(g,u,True)
            if read("pos[2]")!=6475 or read("forwardVel")>-379:continue
            landed=g.save_state()
            for nw in (4,5,6,7):
                g.load_state(landed)
                walk=[]
                for j in range(nw-1):
                    d=-6000
                    if j==0 and nw>=6:d=rng.randrange(-1800,1201)
                    if j==1 and nw==7:d=rng.randrange(-2048,1)
                    u=turn(d,0)
                    tick(g,u,True)
                    walk.append(u)
                if read("action")!=lookup["WALK"]:continue
                cp=g.save_state()
                for k in range(7):
                    g.load_state(cp)
                    u=turn((-6000 if k==0 else 6000 if k==1 else rng.randrange(-2047,2048)),8)
                    tick(g,u,True)
                    tick(g,MOVE,True)
                    if read("action")!=driver["E"]["DECEL"] or read("forwardVel")>-365:continue
                    v=(*read("pos"),read("forwardVel"),read("faceAngle[1]"),floors[read("floor")])
                    if v in seen:continue
                    seen.add(v)
                    counts[nw]+=1
                    print(len(seen),*v,file=rows)
                    print(json.dumps(path+walk+[u,MOVE],separators=(',',':')),file=pads)
            if n%500==0: print(n,counts,flush=True)
    print("unique",len(seen),counts,flush=True)

def replay_inputs(fast):
    first=list(fast[:22])+[(0,-78,-124),(0,-81,-105),(0,-117,-126),
                          (0,-122,-109),(8,-123,-91),MOVE]
    close=[(0,-30,-120)]*14 + list(fast[14:16]) + [
        (0,19,-75),(0,-59,-73),(0,-1,-115),*fast[19:22],
        (0,-7,-128),(0,-82,-126),(0,-95,-120),(0,-106,-111),
        (0,-122,-106),(8,-121,-87),MOVE]
    return first,close


def verify(movie):
    driver=_driver()["S"]
    first,close=replay_inputs(driver["paths"]()["fast44"])
    g,floors=driver["start"](movie,True)
    root=g.save_state()
    for row,path,x,z,v in [
            (1,first,1830.745605,-4819.794922,312.383942),
            (9043,close,1828.855713,-4838.280762,310.614197)]:
        g.load_state(root)
        turns=[]
        for i in range(3585,3701):
            pad=path[i-3585] if i-3585<len(path) else CENTER
            prev=g.read("gMarioState.forwardVel")
            tick(g,pad,True)
            assert not g.read("gPlayer1Controller.buttonPressed") & 0x8000
            p=observe(g,floors)
            assert not {"pair","pickup"}.intersection(p["events"])
            if prev*p["speed"]<0 and i>=3584+len(path):
                turns.append(p["wall"])
            if i==3584+len(path)+66:
                print(row,i,p["x"],p["z"],p["speed"],p["yaw"],p["floor"],turns)
                assert turns==[1136,1009,1200,1193,1188]
                assert p["floor"]==1512 and p["yaw"]==-4196
                assert abs(p["x"]-x)<.001 and abs(p["z"]-z)<.001 and abs(p["speed"]-v)<.00001
                assert p["request"] and p["first"] and p["action"]=="decelerating"


if __name__=="__main__":
    movie=Path(sys.argv[1])
    verify(movie)
    if len(sys.argv)>2:
        generate(movie,Path(sys.argv[2]))

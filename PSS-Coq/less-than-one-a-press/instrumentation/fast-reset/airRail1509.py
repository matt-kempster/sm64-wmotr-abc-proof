"""Carry the faster rail bypass over the 1509 reference while steerable."""
from collections import Counter
import math
import random
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from carry544 import AIR, LINE, aim, prefix, show, step, tick
from controller_observe import observe
from controller_transitions import alternatives
from air_landing import air_sticks
from controller_starts import CENTER,B

def line(movie,held):
    g,s=prefix(movie,held,-18,-6)
    for pad in LINE:
        q=step(g,s,pad,held)
        assert q["action"]==AIR and 894 not in q["pushes"]
    return g,s

def distance(p):
    return math.hypot(p["x"]-1221.5218505859375,p["z"]+5667.02587890625)

def search(movie):
    rng=random.Random(1040)
    g,s=line(movie,True)
    root=g.save_state()
    for delay in (24,25,26):
        controls=[8192]*5+[0]*(delay-5)
        best=None
        for trial in range(950):
            test=controls[:]
            if trial:
                i=rng.randrange(delay)
                delta=rng.choice((-1,1))*rng.choice((64,128,256,512,1024,2048,4096,8192,16384))
                for k in range(i,min(i+rng.randint(1,6),delay)):
                    test[k]+=delta
            g.load_state(root)
            pads=[]
            for a in test:
                pad=aim(g,a)
                tick(g,pad,True)
                pads.append(pad)
            q=observe(g,s)
            if q["action"]!=AIR or q["speed"]<110 or q["floor"]!=1509:
                continue
            if best is None or distance(q)<best[0]:
                controls=test
                best=distance(q),pads,show(q)
        print("target",delay,best,flush=True)
        if best:
            verify(movie,best)

def verify(movie,best):
    menu=[seq for _,_,seq in alternatives(CENTER)]
    menu+=[[(b,x,y)] for b in (0,B) for _,x,y in air_sticks()]
    for held in (True,False):
        g,s=line(movie,held)
        tags=Counter()
        for n,pad in enumerate(best[1],525):
            q=step(g,s,pad,held)
            assert 894 not in q["pushes"]
            if q["vy"]>0 or q["action"]!=AIR or n>=545:
                print("path",held,n,show(q))
        assert show(q)==best[-1]
        root=g.save_state()
        print("height",held,n,q["floorHeight"],q["y"]-q["floorHeight"])
        if len(best[1])==26:
            for off in (-16384,0,16384):
                g.load_state(root)
                for j in range(551,567):
                    r=step(g,s,aim(g,off),held)
                    print("steer",held,off,j,show(r))
                    if r["action"]!=AIR:
                        break
        turns=[]
        for cmd in menu:
            g.load_state(root)
            seen=set()
            for i in range(16):
                r=step(g,s,cmd[i] if i<len(cmd) else CENTER,held)
                if not r:
                    break
                if i==0:
                    tags["next "+r["action"]]+=1
                    if r["action"]==AIR:
                        turns.append((r["yaw"],r["speed"]))
                seen.update(set(r["events"])&{"pair","box","child","pickup"})
                if r["action"]=="ground pound":
                    seen.add("pound")
            tags.update(seen)
        print("next",held,tags,min(turns,default=None),max(turns,default=None),flush=True)

if __name__=="__main__":
    search(Path(sys.argv[1]))

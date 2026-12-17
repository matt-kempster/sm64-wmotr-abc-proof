"""Controller continuations after the 1176 recovery in target-falls.py."""
import argparse
from collections import Counter
from itertools import product
from math import hypot
from pathlib import Path
import runpy

STUDY = runpy.run_path(str(Path(__file__).with_name("target-falls.py")))
S, N = STUDY["S"], STUDY["N"]
RAILS = (1176, 1165, 1175, 1177)


def check(movie,held):
    g, floors = S["start"](movie,held)
    r = lambda k:g.read("gMarioState."+k)
    tick = lambda p=N:S["tick"](g,p,held)
    row,name,t,x,y,u,v,last,k,speed,yaw = next(c for c in STUDY["CASES"] if c[0]==32418)
    path = S["paths"]()[name][:]
    path[t-3585] = (path[t-3585][0],x,y)
    path[-2] = (8,u,v)
    for n in range(3585,k+1):
        tick(path[n-3585] if n-3585<len(path) else N)
    assert r("action")==S["E"]["AIR"] and abs(r("forwardVel")-speed)<1e-6
    tick((0x2000,0,0))
    for n in range(k+2,3716):
        tick()
    start = g.save_state()
    traces = []
    normals = {}
    for buttons,when in [(0,3717)]+list(product((8,0x2000,0x2008,0x4000,0x4008),(3716,3717))):
        for x,y in product((-120,0,120),repeat=2):
            g.load_state(start)
            tick((buttons if when==3716 else 0,0,0))
            assert r("action")==0x0080023C and floors[r("floor")]==1176
            assert r("forwardVel")==0 and r("area.terrainType")&7==6
            phase = []
            for n in range(3717,3957):
                tick((buttons if n==when else 0,x,y))
                floor = floors[r("floor")]
                action = r("action")
                if floor not in RAILS:
                    break
                assert action==0x00840452
                assert r("floor.type")==0
                normal = tuple(r("floor.normal."+axis) for axis in "xyz")
                assert normal==normals.setdefault(floor,normal)
                phase.append((floor,abs(r("forwardVel"))))
            assert floor not in RAILS
            assert abs(r("forwardVel"))<18
            assert [f for f,_ in phase[:4]]==[1176]*3+[1165]
            traces.append((buttons,when,x,y,n,floor,max(s for f,s in phase),
                           action,r("forwardVel"),tuple(phase)))
    for face,(x,y,z) in sorted(normals.items()):
        gain = 5.3*hypot(x,z)
        assert y<0.9998477 and gain<0.4
        print("face",face,x,y,z,"slope",gain,"best braking delta",gain-0.4)
    print("held",held,len(traces),"exits",Counter(t[5] for t in traces),
          "range",min(t[4] for t in traces),max(t[4] for t in traces),
          "best rail",max(traces,key=lambda t:t[6])[:9])
    return traces


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    movie = ap.parse_args().movie
    inherited = check(movie,True)
    released = check(movie,False)
    assert inherited==released
    print("All paired results matched.")

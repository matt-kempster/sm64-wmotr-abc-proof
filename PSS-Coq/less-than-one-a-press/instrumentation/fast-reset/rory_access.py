"""Controller-only comparisons on 1541 by Rory Coughlan's corner."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from drop_checks import fields, plan
from turn_before_drop import CENTER, UP, _driver, advance, EVENTS
from controller_transitions import alternatives, WIDTH, MOTION


def cases():
    routes = _driver()["S"]["paths"]()
    # The archived air-1044 row, stick edit, C-up stick, and measured road sample.
    for row,name,when,x,y,u,v,t in (
            (2942,"via1139",3602,-39,-21,-86,-46,3689),
            (25077,"quick",3607,-97,103,-97,103,3687),
            (34698,"fork",3602,-122,-38,13,-47,3689),
            (24777,"fast44",3626,-27,-72,-27,-72,3707)):
        pads=dict(enumerate(routes[name],3585))
        pads[when]=(pads[when][0],x,y)
        pads[max(pads)-1]=(UP,u,v)
        yield str(row),max(pads)-1,pads,t
    pads=dict(enumerate(routes["fast44"],3585))
    pads[3604]=(1,*pads[3604][1:])
    pads[3626]=(UP,-47,-116)
    yield "camera",3626,pads,3707
    walk,pads=plan(dict(template="near44",length=41,changes={3603:(0,-33,115)},final=(-62,-112)))
    yield "near",walk,pads,3720


def pairs(p):
    return sum(a==894 and b==1050 for a,b in zip(p["pushes"],p["pushes"][1:]))


def compact(p):
    return p["action"],*fields(p),p["pushes"],p["request"],p["first"]


EXPECTED={
    # (floor, speed, facing, number of ordered pushes)
    "2942": (1541,296.838257,-4196,0),
    "25077":(1541,303.783966,7978,0),
    "34698":(1541,-300.821655,24790,0),
    "24777":(1653,281.883850,-8863,1),
    "camera":(1541,281.883850,-8901,1),
    "near":(1541,-260.864563,22369,1),
}


def summarize(file):
    """Summarize the projection stream written by rory_access.cpp."""
    fast=Counter()
    contact=Counter()
    best={}
    with file.open() as rows:
        for line in rows:
            v=line.split()
            w=int(v[3])
            x,z,s=float(v[4]),float(v[6]),float(v[7])
            floor=int(v[9])
            road=w>=0 and floor in (1220,1541)
            def rank(group,cost):
                if group not in best or cost<best[group][0]:
                    best[group]=(cost,line.strip())
            d=hypot(x-1479.9991,z+2786.1646)
            if road and abs(s)>=295.79998779296875:
                fast[int(v[11])]+=1
                rank("fast road, pin XZ",d)
                rank("fast road, save XZ",hypot(x-1998.169677734375,z+2315.4619140625))
                rank("fast road, largest magnitude",-abs(s))
            if v[13:16]!=["0","0","0"]:
                contact[w>=0,floor,tuple(v[13:16])]+=1
                rank("grounded contact" if w>=0 else "contact on drop",-abs(s))
                rank("contact, pin XZ",d)
    print("fast road",fast,"contacts",contact)
    for k,v in sorted(best.items()):
        print(k,*v)


def test(movie,held,menu):
    g,s=_driver()["S"]["start"](movie,held)
    base=g.save_state()
    results=[]
    for name,walk,pads,t in cases():
        print("case",held,name,flush=True)
        g.load_state(base)
        turns=[]
        checkpoints={}
        rows={}
        for n in range(3585,t+9):
            if n in (walk,walk+1,t-2,t-1,t,t+1):
                checkpoints[n]=g.save_state()
            p=advance(g,s,pads.get(n,CENTER),held)
            assert p and not EVENTS.intersection(p["events"])
            if n>walk and p["speed"]*rows[n-1]["speed"]<0:
                turns.append(p["wall"])
            rows[n]=p
            if t-1<=n<=t+2:
                print(n,compact(p),flush=True)
                results.append(compact(p))
        floor,speed,yaw,num=EXPECTED[name]
        p=rows[t]
        assert (p["floor"],p["yaw"],pairs(p))==(floor,yaw,num)
        assert abs(p["speed"]-speed)<.00001
        if name in ("camera","near"):
            assert p["action"]=="decelerating" and rows[t+1]["action"]=="freefall"
            assert p["first"] and p["request"]
        print("turns",turns,flush=True)
        if not menu:continue
        for k,cp in checkpoints.items():
            counts=Counter()
            for _,_,seq in alternatives(pads.get(k,CENTER)):
                g.load_state(cp)
                tags=set()
                for n in range(k,k+8):
                    u=seq[n-k] if n-k<len(seq) else pads.get(n,CENTER)
                    q=advance(g,s,u,held)
                    assert q
                    if any(q[f]!=rows[n][f] for f in MOTION):tags.add("motion")
                    if pairs(q):tags.add("corner")
                    if pairs(q)>1:tags.add("repeat")
                    if pairs(q) and q["action"]=="braking":tags.add("braking contact")
                    if q["action"]=="braking":tags.add("brake")
                    tags.update(EVENTS.intersection(q["events"]))
                counts.update(tags)
                counts["tests"]+=1
            assert counts["tests"]==WIDTH
            print("menu",name,k,dict(counts),flush=True)
    return results


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--menu",action="store_true")
    ap.add_argument("--summary",type=Path)
    a=ap.parse_args()
    if a.summary:summarize(a.summary)
    held=test(a.movie,True,a.menu)
    released=test(a.movie,False,a.menu)
    assert held==released
    print("Both histories matched.")

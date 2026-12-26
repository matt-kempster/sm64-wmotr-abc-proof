"""JP Wafel sensitivity test, starting on a supplied point at the corner.
No normal-entry path to either signed velocity has been found. See rory-origin.md.
"""
import argparse
from collections import Counter
from itertools import product
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_transitions import alternatives
from rory_landing import S, advance, compact, initial, steer

CENTER = (0,0,0)
LAUNCH = (0,-119,-25)
TARGET = (15360,183,12288)


def start(g,s,root,held,positive):
    # The state is supplied here only. Deceleration is already locked.
    speed,yaw = (290,-24400) if positive else (-290,8368)
    initial(g,root,s,(1507.676514,-1940.01123,-2760,speed,yaw))
    g.write("gMarioState.action",0x0400044a)
    g.write("gMarioState.vel[1]",0)
    p=advance(g,s,(8,0,0),held)
    print("drop",held,compact(p))
    assert p["action"]=="freefall" and p["pushes"]==[894,894]
    assert p["speed"]==(289 if positive else -289)
    p=advance(g,s,(0,106,62),held)
    print("catch",compact(p))
    assert (p["action"],p["floor"],p["pushes"])==("freefall land",1541,[893,1050])
    return g.save_state()


def turn(g,t,early,switch,late):
    yaw=g.read("gMarioState.faceAngle[1]")
    off=early if t<=switch else late
    if t>193:
        rate=(1100-yaw)/(512*max(1,211-t))
        off=round(math.asin(max(-1,min(1,rate)))*32768/math.pi)
    return steer(yaw+off,g.read("gMarioState.area.camera.yaw"))


def run(g,s,cp,held,params,verbose=False,checks=None):
    g.load_state(cp)
    peak=0
    bounced=False
    bounce_time=None
    for t in range(154,229 if verbose else 216):
        pad=LAUNCH if t==154 else turn(g,t,*params) if t<216 else (0x2000,0,0) if t==220 else CENTER
        p=advance(g,s,pad,held)
        gap=p["y"]-p["floorHeight"]
        if verbose and t in (154,193,209,211,220,228):
            print(t,pad,compact(p),gap,p["events"])
        if p["vy"]==37.5 and gap==0:
            bounce_time=t
            bounced=True
            base=p
            last=0
        if bounced and base["floor"]==1585 and t>bounce_time and checks is not None:
            n=t-bounce_time
            if p["floor"]==1585 and n==last+1:
                last=n
                dz=p["z"]-base["z"]
                dy=p["y"]-base["y"]
                # Project both real X,Z pairs onto the unrounded plane.
                for q in (base,p):
                    assert -1778<=q["z"]<=3047
                    assert 0<=4825*(q["x"]+6869)<=1024*(q["z"]+1778)
                assert dz<=245*n+.08*n*(n+1) and dy<=37.5*n-2*n*(n-1)
                assert gap<=dy+456*dz/4825+2 and gap<497
        if not verbose and p["action"]!="butt slide air":
            return (t,p["action"]),peak
        if verbose and held:
            if t==154:assert p["action"]=="butt slide air" and abs(p["speed"]-286.418823)<.00001
            if t==193:assert bounced
            if t==220:assert p["action"]=="butt slide air"
            assert not {"box","child","pickup"}.intersection(p["events"])
        if bounced and t>bounce_time:
            peak=max(peak,gap)
    if checks is not None:
        assert bounced
        checks.append((base["speed"],last,bounce_time,base["floor"],peak))
    return ("still in air",215),peak


def main(movie,sweep):
    for held in (True,False):
        g,s=S["start"](movie,held)
        root=g.save_state()
        for positive in (False,True):
            cp=start(g,s,root,held,positive)
            p=advance(g,s,LAUNCH,held)
            print("slide",positive,compact(p))
            assert p["action"]==("butt slide air" if positive else "stomach slide")
            options=Counter()
            for _,_,seq in alternatives(CENTER):
                g.load_state(cp)
                p=advance(g,s,seq[0],held)
                options[p["action"]]+=1
            print("first input of 30 branches",options)
        g.load_state(cp)
        p=advance(g,s,(0,0,-120),held)
        assert p["action"]=="butt slide air" and p["pushes"]==[894,1050,894,894]
        print("four pushes",compact(p))
        _,best=run(g,s,cp,held,TARGET,True)
        if held:
            assert abs(best-474.876709)<.00001
        if held and sweep:
            results=Counter()
            checks=[]
            hi=0
            for args in product(range(12288,16385,256),(181,183,185,187),(0,4096,6144,8192,10240,12288)):
                status,peak=run(g,s,cp,held,args,checks=checks)
                results[status]+=1
                if peak>hi:
                    hi=peak
                    bestargs=args
            groups=Counter((n,t,f) for speed,n,t,f,gap in checks)
            other=max(gap for _,_,_,f,gap in checks if f!=1585)
            print("bounces",len(checks),max(checks),groups,other)
            assert groups=={(18,193,1585):47,(19,193,1585):7,(0,192,1417):5}
            assert max(checks)[0]<247 and abs(other-464.866455)<.00001
            print("sweep",results,hi,bestargs)
            assert sum(results.values())==408 and results[("still in air",215)]==59
            assert bestargs==TARGET and hi==best


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("opening",type=Path)
    ap.add_argument("--sweep",action="store_true")
    args=ap.parse_args()
    main(args.opening,args.sweep)

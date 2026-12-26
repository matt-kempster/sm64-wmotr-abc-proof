"""Controller branches before the upper rollout on Kieran's normal 982 approach."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import B, CENTER, UP, Z, _driver, tick
from movement1512 import advance
from controller_transitions import alternatives
from air_landing import air_sticks

S = _driver()["S"]
E, A = S["E"], S["A"]


def run(movie,held,quick):
    g=E["STAGE"]["enter_slide"](held)
    floors={g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
              for i in range(1126)}
    inputs={n:(b & ~A,x,y) for n,(b,x,y) in E["inputs"](E["pads"](movie)[:503],held)}
    cp={}
    for n in range(min(inputs),503):
        if n>=463:cp[n]=g.save_state()
        tick(g,inputs[n],held)
    g.load_state(cp[480])
    for n in range(480,549):
        if n>=543:cp[n]=g.save_state()
        pad=(B if n==480 else 0,-86,60) if n<=501 else (
            (0,-110,127) if n==502 else (UP,0,0) if n==503 else CENTER)
        p=advance(g,floors,pad,held)
        if n in (480,501,502,503,545,546,547,548):
            print("contact",held,n,p["action"],p["floor"],p["speed"],p["yaw"],
                  p["x"],p["y"],p["z"],p["vx"],p["vz"],p["pushes"],flush=True)
        if n==546:
            assert p["action"]=="braking" and p["floor"]==1541 and p["yaw"]==-31412
            assert p["pushes"]==[894,1050] and abs(p["speed"]-71.4001)<.0001
        if n==547:
            assert p["action"]=="braking" and p["floor"]==1584 and 894 not in p["pushes"]
    # Compare a release from the low-speed approach with the high-speed clip.
    menu=[seq for _,_,seq in alternatives(CENTER)]
    first_b=len(menu)
    menu+=[[(B,x,y)] for _,x,y in air_sticks()]+[[(B,-117,-49)]]
    assert (first_b, len(menu)) == (30,96)
    for start in range(543,549):
        counts=Counter()
        direct=Counter()
        launch=[]
        for i,seq in enumerate(menu):
            g.load_state(cp[start])
            pairs=0
            for j in range(12):
                p=advance(g,floors,seq[j] if j<len(seq) else CENTER,held)
                walls=p["pushes"]
                pairs+=sum(a==894 and b==1050 for a,b in zip(walls,walls[1:]))
                if j==0 and i>=first_b:
                    direct[p["action"]]+=1
                    if p["action"]=="butt slide air":
                        launch.append((p["speed"],seq[0],p["x"],p["y"],p["z"],p["yaw"],p["pushes"]))
                if i==len(menu)-1 and start==547 and j<2:
                    print("release",held,j,p["action"],p["speed"],p["floor"],walls)
                if p["action"]=="butt slide air":counts["air slide updates"]+=1
            counts["paths"]+=1
            counts["repeated"]+=pairs>1
        assert counts["repeated"]==0
        assert len(launch)==(12 if start==546 else 0)
        print("branch",held,start,counts,direct,flush=True)
        if launch:
            best=max(launch)
            print("fastest",held,start,best)
            g.load_state(cp[start])
            for t in range(40):
                p=advance(g,floors,best[1] if t==0 else CENTER,held)
                if p is None:break
                if t and p["action"]!="butt slide air":
                    print("next",held,start+t,p["action"],p["floor"],p["speed"])
                    break
    if quick:return
    stats=Counter()
    near={}
    samples={}
    def trace(label,start,path,state,end=555,branch=False):
        g.load_state(state)
        tags=set()
        seq=[]
        last=None
        pending=[]
        for n in range(start,end+1):
            pad=path(n)
            p=advance(g,floors,pad,held)
            if not p:break
            a=p["action"]
            f=p["floor"]
            d=hypot(p["x"]-1479.999,p["z"]+2786.165)
            row=(n,a,f,p["yaw"],*(round(p[k],4) for k in ("speed","x","y","z")),p["pushes"])
            if (a,f)!=last or p["pushes"] or d<60:
                seq.append(row)
            if branch and f in (1230,1231) and a not in ("dive slide","forward rollout") and (a,f)!=last:
                if len(pending)<2:
                    pending.append((n,g.save_state(),a))
            last=(a,f)
            if a=="braking":
                tags.add("braking")
                if f==1541:tags.add("brake1541")
            if f==1541 and "air" not in p["events"]:
                tags.add("1541")
            if 894 in p["pushes"] and 1050 in p["pushes"]:
                tags.add("pair")
            if d<near.get(a,(1e6,))[0]:
                near[a]=d,label,row
            if p["z"]<-3270:break
        stats["trials"]+=1
        stats.update(tags)
        for t in sorted(tags):
            if t not in samples:
                samples[t]=label
                print("first",held,t,label,seq,flush=True)
        return pending
    for t in range(494,503):
        for x in range(-120,41,8):
            trace(("without B",t,x),t,lambda n:(0,x,127),cp[t])
    print("without B",held,stats,near,flush=True)
    for t in range(463,503):
        for x in (-24,0):
            pending=trace(("roll",t,x),t,lambda n:(B if n==t else 0,x,127),cp[t],branch=True)
            for u,state,act in pending:
                for delay in (0,2,3):
                    for flags in (UP,UP|Z):
                        def cmd(n):
                            if n==u+1+delay:return flags,0,0
                            return CENTER
                        trace(("landing",t,x,u,act,delay,flags),u+1,cmd,state)
    print("roll",held,stats,near,flush=True)
    for t in range(496,503):
        for flags in (UP,UP|Z):
            for x in (-35,0):
                trace(("no roll",t,flags,x),t,lambda n:(flags,x,-104 if x else 0) if n==t else CENTER,cp[t])
    print("final",held,stats,near,flush=True)
    g.load_state(cp[480])
    for n in range(480,502):
        tick(g,(B if n==480 else 0,-24,127),held)
    checkpoint=g.save_state()
    near.clear()
    stats.clear()
    for x in range(-65,-10):
        trace(("walk",x),502,lambda n:(0,x,127) if n==502 else (UP,0,0) if n==503 else CENTER,checkpoint)
    print("steer",held,stats,near.get("braking"),flush=True)
    near.clear()
    stats.clear()
    for x in range(-128,-69,2):
        for y in (0,60,120):
            def steer(n):
                if n<=501:return B if n==480 else 0,x,y
                if n==502:return (0,-110,127)
                if n==503:return (UP,0,0)
                return CENTER
            trace(("air",x,y),480,steer,cp[480])
    print("air steer",held,stats,near.get("braking"),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--quick",action="store_true")
    args=ap.parse_args()
    for held in (True,False):run(args.movie,held,args.quick)

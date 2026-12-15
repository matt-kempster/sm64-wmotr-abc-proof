"""Try to carry speed from the controller-only arrival above 1033."""
from collections import Counter
from pathlib import Path
import argparse
import math
import random
import runpy

HERE=Path(__file__).resolve().parent
R=runpy.run_path(str(HERE/"return.py"))
S=runpy.run_path(str(HERE/"starts.py"))
T=runpy.run_path(str(HERE.parent/"rail-1023/verify.py"))


def check(movie):
    g,floors=S["start"](movie,True)
    def read(field):
        return g.read("gMarioState."+field)
    def tick(pad=S["N"]):
        S["tick"](g,pad)
    pool=[f"gObjectPool[{i}]" for i in range(240)]
    box,=[p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
          and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    pads=S["ENTRY"]["controls"](HERE.parent/"into-1042/inputs.csv",3585)["fast42"]
    n,a,b,c,p,s,_,_=R["ROUTES"]["corner"]
    pads[17:19]=[(0,*a),(0,*b)]
    pads[41]=(8,*c)
    for i in range(3585,n+1):
        tick(pads[i-3585] if i<3585+len(pads) else S["N"])
    assert read("pos")==p and read("forwardVel")==s
    at_air=g.save_state()
    for j in range(1,17):
        tick((R["Z"] if j==1 else 0,0,0))
    assert read("action")==T["POUND_LAND"] and floors[read("floor")]==1033
    assert read("slideVelX")==read("slideVelZ")==read("forwardVel")==0
    at_rail=g.save_state()
    center=[-6385.,g.read(box+".oPosY"),5770.]
    assert center==[-6385.,-4200.,5770.]
    for air in (False,True):
        ends=Counter()
        on_top=[]
        scores={}
        def best(name,value):
            if name not in scores or scores[name][0]<value:
                scores[name]=(value,k,t,floors.get(read('floor'),-1))
        for k,plan in enumerate(T["plans"](random.Random(1023))):
            g.load_state(at_air if air else at_rail)
            exited=False
            for t in range(1,261):
                dy=plan[t-1] if t<=len(plan) else None
                x=y=0
                if dy is not None:
                    direction=read("faceAngle[1]") if read("action")&0x800 else read("slideYaw")
                    angle=math.tau*(direction+dy-read("area.camera.yaw"))/65536
                    x,y=round(110*math.sin(angle)),round(-110*math.cos(angle))
                tick((0,x,y))
                assert g.read(box+".oAction")==2
                f=floors.get(read("floor"),-1)
                v=abs(read("forwardVel"))
                if (read("action")&0x800)==0 and f in T["RAIL"]:
                    on_top.append((k,t))
                if not air and not exited:
                    if t==1:
                        assert read("action")==T["BUTT"] and f==1033
                    if f not in T["RAIL"] or read("action")!=T["BUTT"]:
                        ends[f]+=1
                        best("exit speed",v)
                        best("exit time",t)
                        exited=True
                    else:
                        best("on rail",v)
                if air and t==1:
                    assert [q["surface"]+683 for q in S["ENTRY"]["pushes"](g)]==[903]
                    best("speed after 903",v)
                d=math.dist(read("pos"),center)
                best("minus closest 3D", -d)
                if read("action")&0x800:
                    best("minus closest airborne", -d)
                if air and k==207 and t in (30,40,140,216):
                    print("plan 207",t,read("pos"),read("forwardVel"),f)
                if read("pos[1]") < -6500:
                    break
        assert k==292
        if air:
            assert not on_top and 272.75<scores["speed after 903"][0]<272.76
            assert scores["minus closest 3D"][1:]==(207,216,1786)
        else:
            assert sum(ends.values())==293 and scores["exit time"][0]==27
            assert 52.841<scores["exit speed"][0]<52.842
        print("air" if air else "pound",k+1,"trials",len(set(i for i,t in on_top)),"on top",ends,scores)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    check(ap.parse_args().movie)

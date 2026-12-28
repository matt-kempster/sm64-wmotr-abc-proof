"""JP search from both right pillar releases. Inputs only after PSS entry."""
from pathlib import Path
import sys
import math
import random
import csv
from collections import Counter

sys.path.insert(0,str(Path(__file__).resolve().parent))
from right_ground import hold,crossing,pad,branch
from rory_arch import tick,check_a

BUILD = Path(__file__).resolve().parents[2]/"build"
GROUND = 0x00840452
def wrap(a):
    return (a+32768)%65536-32768

def test(movie,n,steps):
    g,s=hold(movie,True,n,fast=True)
    prefix,last=crossing(g,s,n,True)
    first=n+len(prefix)
    cp=g.save_state()
    goals=['dist','speed','turn','heading','balanced','aim','facing']
    best={}
    hits=0
    plans=set()
    rng=random.Random(1510740)
    for trial in range(steps):
        if trial < 257:
            plan=[trial*256-32768]*55
        elif trial<500 or trial%6==0:
            r=rng.randint(-24576,24576)
            t=rng.randint(4,40)
            b=rng.randint(-24576,24576)
            plan=[r]*t+[b]*(55-t)
        elif best:
            key=rng.choice(list(best))
            plan=best[key][1].copy()
            i=rng.randrange(len(plan))
            change=rng.choice((32,64,128,256,512,1024,2048,4096,8192,16384))*rng.choice((-1,1))
            for j in range(i,min(i+rng.randint(1,10),len(plan))):
                plan[j]=wrap(plan[j]+change)
            plan.extend([plan[-1]]*(55-len(plan)))
        else:continue
        if tuple(plan) in plans:
            continue
        plans.add(tuple(plan))
        g.load_state(cp)
        anyhit=False
        for j,rel in enumerate(plan):
            tick(g,pad(g,rel),True)
            check_a(g,True)
            if g.read("gMarioState.action")!=GROUND:break
            if s.get(g.read("gMarioState.floor"))!=1510:continue
            anyhit=True
            x,y,z=g.read("gMarioState.pos")
            vx,vy,vz=g.read("gMarioState.vel")
            v=g.read("gMarioState.forwardVel")
            yaw=g.read("gMarioState.faceAngle[1]")
            stored=g.read("gMarioState.slideYaw")
            err=abs(wrap(stored+14216))
            face=abs(wrap(yaw+14216))
            distance=math.hypot(x-993.0001220703125,z+5614.00048828125)
            point=(first+j,x,y,z,v,yaw,stored,vx,vz,distance,err,face)
            for key,score in zip(goals,(distance,-v,err,face,distance+.012*err+.005*face-v,err+face,distance+.02*err)):
                if key not in best or score < best[key][0]:
                    best[key]=(score,plan[:j+1],point)
        hits+=anyhit
        if trial in (256,499,999,1999,2999):
            print(n,trial,len(plans),hits,[(k,round(v[0],3)) for k,v in best.items()],flush=True)
    print("totals",n,len(plans),hits,flush=True)
    with (BUILD/f"ground_arch{n}.txt").open("w") as f:
        for k,(_,plan,p) in best.items():
            print(k,p,flush=True)
            print(k,*plan,file=f)
    return best

if __name__=="__main__":
    test(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))

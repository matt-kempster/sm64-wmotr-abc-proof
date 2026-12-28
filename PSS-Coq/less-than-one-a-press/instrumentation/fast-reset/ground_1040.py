"""Find a JP landing directly on 1510 from Kieran's opening and the rail crossing.

The higher branch touches 1040 and generally flies over 1510. Retain
continuous airborne butt slide until the first landing instead.
"""
from collections import Counter
import math
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from airRail1509 import line, tick, aim, step
from rory_arch import check_a

AIR=0x0300088e
GROUND=0x00840452
def search(movie,count):
    g,s=line(movie,True)
    root=g.save_state()
    rng=random.Random(1510)
    pool=[]
    seen=set()
    best={}
    floors=Counter()
    base=[8192]*5+[0]*23
    for it in range(count):
        if it<65:
            plan=[it*256]*5+[0]*23
        else:
            plan=list(rng.choice(pool)[1]) if pool and rng.random()<.92 else base[:]
            j=rng.randrange(25)
            v=rng.choice((1,-1))*rng.choice((128,256,512,1024,2048,4096,8192,16384))
            for k in range(j,min(j+rng.randrange(1,10),28)):
                plan[k]+=v
        if tuple(plan) in seen:continue
        seen.add(tuple(plan))
        g.load_state(root)
        read=lambda k:g.read("gMarioState."+k)
        for j,a in enumerate(plan,1):
            tick(g,aim(g,a),True)
            check_a(g,True)
            if read("action")!=AIR:break
        if read("action")!=GROUND:continue
        f=s.get(read("floor"))
        floors[f]+=1
        x,y,z=read("pos")
        v=read("forwardVel")
        yaw=read("faceAngle[1]")
        d=math.hypot(x-993.0001220703125,z+5614.00048828125)
        dy=abs((yaw+14216+32768)%65536-32768)
        penalty=0 if f==1510 else 1000
        score=penalty+d+.002*dy
        if it%3==1:
            score=penalty+120-v+.001*d
        if it%3==2:
            score=penalty+dy/100+.002*d
        pool=sorted(pool+[(score,tuple(plan))])[:35]
        if f!=1510:continue
        for name,value in (("d",d),("f",dy),("s",-v)):
            if name not in best or value<best[name][0]:
                best[name]=(value,j+524,(x,y,z,v,yaw,read("slideYaw")),plan[:j])
    print("unique",len(seen),"ground",floors)
    for name,rec in best.items():print(name,rec)

FAST = [7936]*5+[0]*10+[128]*3+[640,0,2048,11776,12288,12288,1792]

def road(movie,held=True):
    g,s=line(movie,held)
    for i,a in enumerate(FAST,525):
        p=step(g,s,aim(g,a),held)
        assert p["act"]==(AIR if i<549 else GROUND)
    assert i==549 and p["floor"]==1510 and p["speed"]==117.4017105102539
    print("road",held,i,*[p[k] for k in ("floor","x","y","z","speed","yaw")],
          g.read("gMarioState.slideYaw"),flush=True)
    return g,s

if __name__=="__main__":
    if len(sys.argv)>2:
        search(Path(sys.argv[1]),int(sys.argv[2]))
    else:
        for held in (True,False):
            road(Path(sys.argv[1]),held)

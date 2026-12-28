"""Optimize a first ground movement near T11 using only inherited-A controls."""
from collections import Counter
from pathlib import Path
import random, sys, math, json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ground_1040 import line, aim, tick, check_a, FAST, GROUND, AIR
from relaunch_local import same_query
from rory_landing import steer

def search(movie, count, out):
    g,s=line(movie,True)
    root=g.save_state()
    rng=random.Random(9031510)
    get=lambda k:g.read("gMarioState."+k)
    def move(p):
        tick(g,p,True)
        check_a(g,True)
        return get("action")
    pools=[[] for _ in range(6)]
    best={}
    seen=set()
    totals=Counter()
    floors=Counter()
    def keep(key,score,record):
        if key not in best or score<best[key][0]:
            best[key]=(score,record)
    for i in range(count):
        which=i%len(pools)
        plan=tuple(FAST)+(0,)*15
        if i<128:
            plan=(i*256-8192,)*5+(0,)*35
        elif pools[which] and rng.random()<.93:
            plan=rng.choice(pools[which])[1]
        if i>=128:
            plan=list(plan)
            for j in range(rng.randint(1,3)):
                a=rng.randrange(25)
                delta=rng.choice([-1,1])*rng.choice((64,128,256,512,1024,2048,4096,8192,16384))
                for k in range(a,min(40,a+rng.randint(1,14))):
                    plan[k]=(plan[k]+delta+32768)%65536-32768
            plan=tuple(plan)
        if plan in seen:continue
        seen.add(plan)
        g.load_state(root)
        for j,a in enumerate(plan):
            action=move(aim(g,a))
            if action!=AIR:break
        if action!=GROUND:continue
        f=s.get(get("floor"))
        floors[f]+=1
        x,y,z=get("pos")
        if not (480<x<1750 and -6100<z< -5000 and -2490<y< -2190):continue
        totals["near"]+=1
        ground=g.save_state()
        v=get("forwardVel")
        yaw=get("faceAngle[1]")
        stored=get("slideYaw")
        cam=get("area.camera.yaw")
        dyaw=abs((yaw+14216+32768)%65536-32768)
        candidates=[(0,9,60),(0,0,0)]+[steer(stored+a,cam) for a in (0,-16384,16384,32768)]
        scores=[float("inf")]*len(pools)
        for pad in candidates:
            g.load_state(ground)
            airborne=move(pad)==AIR
            u=get("forwardVel")
            xx,yy,zz=get("pos")
            hit=s.get(get("floor"))
            q,pairs=same_query(g,s)
            t11='1:903/1034' in pairs.split(';')
            reset=airborne and get('actionTimer')==get('actionState')==0
            totals["tested"]+=1
            record=dict(angles=plan[:j+1],pad=pad,land=[f,x,y,z,v,yaw,stored],end=[hit,xx,yy,zz,u,get("faceAngle[1]")],q=q,pairs=pairs,reset=reset)
            d=math.hypot(x-993,z+5614)
            r=math.hypot(xx-919.082,zz+5597.662)
            keep('closest',d,record)
            keep('after',r,record)
            if t11:
                totals['pair']+=1
                keep('pair',-u,record)
            if reset:
                totals['reset']+=1
                keep('reset',r,record)
                keep('fast',-u,record)
                if t11:
                    totals['both']+=1
                    keep('both',-u,record)
            # Reward different positions, directions and the actual reset.
            for k,value in enumerate((d,r,r+.004*dyaw-u*.2,r-100*reset,
                                      math.hypot(x-935,z+5605)+.001*dyaw,
                                      d+.02*dyaw-.25*v)):
                scores[k]=min(scores[k],value)
        for k,score in enumerate(scores):
            if not any(a[0]==score for a in pools[k]):
                pools[k]=sorted(pools[k]+[(score,plan)])[:18]
        if i%500==0:print(i,totals,flush=True)
    print(len(seen),totals,floors)
    for k,(value,r) in best.items():print(k,value,r)
    out.write_text(json.dumps(best,indent=1))
if __name__=='__main__':
    search(Path(sys.argv[1]),int(sys.argv[2]),Path(sys.argv[3]))

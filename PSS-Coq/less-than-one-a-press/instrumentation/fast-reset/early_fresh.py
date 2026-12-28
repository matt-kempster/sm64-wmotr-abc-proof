"""Search first landings on 1510 with inherited A from the 524 rail crossing.

The initial Kieran inputs and all branches use JP controls only. Observe
the first grounded update after the flight, including takeoff in that update.
"""
from collections import Counter
import math
from pathlib import Path
import random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ground_1040 import line, aim, tick, step, check_a, AIR, GROUND, FAST
from controller_starts import CENTER
from relaunch_local import same_query, SIN
from struct import pack, unpack

GOAL=(993.0001220703125,-5614.00048828125)
def wrap(a):
    return (a+32768)%65536-32768

def trials(g,s,root,plan):
    g.load_state(root)
    read=lambda k:g.read("gMarioState."+k)
    for j,a in enumerate(plan):
        tick(g,aim(g,a),True)
        check_a(g,True)
        if read("action")!=AIR:break
    if read("action")!=GROUND:return None
    x,y,z=read("pos")
    v=read("forwardVel")
    f=s.get(read("floor"))
    return j+525,f,x,y,z,v,read("faceAngle[1]"),read("slideYaw")

def search(movie,n):
    g,s=line(movie,True)
    root=g.save_state()
    rng=random.Random(1510549)
    records={}
    pools={}
    floors=Counter()
    seen=set()
    count=Counter()
    for trial in range(n):
        if trial==0:plan=FAST+[0]*4
        elif trial<200:
            plan=[rng.randint(6000,11200)]*5+[rng.randint(-2048,2048)]*13+[rng.randint(0,12288)]*11
        else:
            plan=list(rng.choice(rng.choice(list(pools.values())))[-1])
            i=rng.randrange(25)
            end=min(i+rng.randint(1,10),29)
            shift=rng.choice((64,128,256,512,1024,2048,4096,8192))*rng.choice((-1,1))
            for k in range(i,end):
                plan[k]=wrap(plan[k]+shift)
        plan=tuple(plan)
        if plan in seen:continue
        seen.add(plan)
        result=trials(g,s,root,plan)
        if not result:continue
        t,f,x,y,z,v,yaw,stored=result
        floors[f]+=1
        if f!=1510:continue
        d=math.hypot(x-GOAL[0],z-GOAL[1])
        err=abs(wrap(yaw+14216))
        assert g.read("gMarioState.actionTimer")==0
        scores={"speed":-v,"distance":d,"facing":err,"balance":d+err/20-2*v,
                "speed_near":-v+max(0,d-120)*.1,"west":x+abs(z-GOAL[1])*.1}
        for tag,score in scores.items():
            pool=pools.setdefault(tag,[])
            if not pool or score<pool[0][0]:
                records[tag]=result,plan
            pool.append((score,plan))
            pool.sort()
            del pool[18:]
        cp=g.save_state()
        for rel in (None,0,16384,-16384):
            g.load_state(cp)
            p=step(g,s,CENTER if rel is None else aim(g,rel),True)
            count["first"]+=1
            count["pair"]+=int("pair" in p["events"])
            if p["act"]==AIR:
                count["relaunch"]+=1
                assert g.read("gMarioState.actionTimer")==0
                if "air" not in records or records["air"][0][5]<v:
                    records["air"]=result,plan,rel
        if trial%500==0:
            print("progress",trial,records["speed"],records["distance"],flush=True)
    print("unique",len(seen),"landings",floors,"followups",count)
    for key,value in records.items():
        print(key,value,flush=True)

# Relative flight steering from sample 525 through first contact on 549.
WIN=(6592,6592,6592,6400,6656,248,248,632,376,376,376,312,312,376,120,
     504,376,312,5688,5176,5688,5816,3768,1976,1720)
CLOSE=(7480,7480,7480,7544,7544,-314,-250,-250,-250,-506,-442,-186,
       70,-186,-186,-186,-122,-122,12794,14906,14842,13498,13626,15418,15930)

def refine(movie,n):
    """Refine the fastest line using coordinated changes to pairs of turns."""
    g,s=line(movie,True)
    root=g.save_state()
    rng=random.Random(5149)
    elite=[(-119.80570220947266,WIN)]
    seen=set()
    ok=0
    for i in range(n):
        plan=list(rng.choice(elite)[1])
        lo=rng.randrange(25)
        hi=min(25,lo+rng.randint(1,7))
        scale=rng.choice((32,64,128,256,512,1024,2048))*rng.choice((-1,1))
        for k in range(lo,hi):
            plan[k]+=scale
        if rng.random()<.5:
            start=rng.randrange(25)
            for k in range(start,min(25,start+hi-lo)):
                plan[k]-=scale
        plan=tuple(plan)
        if plan in seen:continue
        seen.add(plan)
        row=trials(g,s,root,plan)
        if not row or row[1]!=1510:continue
        ok+=1
        if row[5]>-elite[0][0]:print("improved",i,row,plan,flush=True)
        elite.append((-row[5],plan))
        elite.sort()
        del elite[10:]
    print("refined",len(seen),ok,elite[0])

REFINED=(4672,5184,5184,3072,5184,760,856,2552,1656,2008,536,728,1656,
         1656,1272,1592,760,248,4952,4920,4792,4984,2712,696,312)

def f32(x):
    return unpack(">f",pack(">f",x))[0]

def check_flight(g,root,plan):
    """Compare JP observations to the hypotheses of RorySteering.tick."""
    g.load_state(root)
    read=lambda k:g.read("gMarioState."+k)
    v=bound=read("forwardVel")
    assert v==118.4783935546875
    stored=read("slideYaw")
    bounces=[]
    for i,rel in enumerate(plan,525):
        yaw=read("faceAngle[1]")
        assert read("action")==AIR
        tick(g,aim(g,rel),True)
        check_a(g,True)
        index=((read("intendedYaw")-yaw)&65535)//16
        mag=read("intendedMag")/32
        assert 36<=v<=512 and 0<=mag<=1
        residual=wrap(read("faceAngle[1]")-yaw)-512*SIN[index]*mag
        assert abs(residual)<=1.01
        def update(speed,boost):
            return f32(f32(f32(speed-f32(.35))+boost)-1)
        v=update(v,f32(f32(1.5*SIN[(index+1024)%4096])*mag))
        bound=update(bound,1.5)
        assert v==read("forwardVel") and v<=bound and stored==read("slideYaw")
        if read("vel[1]")==18:bounces.append(i)
    assert bounces==[530] and read("action")==GROUND and read("actionTimer")==0
    assert i==549 and bound==122.22843170166016

def verify(movie,sweep=False):
    g,s=line(movie,True)
    root=g.save_state()
    for name,plan,expected in (("close",CLOSE,111.81024932861328),("fast",WIN,119.80570220947266),
                               ("refined",REFINED,120.58463287353516)):
        if sweep=="--last" and name!="refined":continue
        check_flight(g,root,plan)
        result=trials(g,s,root,plan)
        print(name,result,flush=True)
        assert result[:2]==(549,1510) and result[5]==expected
        assert g.read("gMarioState.actionTimer")==0
        cp=g.save_state()
        peak=-1
        counts=Counter()
        if not sweep:continue
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(cp)
                tick(g,(0,x,y),True)
                check_a(g,True)
                action=g.read("gMarioState.action")
                floor=s.get(g.read("gMarioState.floor"))
                counts[hex(action),floor]+=1
                _,pair=same_query(g,s)
                if "903/1034" in pair or "903/1038" in pair:
                    counts["T11"]+=1
                v=g.read("gMarioState.forwardVel")
                if v>peak:
                    peak=v
                    best=x,y,action,floor,g.read("gMarioState.pos")
        print(name,counts,peak,best,flush=True)

if __name__=="__main__":
    if len(sys.argv)>2 and sys.argv[2]=="--refine":
        refine(Path(sys.argv[1]),int(sys.argv[3]))
    elif len(sys.argv)<3 or sys.argv[2] in ("--sweep","--last"):
        verify(Path(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else False)
    else:
        search(Path(sys.argv[1]),int(sys.argv[2]))

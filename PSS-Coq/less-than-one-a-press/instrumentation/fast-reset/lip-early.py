"""JP flat-lip controller tests. See lip-early.md for commands."""
import runpy,sys,math
from pathlib import Path
from random import Random
from collections import Counter
from bisect import bisect_left
D=Path(__file__).resolve().parent
K=runpy.run_path(str(D/'fork-kick.py'))
W=K["K"]["W"]
S,G,wrap=(K[k] for k in ("S","G","wrap"))
opening=K["opening"]
g,floors,r,advance=opening(Path(sys.argv[1]))
record=None
def tick(pad=(0,0,0)):
    if record is not None:
        record.append(pad)
    advance(pad)
start=g.save_state()
sticks=W["sticks"](g)
angles=sorted(sticks)
F=K["FORK"]
def steer(delta,b=0):
    a=wrap(r("faceAngle[1]")+delta-r("area.camera.yaw"))
    j=bisect_left(angles,a)
    h=min(angles[j-1],angles[j%len(angles)],key=lambda h:abs(wrap(h-a)))
    return b,*sticks[h]
def obs():
    return tuple(round(x,3) for x in (*r("pos"),r("forwardVel")))+(r("faceAngle[1]"),hex(r("action")),floors.get(r("floor")),r("area.camera.yaw"),r("input"))
def lead(xy):
    g.load_state(start)
    for pad in [(0,*xy),*F[18:22]]:
        tick(pad)

def kick(a):
    for j in range(11):
        t=math.tau*(a+32768-r("area.camera.yaw"))/65536
        tick((0x4008 if not j else 0,round(112*math.sin(t)),round(-112*math.cos(t))))
        if not j and record is not None:
            assert r("action")==G["KICK"]
def sample(xy,n):
    lead(xy)
    for j in range(n):
        tick(steer(-8192))
    return g.save_state()


def arrive(base,v):
    g.load_state(base)
    tick(steer(v))
    a=r('faceAngle[1]')
    if r("action")!=G["WALK"]:return
    kick(a)
    if r("action")!=G["LAND"] or r("pos[1]")!=-4587: return
    for _ in range(3):
        tick()
    if r("action")!=G["LAND"] or r("pos[1]")!=-4587:return
    return a
def sweep():
    rng=Random(118114)
    seen=set()
    stats=Counter()
    with Path(sys.argv[3]).open("w") as out:
        for i in range(96):
            xy=(47,-55) if i==0 else (rng.randrange(-128,128),rng.randrange(-128,128))
            p=sample(xy,16)
            for v in range(-780,-1171,-15):
                a=arrive(p,v)
                if not a:continue
                stats['ok']+=1
                save=g.save_state()
                for d in [-8192,*range(-2000,2001,156)]:
                    g.load_state(save)
                    tick(steer(d,8))
                    h=r("faceAngle[1]")
                    if r("action")!=G["WALK"] or h==a:continue
                    tick((0,0,-120))
                    if r("action")!=G["DECEL"] or r("forwardVel")>=-340 or not r("input")&16:continue
                    stats['decel']+=1
                    if r('faceAngle[1]')!=h:continue
                    stats['retained']+=1
                    if not(-6869<=r("pos[0]")<=-5845 and r("pos[2]")<=4067):continue
                    key=K['state'](r,floors)
                    if key in seen:continue
                    seen.add(key)
                    print(len(seen),"lip",a,*xy,v,d,3639,*key,file=out)
            out.flush()
            if not i%12:print(i,xy,len(seen),stats)
    print(len(seen),stats)

def focus():
    seen=set()
    counts=Counter()
    with Path(sys.argv[3]).open("w") as out:
        for xy in [(-12,-83),(47,-55),(61,-71)]:
            base=sample(xy,16)
            for v in range(-895,-1130,-7):
                a=arrive(base,v)
                if not a:continue
                cam=r("area.camera.yaw")
                save=g.save_state()
                # Approximate interval containing the useful second turns.
                lo=(v+925)*14-90
                lo=-2048-lo
                for t,raw in sticks.items():
                    h=wrap(t+cam)
                    delta=wrap(h-a)
                    if abs(delta)>2048 or h>0 or delta < lo-1000 or delta > lo+1000:continue
                    g.load_state(save)
                    counts['tries']+=1
                    tick((8,*raw))
                    if r("action")!=G["WALK"] or h==a or r("faceAngle[1]")!=h: continue
                    tick((0,0,-120))
                    if r("action")!=G["DECEL"] or r("forwardVel")>=-340 or not r("input")&16 or r('faceAngle[1]')!=h:continue
                    if not(-6869<=r("pos[0]")<=-5845 and r("pos[2]")<=4067):continue
                    key=K['state'](r,floors)
                    if key in seen:continue
                    seen.add(key)
                    print(len(seen),"lip",a,*xy,v,delta,3639,*key,file=out)
            out.flush()
            print(xy,len(seen),counts)

def test():
    rng=Random(118114)
    counts=Counter()
    first={}
    closest={}
    for i in range(36):
        xy=(-12,-83) if i==0 else (rng.randrange(-128,128),rng.randrange(-128,128))
        base=sample(xy,16)
        for v in [*range(-1320,-1531,-7),*range(-1000,-1141,-7)]:
            g.load_state(base)
            tick(steer(v))
            a=r('faceAngle[1]')
            kick(a)
            f=floors.get(r('floor'))
            counts['kicks']+=1
            if f in (776,777) and r('action')==G["LAND"]:
                val=obs()
                for _ in range(3):tick()
                tick(steer(-8192,8))
                counts["land",f,hex(r("action"))]+=1
                if f not in first:
                    first[f]=1
                    print("land",xy,v,val,obs())
                continue
            if r("action")!=G["LAND"] or r("pos[1]")!=-4587:continue
            for _ in range(3):tick()
            if r("action")!=G["LAND"] or r("pos[1]")!=-4587:continue
            cp=g.save_state()
            for target in [-1637,*range(-3140,151,113)]:
                if abs(wrap(target-a))>2048:continue
                g.load_state(cp)
                tick(steer(target-a,8))
                if r("action")!=G["WALK"]:continue
                f=floors.get(r('floor'))
                h=r('faceAngle[1]')
                counts["walk",f]+=1
                val=obs()
                tick((0,0,-120))
                if r("action")!=G["DECEL"] or not r("input")&16 or r("faceAngle[1]")!=h:continue
                counts["decel",f]+=1
                if f not in closest or abs(h+1637)<closest[f][0]:
                    closest[f]=(abs(h+1637),xy,v,a,target,val,obs())
                    if f in (776,777) or target==-1637:print("best",f,closest[f])
        if not i%8:print(i,counts)
    print(counts,closest)

# 3602 stick, 3623 desired change and button, 3638 desired change,
# checkpoint, expected final yaw, expected speed, floor at 3638.
CASES=[
    ((-12,-83),-1056,4,-583,3713,-14033,280.718,1783),
    ((-12,-83),-1056,0,-671,3707,-10503,286.716,1783),
    ((-12,-83),-1014,0,-2013,3697,4637,296.717,776),
    ((-12,-83),-1077,0,-3,3704,-4224,289.718,1783),
    ((-12,-83),-1084,0,321,3706,5350,287.718,1783),
    ((61,-14),-1070,0,-565,3715,-14033,274.322,1783),
]

def replay():
    global record
    raw=[]
    for xy,v,b,d,until,yaw,speed,floor in CASES:
        record=[]
        sample(xy,16)
        tick(steer(v,b))
        a=r("faceAngle[1]")
        print("case",xy,record[-1],obs())
        kick(a)
        print("3634",obs())
        assert r("action")==G["LAND"] and floors[r("floor")]==1790 and r("faceAngle[1]")==a
        for _ in range(3):tick()
        print("3637",obs())
        tick(steer(d,8))
        print("3638",record[-1],obs())
        h=r("faceAngle[1]")
        assert r("action")==G["WALK"] and floors[r("floor")]==floor and h!=a
        tick((0,0,-120))
        print("3639",obs())
        assert r("action")==G["DECEL"] and r("input")&16 and r("faceAngle[1]")==h
        assert -6869<=r("pos[0]")<=-5845 and r("pos[2]")<=4067
        assert len(record)==38
        raw.append(record)
        record=None
        turns=[]
        for k in range(3640,until+1):
            s=r("forwardVel")
            tick()
            assert r("action")==G["DECEL"]
            walls=[p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]
            assert not any(w==903 and z in (1034,1038) for w,z in zip(walls,walls[1:]))
            if s*r("forwardVel")<0:
                turns.append((k,walls[-1]))
            if 1189 in walls or 1190 in walls or k==until:
                print(k,walls,obs())
        print(turns)
        assert r("faceAngle[1]")==yaw and abs(r("forwardVel")-speed)<.001
    print("primary pads from 3602, extra buttons only",raw[0])
    other,_,read,step=opening(Path(sys.argv[1]),False)
    base=other.save_state()
    for row in raw:
        other.load_state(base)
        for n,p in enumerate(row,3602):
            step(p)
            if n in (3624,3634,3639):
                print("A up",n,hex(read("action")),read("forwardVel"))
            if n==3624:assert read("action")==G["PUNCH"]

if __name__=="__main__":
    if len(sys.argv)==2:
        replay()
    elif sys.argv[2]=="surface":
        test()
    elif sys.argv[2]=="sweep":
        sweep()
    elif sys.argv[2]=="fine":
        focus()
    else:
        raise ValueError("Use movie [surface | sweep output | fine output]")

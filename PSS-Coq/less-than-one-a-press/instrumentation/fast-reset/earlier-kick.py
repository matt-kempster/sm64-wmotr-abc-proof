"""Controller runs from the rear wall, with and without the early kick."""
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
movie=Path(sys.argv[1])
g,floors=S["start"](movie,True)
tick=lambda pad=(0,0,0):S["tick"](g,pad,True)
r=lambda k:g.read("gMarioState."+k)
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

def prep(raw=(-12,-83)):
    g.load_state(start)
    for p in F[:17]+[(0,*raw)]+F[18:22]:
        tick(p)
    assert r("action")==G["LAND"]
def stage(n=16):
    for _ in range(n):
        tick(steer(-8192))
    return g.save_state()
def mouth(h):
    return r('action')==G['DECEL'] and r('faceAngle[1]')==h and r('input')&16 and -6869<=r('pos[0]')<=-5845 and r('pos[2]')<=4067

LIMIT=357.692230224609375
def earlier():
    seen=set()
    totals=Counter()
    high={}
    for name,prefix in S["paths"]().items():
        g.load_state(start)
        for p in prefix[:22]:tick(p)
        key=tuple(r("pos"))+(r("forwardVel"),r("area.camera.yaw"))
        if key in seen or key[3]>-368:continue
        seen.add(key)
        assert r("action")==G["LAND"] and r("faceAngle[1]")==-32768
        base=g.save_state()
        for sign in (-1,1):
            for turn in (0,2,4,7,15):
                g.load_state(base)
                for phase in range(15):
                    if phase:
                        tick(steer(sign*8192*(1 if phase<=turn else -1)))
                        if r("action")!=G["WALK"]:break
                    edge=g.save_state()
                    h=r("faceAngle[1]")
                    for side in (0,4096,-4096):
                        g.load_state(edge)
                        totals['tries']+=1
                        for j in range(11):
                            t=math.tau*(h+32768+side-r("area.camera.yaw"))/65536
                            tick((0x4008 if not j else 0,round(112*math.sin(t)),round(-112*math.cos(t))))
                            if j==0 and r("action")!=G["KICK"]:break
                        if r("action")!=G["LAND"] or r("pos[1]")!=-4587:continue
                        for j in range(3):tick()
                        if r("action")!=G["LAND"] or r("pos[1]")!=-4587:continue
                        totals['flat']+=1
                        ready=g.save_state()
                        for after in (-8192,8192):
                            g.load_state(ready)
                            for q in range(1,16-phase):
                                if r("forwardVel")>-LIMIT-2.09:break
                                cp=g.save_state()
                                for aim in (-8192,8192,-1024,1024):
                                    g.load_state(cp)
                                    old=r("faceAngle[1]")
                                    tick(steer(aim,8))
                                    if r("action")!=G["WALK"]:continue
                                    yaw=r("faceAngle[1]")
                                    if yaw==old:continue
                                    totals["walk"]+=1
                                    tick((0,0,-120))
                                    for j in range(15):
                                        if r("action")!=G["DECEL"] or r("forwardVel")>-LIMIT or not r("input")&16:break
                                        if not j: totals["decel"]+=1
                                        if r("pos[2]")<=4067:
                                            if -6869<=r("pos[0]")<=-5845 and r("pos[1]")>-4600:
                                                mode="keep" if r("faceAngle[1]")==yaw else "reset"
                                                totals[mode]+=1
                                                val=-r("forwardVel")
                                                if mode not in high or val>high[mode][0]:
                                                    high[mode]=(val,name,sign,turn,phase,side,after,q,aim,yaw,j,obs())
                                            break
                                        tick()
                                g.load_state(cp)
                                tick(steer(after))
                                if r("action")!=G["WALK"]:break
                    g.load_state(edge)
        print(name,totals,high,flush=True)

def anglescan():
    counts=Counter()
    records={}
    def take(label,key):
        counts[label]+=1
        if label not in records or records[label][0]>key:
            records[label]=(key,n,angle,p,h,xz,k,walls,obs())
    prep()
    cp=stage()
    for n,choices in [(5,range(-4750,-4400,25)),(6,range(-3600,-3410,25)),(7,range(-2850,-2700,25))]:
        for angle in choices:
            g.load_state(cp)
            for _ in range(n-1):tick(steer(angle-r("faceAngle[1]")))
            if r("action")!=G["WALK"]:continue
            w=g.save_state()
            opts=set(steer(a-r("faceAngle[1]"),8) for a in range(-3100,0,16))
            for p in sorted(opts):
                g.load_state(w)
                tick(p)
                if r("action")!=G["WALK"]:continue
                h=r("faceAngle[1]")
                tick((0,0,-120))
                if not mouth(h):continue
                xz=obs()
                counts['kept']+=1
                for k in range(3624+n,3624+n+76):
                    s=r('forwardVel')
                    tick()
                    if r('action')!=G['DECEL']: break
                    if r('forwardVel')*s>=0:continue
                    walls=[e["surface"]+683 for e in S["ENTRY"]["pushes"](g)]
                    if not walls:continue
                    if walls[-1]==1055:take('angle',abs(r('faceAngle[1]')+12615))
                    if walls[-1]==1189 and r('forwardVel')>0:
                        take('speed',-r('forwardVel'))
                        take('position', math.hypot(r('pos[0]')-1889.306641,r('pos[2]')+5819.151855))
    print(counts,records,flush=True)
# Route through 3606, count of walks after 3622 including C-up,
# target before C-up, C-left on 3612, last stick, yaw, sample and result.
CASES=[
    ("fork",6,-3520,2,(10,-55),-1637,3657,1062,-411,-331.684),
    ("via1139",6,-3500,2,(10,-61),-1725,3657,1062,-499,-330.811),
    ("fork",6,-3500,0,(-44,-126),-1884,3665,1055,-12862,-323.684),
    ("fork",7,-2850,0,(-23,-124),-1209,3694,1189,-4095,294.584),
    ("fork",5,-4425,0,(-64,-115),-2765,3679,1055,-4687,-309.784),
]
def replay():
    up,uf=S["start"](movie,False)
    ur=lambda k:up.read("gMarioState."+k)
    off=up.save_state()
    for name,n,goal,cam,last,yaw,sample,wall,final,speed in CASES:
        seq=S["paths"]()[name][:22]
        if name=="fork":
            seq[17]=(0,-12,-83)
        g.load_state(start)
        up.load_state(off)
        for pad in seq:
            tick(pad)
        for i in range(3607,3622+n):
            p=steer(-8192 if i<=3622 else goal-r("faceAngle[1]"),cam if i==3612 else 0)
            seq.append(p)
            tick(p)
            assert r("action")==G["WALK"]
        print(name,yaw,"walk",seq[22:])
        for p in [(8,*last),(0,0,-120)]:
            seq.append(p)
            tick(p)
            print(3584+len(seq),p,obs())
            assert r("faceAngle[1]")==yaw
            if p[0]:
                assert r("action")==G["WALK"] and r("actionState")==0
        assert mouth(yaw) and r("forwardVel")<=-LIMIT
        for pad in seq:
            S["tick"](up,pad,False)
        assert K["state"](r,floors)==K["state"](ur,uf) and ur("action")==G["DECEL"]
        turns=[]
        for k in range(3624+n,3712):
            v=r("forwardVel")
            tick()
            S["tick"](up,(0,0,0),False)
            assert K["state"](r,floors)==K["state"](ur,uf) and ur("action")==r("action")
            walls=[e["surface"]+683 for e in S["ENTRY"]["pushes"](g)]
            assert not any(a==903 and b in (1034,1038) for a,b in zip(walls,walls[1:]))
            if v*r("forwardVel")<0 and walls:
                turns.append((k,walls[-1]))
            if v*r("forwardVel")<0 and walls and walls[-1] in (1189,1190,1034,1038):
                print("road",k,walls[-1],obs())
            if k==sample:
                assert walls[-1]==wall and abs(r("forwardVel")-speed)<.001 and r("faceAngle[1]")==final
                print(k,wall,obs())
            if r("action")!=G["DECEL"]:
                assert k>sample
                break
        print("turns",turns)
    g.load_state(start)
    up.load_state(off)
    seq=S["paths"]()["fast44"][:22]
    for pad in seq:
        tick(pad)
    for i in range(11):
        t=math.tau*(-r("area.camera.yaw"))/65536
        pad=(0x4008 if not i else 0,round(112*math.sin(t)),round(-112*math.cos(t)))
        seq.append(pad)
        tick(pad)
        if not i:assert r("action")==G["KICK"]
    assert r("action")==G["LAND"]
    for j in range(3):
        tick()
        seq.append((0,0,0))
    for p in [steer(-8192,8),(0,0,-120)]+[(0,0,0)]*6:
        seq.append(p)
        tick(p)
        print("fast reset",3584+len(seq),obs())
    assert mouth(0) and r("forwardVel")==-367.4258728027344
    for i,p in enumerate(seq,3585):
        S["tick"](up,p,False)
        if i in (3607,3628):
            print("fast reset A up",i,hex(ur("action")),ur("forwardVel"))
            if i==3607:assert ur("action")==G["PUNCH"]

if __name__=="__main__":
    if len(sys.argv)==2:replay()
    elif sys.argv[2]=="kick":earlier()
    elif sys.argv[2]=="walk":anglescan()
    else:raise ValueError("Supply a movie and optionally kick or walk.")

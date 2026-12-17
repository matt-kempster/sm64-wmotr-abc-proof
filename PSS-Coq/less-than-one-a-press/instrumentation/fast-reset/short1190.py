"""JP replay and searches for earlier westward turns. See short1190.md."""
import runpy,sys,math
from pathlib import Path
from bisect import bisect_left
D=Path(__file__).resolve().parent
K=runpy.run_path(str(D/'fork-kick.py'))
W=K["K"]["W"]
S,G,wrap=(K[k] for k in ("S","G","wrap"))
movie=Path(sys.argv[1])
g,floors=S["start"](movie,True)
tick=lambda pad=(0,0,0):S["tick"](g,pad,True)
r=lambda k:g.read("gMarioState."+k)
N=(0,0,0)
start=g.save_state()
sticks=W["sticks"](g)
angles=sorted(sticks)
F=K["FORK"]
def steer(delta,b=0):
    a=wrap(r("faceAngle[1]")+delta-r("area.camera.yaw"))
    j=bisect_left(angles,a)
    h=min(angles[j-1],angles[j%len(angles)],key=lambda h:abs(wrap(h-a)))
    return b,*sticks[h]

def walk(seq,n,goal,cam):
    g.load_state(start)
    for p in seq:tick(p)
    if r("action")!=G["LAND"]:return
    for i in range(3607,3622+n):
        p=steer(-8192 if i<=3622 else goal-r("faceAngle[1]"),cam if i==3612 else 0)
        tick(p)
        if r("action")!=G["WALK"]:return
        seq.append(p)
    return g.save_state()

def generate(out):
    seen=set()
    with open(out,"w") as f:
        for name in ("fork","via1139","fast44","via1136"):
            for n,choices in [(6,range(-3600,-3410,25)),(5,range(-4750,-4400,25)),(7,range(-2850,-2700,25))]:
                for goal in choices:
                    for cam in (0,2):
                        seq=S["paths"]()[name][:22]
                        if name=="fork":
                            seq[17]=(0,-12,-83)
                        cp=walk(seq,n,goal,cam)
                        if not cp:continue
                        opts=set(steer(a-r("faceAngle[1]"),8) for a in range(-3300,0,11))
                        for p in sorted(opts):
                            g.load_state(cp)
                            tick(p)
                            if r("action")!=G["WALK"]:continue
                            h=r("faceAngle[1]")
                            tick((0,0,-120))
                            key=K["state"](r,floors)
                            if key in seen or r("action")!=G["DECEL"] or r("faceAngle[1]")!=h or not r("input")&16:continue
                            if not(-6869<=key[0]<=-5845 and 3600<=key[2]<=4067):continue
                            seen.add(key)
                            print(len(seen),name,n,goal,cam,*p[1:],3623+n,*key,file=f)
                f.flush()
                print(name,n,len(seen),flush=True)

def fine(out):
    seen=set()
    with open(out,"w") as f:
        for name in ("side","via1139","via1136"):
            seq=S["paths"]()[name][:22]+S['paths']()["side"][22:40]
            g.load_state(start)
            for pad in seq:tick(pad)
            if r("action")!=G["WALK"]:continue
            cp=g.save_state()
            for goal in range(-6144,-4500,20):
                g.load_state(cp)
                prev=steer(goal-r("faceAngle[1]"))
                tick(prev)
                if r("action")!=G["WALK"]:continue
                stage=g.save_state()
                heading=r("faceAngle[1]")
                cam=r("area.camera.yaw")
                for a in angles:
                    h=wrap(a+cam)
                    if abs(wrap(h-heading))>2048 or not (-5700<=h<=-5300 or -5100<=h<=-4800):continue
                    g.load_state(stage)
                    p=(8,*sticks[a])
                    tick(p)
                    if r("action")!=G["WALK"]:continue
                    tick((0,0,-120))
                    key=K["state"](r,floors)
                    if key in seen or r("action")!=G["DECEL"] or r("faceAngle[1]")!=h or not r("input")&16:continue
                    if not(-6869<=key[0]<=-5845 and 3600<=key[2]<=4067):continue
                    seen.add(key)
                    print(len(seen),name,4,*prev[1:],*p[1:],3627,*key,file=f)
            f.flush()
            print(name,len(seen),flush=True)

def focus(out,zoom):
    seq=S["paths"]()["fast44"][:22]
    g.load_state(start)
    for p in seq:tick(p)
    lead=g.save_state()
    seen=set()
    with open(out,"w") as f:
        cameras=(3612,3613,3614,3615,3608,3617,3619,3621,3623) if zoom else (3612,)
        goals=range(-6020,-5559,45) if zoom else range(-6050,-5490,43)
        pens=range(-3970,-3760,21) if zoom else range(-4020,-3660,12)
        lo,hi=(-1894,-1868) if zoom else (-1930,-1710)
        for camera in cameras:
            g.load_state(lead)
            for j in range(18):tick(steer(-8192,2 if j+3607==camera else 0))
            cp=g.save_state()
            for goal in goals:
                for pen in pens:
                    g.load_state(cp)
                    controls=[]
                    for h in (goal,pen):
                        p=steer(h-r('faceAngle[1]'))
                        tick(p)
                        controls.extend(p[1:])
                    if r("action")!=G["WALK"]:continue
                    c=g.save_state()
                    cam=r("area.camera.yaw")
                    a0=r("faceAngle[1]")
                    for a in angles:
                        h=wrap(a+cam)
                        if abs(wrap(h-a0))>2048 or not lo<=h<=hi:continue
                        g.load_state(c)
                        p=(8,*sticks[a])
                        tick(p)
                        if r("action")!=G["WALK"]:continue
                        tick((0,0,-120))
                        if r("action")!=G["DECEL"] or r("faceAngle[1]")!=h or not r("input")&16:continue
                        key=K["state"](r,floors)
                        if key in seen or not (-6869<=key[0]<=-5845 and 3600<=key[2]<=4067):continue
                        seen.add(key)
                        print(len(seen),"zoom" if zoom else "bridge",camera if zoom else 5,goal,pen,*p[1:],3628,*key,*controls,file=f)
            f.flush()
            print(camera,len(seen),flush=True)

def kick(xy=(-12,-83),first=-1050,last=-752):
    path=F[:17]+[(0,*xy)]+F[18:22]
    g.load_state(start)
    for p in path:tick(p)
    def add(p):
        tick(p)
        path.append(p)
    for i in range(16):add(steer(-8192))
    add(steer(first))
    h=r("faceAngle[1]")
    for i in range(11):
        t=math.tau*(h+32768-r("area.camera.yaw"))/65536
        add((0x4008 if not i else 0,round(112*math.sin(t)),round(-112*math.cos(t))))
    for i in range(3):add(N)
    add(steer(last,8))
    add((0,0,-120))
    return path

def replay():
    J=runpy.run_path(str(D/"into-1194.py"))
    Q=runpy.run_path(str(D.parent/"bypass-1192/charge-downhill.py"))
    up,uf=S["start"](movie,False)
    off=up.save_state()
    paths=S["paths"]()
    side=paths["side"][:40]+[(0,-78,-127)]
    fast=paths["fast44"][:22]
    angle=fast.copy()
    ready=walk(angle,6,-3500,0)
    assert ready
    delay=next(seq for name,seq,*_ in J["CASES"] if name=="delay-6153")
    def aim(cam,a,b,c):
        seq=fast.copy()
        g.load_state(start)
        for p in seq:tick(p)
        for j in range(18):
            p=steer(-8192,2 if j+3607==cam else 0)
            tick(p)
            seq.append(p)
        return seq+[(0,*a),(0,*b),(8,*c),(0,0,-120)]
    cases=[
        ("cam",aim(3612,(-88,-119),(-47,-124),(-11,-128)),62,1190,-6891,299.784),
        ("near",aim(3612,(-88,-122),(-47,-127),(-10,-107)),74,1190,-13786,287.784),
        ("outer",J["from_air"]("outer",3626,(-18,-55),(-18,-55)),65,1190,-6630,295.169),
        ("fast",side+[(8,-53,-124),(0,0,-120)],64,1190,-6693,298.884),
        ("early",angle+[(8,-45,-128),(0,0,-120)],62,1190,-6874,298.684),
        ("kick",kick(),63,1190,-6990,292.718),
        ("kickNear",kick((-12,-83),-1070,-231),69,1190,-5708,286.718),
        ("kickAim",kick((-109,-2),-1065,-440),71,1190,-10726,280.424),
        ("release",Q["pads"](-20,-128,83,62,-78,27,85,110),61,1190,20476,-308.985),
        ("short89",side+[(8,-43,-115),(0,0,-120)],60,1189,28599,-302.884),
        ("early89",delay,63,1189,-6883,287.784),
        ("fast89",[(0,-49,-117)]*14+[(0,-41,-113)]+fast[15:22]+[(8,-128,-128),(0,0,-120)],76,1189,-5792,300.315),
        ("back89",J["from_air"]("via1135",3603,(-102,82),(-8,20)),67,1189,29392,-307.537),
    ]
    for name,path,n,goal,yaw,speed in cases:
        logs=[]
        if name in ("near","cam"):print(name,path[22:])
        for held in (True,False):
            if name=="release":
                game=Q["early"](movie,held)
                begin=3583
            else:
                game=g if held else up
                game.load_state(start if held else off)
                begin=3585
            read=lambda k:game.read("gMarioState."+k)
            turns=[]
            log=[]
            gate=None
            found=False
            for i in range(begin,3760):
                old=read("forwardVel")
                S["tick"](game,path[i-begin] if i-begin<len(path) else N,held)
                v=read("forwardVel")
                h=read("faceAngle[1]")
                x,y,z=read("pos")
                act=read("action")
                if name.startswith("kick") and i==3624:
                    assert act==G["KICK" if held else "PUNCH"]
                    if not held:print("A up",i,hex(act),v)
                if name.startswith("kick") and not held:
                    if i==3641:
                        print("A up",i,hex(act),v)
                        if name=="kick":assert v==0
                        break
                    continue
                if gate is None:
                    if not (act==G["DECEL"] and -6869<=x<=-5845 and y>-4600 and z<=4067):continue
                    gate=i
                    if held:print(name,"gate",i,x,y,z,v,h)
                events=S["ENTRY"]["pushes"](game)
                walls=tuple(e["surface"]+683 for e in events)
                assert not any(a["surface"]+683==903 and b["surface"]+683 in (1034,1038)
                               and a["to"]==b["from"] for a,b in zip(events,events[1:]))
                state=(i,i-gate+1,x,y,z,v,h,act,walls)
                log.append(state)
                if old*v<0 and walls:
                    turns.append(walls[-1])
                    if held and walls[-1] in (1190,1189):print(name,state)
                if name=="near" and i in (3628,3689,3695,3701):
                    assert (x,z,v,h)=={
                        3628:(-6770.50927734375,3795.974853515625,-360.7838439941406,-1884),
                        3689:(1757.244140625,-6042.8701171875,299.7838439941406,-6902),
                        3695:(1937.8746337890625,-5736.876953125,293.7838439941406,-10344),
                        3701:(1827.651611328125,-5923.59814453125,287.7838439941406,-13786)
                    }[i]
                if i-gate+1==n:
                    assert old*v<0 and walls[-1]==goal and h==yaw and abs(v-speed)<.001
                    found=True
                if act!=G["DECEL"] or abs(v)<255 or i-gate+1>=116:break
            if held:print(name,turns)
            if held or not name.startswith("kick"):assert found
            logs.append(log)
        if not name.startswith("kick"):assert logs[0]==logs[1]


if __name__=="__main__":
    if len(sys.argv)==2:
        replay()
    elif len(sys.argv)==3:
        out=Path(sys.argv[2])
        out.mkdir(parents=True,exist_ok=True)
        generate(out/"new")
        fine(out/"fine")
        focus(out/"cam",False)
        focus(out/"zoom",True)
    else:
        raise ValueError("Expected movie and optional output directory.")

"""JP replay and searches for steering into wall 1205. See walk1205.md."""
import runpy,sys
from random import Random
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

def generate(out,zoom=False):
    rng=Random(12051008)
    paths=S["paths"]()
    seen=set()
    with open(out,"w") as f:
        cases=(("near44",(60,38)),("near44",(10,99)),("bypass",(-17,111))) if zoom else (("bypass",(-13,113)),("short",None),("inner",None),("near44",(10,99)),("side",None),("fast44",None))
        for name,xy in cases:
            g.load_state(start)
            for p in paths[name][:18]:tick(p)
            pre=g.save_state()
            for i in range(210 if zoom else 90):
                g.load_state(pre)
                a,b=xy or paths[name][18][1:]
                if i>2:
                    d=(6,24,85)[i%3]
                    a,b=(min(127,max(-128,k+rng.randint(-d,d))) for k in (a,b))
                cam=i%3
                tick((0,a,b))
                for j,p in enumerate(paths[name][19:41],3604):tick((cam,*p[1:]) if j==3604 else p)
                if r("action")!=G["WALK"]:continue
                wp=g.save_state()
                heading=r("faceAngle[1]")
                camera=r("area.camera.yaw")
                for angle in angles:
                    h=wrap(angle+camera)
                    if abs(wrap(h-heading))>2048:continue
                    if zoom:
                        if name=="near44" and not -5200<=h<=-5030:continue
                        if name=="bypass" and not -7540<=h<=-7488:continue
                    elif not (-7550<=h<=-7410 or -7890<=h<=-7820 or -5940<=h<=-5820 or -5280<=h<=-5190 or -5090<=h<=-5040):continue
                    g.load_state(wp)
                    tick((8,*sticks[angle]))
                    if r("action")!=G["WALK"]:continue
                    tick((0,0,-120))
                    if r("action")!=G["DECEL"] or r("faceAngle[1]")!=h:continue
                    key=K["state"](r,floors)
                    if key in seen:continue
                    seen.add(key)
                    print(len(seen),name,a,b,cam,*sticks[angle],3627,*key,file=f)
            f.flush()
            print(name,len(seen),flush=True)

def kicks(out):
    seen=set()
    with open(out,"w") as f:
        for first in (3607,3623):
            g.load_state(start)
            for p in S["paths"]()["fast44"][:first-3585]:tick(p)
            cp=g.save_state()
            goals=range(-2050,2050,28) if first==3607 else range(-1300,-460,7)
            for turn in goals:
                g.load_state(cp)
                attack=steer(turn)
                if not K["K"]["prepare"](g,cp,attack[1:]):continue
                ready=g.save_state()
                for direction in (-8192,8192):
                    g.load_state(ready)
                    for delay in range(5):
                        if r("pos[2]")<=4067 or r("forwardVel")>=-348:break
                        saved=g.save_state()
                        opts=[steer(d,8) for d in (-8192,-1400,-600,600,1400,8192)]
                        for p in opts:
                            g.load_state(saved)
                            tick(p)
                            if r("action")!=G["WALK"]:continue
                            tick((0,0,-120))
                            if r("action")!=G["DECEL"] or r("forwardVel")>=-345:continue
                            key=K["state"](r,floors)
                            if key in seen:continue
                            seen.add(key)
                            print(len(seen),"attack",first,*attack[1:],direction,delay,first+16+delay,*key,*p[1:],file=f)
                        g.load_state(saved)
                        tick(steer(direction))
                        if r("action")!=G["WALK"]:break
            f.flush()
            print(first,len(seen),flush=True)

def attack(first,raw,delay,last):
    g.load_state(start)
    seq=[]
    def add(p=N):
        tick(p)
        seq.append(p)
    for p in S["paths"]()["fast44"][:first-3585]:add(p)
    add((0,*raw))
    ok=K["attack"](r,add,0,(0,0),0)
    assert ok
    for _ in range(delay):add(steer(-8192))
    add((8,*last))
    add((0,0,-120))
    return seq

def local(out):
    seen=set()
    side=S["paths"]()["side"][:40]
    with open(out,"w") as f:
        for cam in (0,3604,3612,3621,3623,3624):
            g.load_state(start)
            for i,p in enumerate(side,3585):tick((2,*p[1:]) if i==cam else p)
            if r("action")!=G["WALK"]:continue
            cp=g.save_state()
            for angle in range(-6144,-3880,14):
                g.load_state(cp)
                pen=steer(angle-r("faceAngle[1]"))
                tick(pen)
                if r("action")!=G["WALK"]:continue
                wp=g.save_state()
                heading=r("faceAngle[1]")
                camera=r("area.camera.yaw")
                for a in angles:
                    h=wrap(a+camera)
                    if abs(wrap(h-heading))>2048 or not -6100<=h<=-5650:continue
                    p=(8,*sticks[a])
                    g.load_state(wp)
                    tick(p)
                    if r("action")!=G["WALK"]:continue
                    tick((0,0,-120))
                    if r("action")!=G["DECEL"] or r("faceAngle[1]")!=h:continue
                    key=K["state"](r,floors)
                    if key in seen or key[2]>4067:continue
                    seen.add(key)
                    print(len(seen),"near",cam,*pen[1:],*p[1:],3627,*key,file=f)
            f.flush()
            print(cam,len(seen),flush=True)

def other(out,outer=False):
    rng=Random(12011009)
    seen=set()
    side=S["paths"]()["outer" if outer else "side"][:40]
    targets=range(-5970,-5865,11) if outer else range(-6110,-5670,18)
    pen_range=(-6420,-5320) if outer else (-6530,-4620)
    defaults=(side[17][1:],side[18][1:]) if outer else ((-17,-118),(-28,-117))
    g.load_state(start)
    for p in side[:17]:tick(p)
    start2=g.save_state()
    with open(out,"w") as f:
        for i in range(880 if outer else 980):
            g.load_state(start2)
            a,b=(rng.randrange(-124,125),rng.randrange(-127,128)) if i%2 else defaults[0]
            c,d=(rng.randrange(-124,125),rng.randrange(-127,128)) if i%3 else defaults[1]
            tick((0,a,b))
            tick((0,c,d))
            for p in side[19:]:tick(p)
            if r("action")!=G["WALK"]:continue
            pen=steer(rng.randrange(*pen_range)-r("faceAngle[1]"))
            tick(pen)
            if r("action")!=G["WALK"]:continue
            wp=g.save_state()
            heading=r("faceAngle[1]")
            for target in targets:
                g.load_state(wp)
                last=steer(target-heading,8)
                tick(last)
                if r("action")!=G["WALK"]:continue
                tick((0,0,-120))
                if r("action")!=G["DECEL"]:continue
                key=K["state"](r,floors)
                if key in seen or key[2]>4067:continue
                seen.add(key)
                print(len(seen),"other",a,b,c,d,0,3627,*key,*pen[1:],*last[1:],file=f)
            if not i%200:f.flush()
    print(len(seen))

def replay():
    J=runpy.run_path(str(D/"into-1194.py"))
    def walk(name,x,y,cam,u,v):
        p=S["paths"]()[name][:41]
        p[18]=(0,x,y)
        p[19]=(cam,*p[19][1:])
        return p+[(8,u,v),(0,0,-120)]
    def focused(template,a,b,pen,last,cam=0):
        p=S["paths"]()[template][:40]
        if a is not None:p[17]=(0,*a)
        if b is not None:p[18]=(0,*b)
        if cam:p[cam-3585]=(2,*p[cam-3585][1:])
        return p+[(0,*pen),(8,*last),(0,0,-120)]
    cases=[
        ("focusSpeed",focused("side",None,None,(-60,-127),(-43,-127),3621),53,309.883850,18461,1202),
        ("focusYaw",focused("side",(108,-71),(-58,-80),(-79,-122),(-57,-121)),54,307.935730,18490,1202),
        ("focusZ",focused("outer",(-109,-76),(72,-114),(-72,-118),(-58,-124)),54,307.947968,18485,1202),
        ("fast",J["from_air"]("side",3625,(-63,-83),(-37,-77)),46,316.883850,15573,1205),
        ("via",J["walk"](40,(-56,-125),(-43,-126),(-7,-128)),61,300.783844,10744,1205),
        ("close",walk("bypass",-17,111,0,-58,-122),53,-306.756439,2280,0),
        ("heading",walk("near44",60,38,2,-21,-95),65,290.034149,17760,1205),
        ("aim",walk("short",77,-24,2,-54,-125),62,298.125092,20156,1201),
        ("chain",walk("short",84,-79,0,-60,-128),62,298.837341,20143,1201),
        ("point",walk("short",111,-73,1,-45,-126),47,313.590851,15531,1205),
        ("first",walk("side",-28,-117,0,-38,-125),49,-313.883850,9389,1014),
        ("kick1008",attack(3607,(8,-56),0,(-120,-112)),40,-327.331055,1532,1008),
        ("kickfast",attack(3623,(-43,-115),1,(-90,-123)),44,310.616241,20690,1205),
        ("kickaim",attack(3623,(-43,-125),2,(-25,-127)),64,289.517456,17810,1205)
    ]
    other,of=S["start"](movie,False)
    base=other.save_state()
    for name,seq,n,velocity,yaw,wall in cases:
        logs=[]
        for held in (True,False):
            game=g if held else other
            game.load_state(start if held else base)
            read=lambda k:game.read("gMarioState."+k)
            gate=None
            found=False
            log=[]
            turns=[]
            for k in range(3585,3770):
                old=read("forwardVel")
                pad=seq[k-3585] if k-3585<len(seq) else N
                S["tick"](game,pad,held)
                v=read("forwardVel")
                h=read("faceAngle[1]")
                x,y,z=read("pos")
                act=read("action")
                if pad[0]==0x4008:
                    print(name,held,"attack",k,hex(act),v)
                    assert act==G["KICK" if held else "PUNCH"]
                    if not held:break
                if gate is None:
                    if not(act==G["DECEL"] and -6869<=x<=-5845 and y>-4600 and z<=4067):continue
                    gate=k
                events=S["ENTRY"]["pushes"](game)
                walls=tuple(e["surface"]+683 for e in events)
                assert not any(a["surface"]+683==903 and b["surface"]+683 in (1034,1038)
                               and a["to"]==b["from"] for a,b in zip(events,events[1:]))
                t=k-gate+1
                state=(k,t,x,y,z,v,h,(floors if held else of).get(read("floor")),act,walls)
                log.append(state)
                if old*v<0 and walls:turns.append(walls[-1])
                if held and (t in (1,n-1,n) or (name in ("chain","aim") and (t in (53,54) or t>=73)) or (old*v<0 and walls and walls[-1] in (997,1008,1009,1205,1195,1014,1201,1191,1041))):
                    print(name,state)
                if name in ("chain","aim") and t in (51,54,58,62,73):
                    assert old*v<0 and walls[-1]=={51:997,54:1195,58:1014,62:1201,73:1191}[t]
                if name=="fast" and t in (43,46,49):
                    assert old*v<0 and walls[-1]=={43:1009,46:1205,49:1014}[t]
                if name=="via" and t in (58,61,64):
                    assert old*v<0 and walls[-1]=={58:1008,61:1205,64:1008}[t]
                if t==n:
                    assert abs(v-velocity)<.001 and h==yaw and (not wall or old*v<0 and walls[-1]==wall)
                    if name.startswith("focus"):assert turns[-4:]==[1009,1205,1014,1202]
                    found=True
                if act!=G["DECEL"] or abs(v)<280 or t==90:break
            if held:print(name,turns)
            if held or not name.startswith("kick"):assert found
            logs.append(log)
        if not name.startswith("kick"):assert logs[0]==logs[1]


if __name__=="__main__":
    if len(sys.argv)==2:
        replay()
    elif len(sys.argv)==4 and sys.argv[3]=="focus":
        out=Path(sys.argv[2])
        out.mkdir(parents=True,exist_ok=True)
        local(out/"neighborhood")
        other(out/"other")
        other(out/"outer",True)
    elif len(sys.argv)==3:
        out=Path(sys.argv[2])
        out.mkdir(parents=True,exist_ok=True)
        generate(out/"aim")
        generate(out/"zoom",True)
        kicks(out/"lip-attack")
    else:
        raise ValueError("Expected movie and optionally an output directory and focus.")

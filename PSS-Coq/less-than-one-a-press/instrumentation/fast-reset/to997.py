"""JP replay and searches for 997 approaches. See to997.md."""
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

def batch(out):
    rng=Random(8472503)
    seen=set()
    with open(out,"w") as f:
        for name,center,camera in (("near44",(60,38),2),("positive",(-28,-117),0),("short",(84,-79),0),("bypass",(-17,111),2),("side",(-28,-117),0)):
            base=S["paths"]()[name][:40]
            g.load_state(start)
            for p in base[:18]:tick(p)
            before=g.save_state()
            for i in range(365):
                g.load_state(before)
                radius=(5,17,56,183)[i%4]
                a,b=(max(-128,min(127,v+rng.randint(-radius,radius))) for v in center)
                if i%6==0:a,b=center
                cam=camera if i%3 else rng.randrange(3)
                tick((0,a,b))
                tick((cam,*base[19][1:]))
                for p in base[20:]:tick(p)
                if r("action")!=G["WALK"]:continue
                delta=-8192 if i%3 else rng.randrange(-2100,-1100)
                q=steer(delta)
                tick(q)
                if r("action")!=G["WALK"]:continue
                cp=g.save_state()
                yaw=r('faceAngle[1]')
                zone = (-5240,-4910) if name=="near44" else ((-6060,-5800) if name=="side" else (-7940,-7340))
                for h in range(*zone,18):
                    g.load_state(cp)
                    p=steer(h-yaw,8)
                    tick(p)
                    if r("action")!=G["WALK"]:continue
                    tick((0,0,-120))
                    if r("action")!=G["DECEL"] or not -8200<=r("faceAngle[1]")<=-4700:continue
                    key=K["state"](r,floors)
                    if key in seen or key[2]>4067:continue
                    seen.add(key)
                    print(len(seen),name,a,b,cam,*q[1:],3627,*key,*p[1:],file=f)
            f.flush()
            print(name,len(seen),flush=True)

def tune(out):
    rng=Random(9971920)
    seen=set()
    with open(out,"w") as f:
        for name,center,cam in (("positive",(-88,-24),0),("short",(14,98),2),("inner",(14,98),2)):
            base=S["paths"]()[name][:40]
            g.load_state(start)
            for p in base[:17]:tick(p)
            cp=g.save_state()
            for i in range(485):
                g.load_state(cp)
                r0=(3,9,24,63)[i%4]
                a,b=(max(-128,min(127,x+rng.randint(-r0,r0))) for x in center)
                u,v=base[17][1:]
                x,y=base[18][1:]
                if name=="positive":u,v=a,b
                else:x,y=a,b
                c=cam if i%3 else rng.randrange(3)
                tick((0,u,v))
                tick((0,x,y))
                tick((c,*base[19][1:]))
                for p in base[20:]:tick(p)
                if r("action")!=G["WALK"]:continue
                q=steer(rng.randrange(-6300,-5530)-r("faceAngle[1]"))
                tick(q)
                if r("action")!=G["WALK"]:continue
                wp=g.save_state()
                heading=r("faceAngle[1]")
                for h in range(-7520,-7370,8):
                    g.load_state(wp)
                    p=steer(h-heading,8)
                    tick(p)
                    if r("action")!=G["WALK"]:continue
                    tick((0,0,-120))
                    if r("action")!=G["DECEL"] or not -7600<=r("faceAngle[1]")<=-7290:continue
                    key=K["state"](r,floors)
                    if key in seen or key[2]>4067:continue
                    seen.add(key)
                    print(len(seen),name,u,v,x,y,c,3627,*key,*q[1:],*p[1:],file=f)
            f.flush()
            print(name,len(seen),flush=True)

def east(out):
    path=S["paths"]()["fast44"][:25]+[(0,*a) for a in runpy.run_path(str(D.parent/"rear-walk"/"alternatives.py"))["EAST"][:20]]
    g.load_state(start)
    for p in path:tick(p)
    root=g.save_state()
    seen=set()
    with open(out,"w") as f:
        for n in range(5,12):
            for goal in range(1300,5500,25):
                g.load_state(root)
                seq=[]
                for i in range(n-1):
                    p=steer((goal if i<n-2 else 3110)-r("faceAngle[1]"))
                    tick(p)
                    seq.append(p)
                    if r("action")!=G["WALK"]:break
                if r("action")!=G["WALK"]:continue
                cp=g.save_state()
                for h in range(1096,1161,6):
                    g.load_state(cp)
                    p=steer(h-r("faceAngle[1]"),8)
                    tick(p)
                    if r("action")!=G["WALK"]:continue
                    tick((0,0,-120))
                    if r("action")!=G["DECEL"] or not 1096<=r("faceAngle[1]")<=1160:continue
                    key=K["state"](r,floors)
                    if key in seen or key[2]>4067:continue
                    seen.add(key)
                    print(len(seen),"east",n,goal,h,*p[1:],3630+n,*key,file=f)
            f.flush()
            print(n,len(seen))

def replay():
    J=runpy.run_path(str(D/"into-1194.py"))
    change=J["from_air"]
    def walk(name,u,v,x,y,cam,px,py,a,b):
        p=S["paths"]()[name][:40]
        p[17]=(0,u,v)
        p[18]=(0,x,y)
        p[19]=(cam,*p[19][1:])
        return p+[(0,px,py),(8,a,b),(0,0,-120)]
    def late(name,x,y,cam,px,py,a,b):
        return walk(name,*S["paths"]()[name][17][1:],x,y,cam,px,py,a,b)
    def old():
        p=S["paths"]()["short"][:41]
        p[17]=(0,34,2)
        p[19]=(1,*p[19][1:])
        return p+[(8,-41,-114),(0,0,-120)]
    reset=S["paths"]()["fast44"][:22]
    reset[17]=(0,-28,-117)
    reset.extend([(8,11,-39),(0,0,-120)])
    eastpath=S["paths"]()["fast44"][:25]+[(0,*a) for a in runpy.run_path(str(D.parent/"rear-walk"/"alternatives.py"))["EAST"][:20]]
    eastpath.extend([(0,58,-41),(0,29,-25),(0,126,-127),(0,37,-44),(0,19,-31),(8,14,-47),(0,0,-120)])
    cases=[
        ("east",eastpath,23,-329.983795,1148,1136),
        ("side",walk("side",-17,-118,-10,-102,0,-58,-120,-58,-126),42,320.866242,13025,1009),
        ("turn",change("fast44",3621,(-78,-80),(-36,-118)),42,320.883850,13061,997),
        ("near",walk("positive",-110,-13,-18,-127,0,-72,-128,-79,-121),50,308.441437,8036,997),
        ("exit",walk("short",5,-27,13,95,2,-61,-123,-76,-127),50,308.554779,8070,997),
        ("angle",late("near44",49,50,2,-127,-69,-40,-112),60,294.878784,8583,997),
        ("branch",late("short",84,-79,2,-57,-118,-82,-125),50,310.837341,8101,997),
        ("direct",old(),43,315.814758,12990,997),
        ("skip",change("fast44",3624,(-126,44),(-15,-57)),39,323.883850,11589,1001),
        ("quick",change("quick",3602,(118,-59),(0,-120)),36,340.791473,15514,0),
        ("reset",reset,37,340.776733,15514,0),
    ]
    other,of=S["start"](movie,False)
    root=other.save_state()
    for name,seq,n,speed,yaw,wall in cases:
        logs=[]
        for held in (True,False):
            game=g if held else other
            game.load_state(start if held else root)
            read=lambda k:game.read("gMarioState."+k)
            gate=None
            log=[]
            turns=[]
            for k in range(3585,3750):
                prev=read("forwardVel")
                S["tick"](game,seq[k-3585] if k-3585<len(seq) else N,held)
                x,y,z=read("pos")
                v=read("forwardVel")
                h=read("faceAngle[1]")
                act=read("action")
                if gate is None:
                    if not(act==G["DECEL"] and -6869<=x<=-5845 and y>-4600 and z<=4067):continue
                    gate=k
                t=k-gate+1
                events=S["ENTRY"]["pushes"](game)
                walls=tuple(e["surface"]+683 for e in events)
                assert not any(a["surface"]+683==903 and b["surface"]+683 in (1034,1038)
                               and a["to"]==b["from"] for a,b in zip(events,events[1:]))
                state=(k,t,x,y,z,v,h,(floors if held else of).get(read("floor")),act,walls)
                log.append(state)
                if prev*v<0 and walls:turns.append((k,walls[-1],h))
                if held and t in (1,n,n+1):print(name,state)
                if t==n:assert abs(v-speed)<.00001 and h==yaw
                if t==n+1:
                    if wall:assert prev*v<0 and walls[-1]==wall
                    else:assert prev*v>0
                    if name=="exit":assert (x,z,h)==(-1635.7685546875,-3339.455078125,2322)
                    if name=="east":assert h==14366
                if name=="east" and k==3663:
                    assert turns[:2]==[(3659,1136,14366),(3663,1063,-6526)]
                if act!=G["DECEL"] or abs(v)<275 or t==84:break
            assert len(log)>n
            if held:print(name,turns)
            logs.append(log)
        assert logs[0]==logs[1]

if __name__=="__main__":
    if len(sys.argv)==2:
        replay()
    elif len(sys.argv)==3:
        out=Path(sys.argv[2])
        out.mkdir(parents=True,exist_ok=True)
        batch(out/"aim")
        tune(out/"tune")
        east(out/"east")
    else:
        raise ValueError("Expected movie and optionally an output directory.")

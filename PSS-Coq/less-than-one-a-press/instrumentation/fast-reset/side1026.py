"""JP replay and searches for the bend at 1026. See side1026.md."""
import runpy,sys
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

def angled(out):
    seen=set()
    fast=S["paths"]()["fast44"]
    with open(out,"w") as f:
        for camera in (0,3609,3612,3616,3618,3621,3623,3624):
            g.load_state(start)
            for i,p in enumerate(fast[:40],3585):
                tick((2 if i==camera else p[0],p[1],p[2]))
            if r("action")!=G["WALK"]:continue
            cp=g.save_state()
            for pen in range(-6144,-4130,64):
                g.load_state(cp)
                prev=steer(pen-r("faceAngle[1]"))
                tick(prev)
                if r("action")!=G["WALK"]:continue
                wp=g.save_state()
                h=r("faceAngle[1]")
                cam=r("area.camera.yaw")
                for a in angles:
                    face=wrap(a+cam)
                    if abs(wrap(face-h))>2048 or not (-5800<=face<=-5400 or -7800<=face<=-6390):continue
                    g.load_state(wp)
                    tick((8,*sticks[a]))
                    if r("action")!=G["WALK"]:continue
                    tick((0,0,-120))
                    if r("action")!=G["DECEL"] or r("faceAngle[1]")!=face:continue
                    key=K["state"](r,floors)
                    if key in seen:continue
                    seen.add(key)
                    print(len(seen),"aim",camera,*prev[1:],*sticks[a],3627,*key,file=f)
            f.flush()
            print(camera,len(seen))

def entries():
    for x,y in ((-17,-118),(-12,-83),(61,-71),(97,-114),(-98,126),(-33,-76)):
        g.load_state(start)
        for p in F[:17]+[(0,x,y)]+F[18:22]:tick(p)
        cp=g.save_state()
        for phase in (0,1,2,3):
            for aim in ((0,) if phase==0 else (-8192,8192,-1100,1100)):
                g.load_state(cp)
                for _ in range(phase):tick(steer(aim))
                if r("action") not in (G["WALK"],G["LAND"]):continue
                air=g.save_state()
                for offset in range(-6144,6145,768):
                    g.load_state(air)
                    if K["attack"](r,tick,0,(0,0),offset):
                        yield x,y,phase,aim,offset,g.save_state()

def generate(out):
    seen=set()
    with open(out,"w") as f:
        for x,y,phase,aim,offset,cp in entries():
            for d in (-8192,8192):
                g.load_state(cp)
                for n in range(1,7):
                    if r("forwardVel")>-350:break
                    wp=g.save_state()
                    for last in (-8192,-1300,-300,300,1300,8192):
                        g.load_state(wp)
                        tick(steer(last,8))
                        if r("action")!=G["WALK"]:continue
                        tick((0,0,-120))
                        if r("action")!=G["DECEL"] or r("forwardVel")>=-349:continue
                        key=K["state"](r,floors)
                        if key in seen:continue
                        seen.add(key)
                        print(len(seen),"jump",x,y,phase,aim,offset,3621+phase+n,*key,d,n,last,file=f)
                    g.load_state(wp)
                    tick(steer(d))
                    if r("action")!=G["WALK"]:break
            f.flush()
    print(len(seen))

def jump(x,y,phase,aim,offset,d,n,last):
    g.load_state(start)
    path=[]
    def add(p=N):
        tick(p)
        path.append(p)
    for p in F[:17]+[(0,x,y)]+F[18:22]:add(p)
    for i in range(phase):add(steer(aim))
    ok=K["attack"](r,add,0,(0,0),offset)
    assert ok
    for i in range(n-1):add(steer(d))
    add(steer(last,8))
    add((0,0,-120))
    return path

def replay():
    J=runpy.run_path(str(D/"into-1194.py"))
    change=J["from_air"]
    def aim(a,b):
        return S["paths"]()["fast44"][:40]+[(0,*a),(8,*b),(0,0,-120)]
    cases=[
        ("close",change("close",3626,(-38,-88),(-38,-88)),78,-275.951355,-24915,1041),
        ("wide",J["walk"](40,(-59,-122),(-75,-125)),76,286.88385,-11255,0),
        ("east",change("east",3621,(-21,-51),(-31,-76)),68,-293.529938,-18269,1041),
        ("fastfloor",J["walk"](40,(-53,-115),(-45,-128),(-8,-105)),59,302.783844,4418,0),
        ("first",change("fast44",3626,(-28,-98),(-28,-98)),51,-311.88385,-10274,1201),
        ("angle",aim((-78,-127),(-87,-126)),59,303.88385,31814,1026),
        ("turn",aim((-78,-127),(-82,-127)),72,-290.88385,-23740,1041),
        ("floor",aim((-78,-127),(-76,-120)),99,263.88385,-16729,0),
        ("skip",aim((-78,-127),(-69,-122)),67,-295.88385,-18422,1045),
        ("later",aim((-75,-127),(-68,-100)),78,284.88385,6803,0),
        ("kicknear",jump(-17,-118,0,0,768,-8192,1,1300),61,307.430542,-4196,0),
        ("kickfast",jump(61,-71,0,0,-2304,-8192,1,8192),51,316.72644,21564,0),
        ("kickbend",jump(-98,126,1,-8192,6144,8192,6,-300),65,-288.457397,1326,1026)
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
            touched=set()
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
                touched.update(walls)
                assert not any(a["surface"]+683==903 and b["surface"]+683 in (1034,1038)
                               and a["to"]==b["from"] for a,b in zip(events,events[1:]))
                t=k-gate+1
                state=(k,t,x,y,z,v,h,(floors if held else of).get(read("floor")),act,walls)
                log.append(state)
                if old*v<0 and walls:turns.append(walls[-1])
                if held and (t in (1,n) or (old*v<0 and walls and walls[-1] in (1201,1026,1184,1041,1045,1189))):
                    print(name,state)
                if t==n:
                    assert abs(v-velocity)<.001 and h==yaw and (not wall or old*v<0 and walls[-1]==wall)
                    if held:print(name,"contacts through target",sorted(touched.intersection({1014,1201,1026,1184})))
                    if name in ("close","wide"):
                        assert {1014,1201}<=touched and not touched.intersection({1026,1184})
                    if name=="wide":
                        assert turns[-4:]==[1201,1192,1042,1188] and state[7]==1514
                    if name=="east":
                        assert not touched.intersection({1014,1201,1026,1184})
                        assert walls[-2:]==(1045,1041)
                    if name=="kicknear":
                        assert turns[-4:]==[1008,1199,1194,1188]
                    if name in ("floor","fastfloor"):
                        assert state[7]==1514
                    if name=="close":
                        assert turns[-5:]==[1201,1192,1038,1191,1041]
                        assert (x,z)==(1352.4940185546875,-5180.46484375)
                    found=True
                if act!=G["DECEL"] or abs(v)<255 or t==110:break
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
        angled(out/"walk")
        generate(out/"lip-jump")
    else:
        raise ValueError("Expected movie and optionally an output directory.")

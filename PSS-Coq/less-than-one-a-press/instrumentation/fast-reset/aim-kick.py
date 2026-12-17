"""JP comparison of C-up with and without a jump kick. See aim-kick.md."""
from pathlib import Path
from math import cos,sin,tau
from collections import Counter

import runpy,sys
from bisect import bisect
D = Path(__file__).resolve().parent
A = runpy.run_path(str(D/"aim-control.py"))
S,wrap,walk,W = [A[k] for k in ("S","wrap","WALK","W")]
g,floors = S["start"](Path(sys.argv[1]),True)
tick = lambda p=A["N"]: S["tick"](g,p,True)
r = lambda k:g.read("gMarioState."+k)
for p in A["FAST"]: tick(p)
sticks = W["sticks"](g)
angles = sorted(sticks)
root=g.save_state()
def steer(delta):
    a = wrap(r("faceAngle[1]")+delta-r("area.camera.yaw"))
    i = bisect(angles,a)
    nearest = min(angles[i-1],angles[i%len(angles)],key=lambda t:abs(wrap(t-a)))
    return (0,*sticks[nearest])

def obs():
    return tuple(round(x,3) for x in [*r("pos"),r("forwardVel")])+(r("faceAngle[1]"),hex(r("action")),floors.get(r("floor")))

def test(h):
    launch=obs()
    flown=[]
    sq=[]
    for j in range(19):
        a = tau*(32768+h-r("area.camera.yaw"))/65536
        p = (0x4008 if j==0 else 0,round(112*sin(a)),round(-112*cos(a))) if j<11 else (0,0,0)
        sq.append(p)
        tick(p)
        flown.append(obs())
    return launch,flown,sq

targets=[12878,18735,18416]
rows={}
# Turn in one direction and then reverse once. Skip repeated input histories.
for v in [-2048]+list(range(-2035,2048,187))+[2048]:
    for n0 in [26,4,5,6,7,8,9,10,11,12,13,14,15,16,17]:
        for d in [-1,1]:
            g.load_state(root)
            pads=[]
            for j in range(34):
                p=steer(v if j==0 else d*8192*(1 if j<n0 else -1))
                tick(p)
                pads.append(p)
                if r("action")!=walk:break
                h0,cam=r("faceAngle[1]"),r("area.camera.yaw")
                for h in list(targets)+([h0] if  abs(h0)<=8192 and r("pos[2]")>4067 else []):
                    if h!=h0 and (abs(wrap(h-h0))>2048 or wrap(h-cam) not in sticks):continue
                    cp=g.save_state()
                    more=[]
                    if h!=h0:
                        more=[(0,*sticks[wrap(h-cam)])]
                        tick(more[0])
                    if r("action")==walk and r("faceAngle[1]")==h:
                        path=tuple(pads+more)
                        if path not in rows:
                            launch,flown,sq=test(h)
                            rows[path]=(h,launch,flown,sq)
                    g.load_state(cp)

def mouth(a):
    return -6869<=a[0]<=-5845 and a[1]>-4600 and a[2]<=4067 and a[3]<-310

def branch(pads):
    result=[]
    for p in pads:
        tick(p)
        result.append(obs())
    return result

for h in targets:
    fs=[(l,f) for yaw,l,f,sq in rows.values() if yaw==h]
    assert all(a[4]==h and a[3]<-310 and not mouth(a) for l,f in fs for a in f[:11])
    assert all(f[10][5]=="0x4000471" for l,f in fs)
    print(h,len(fs),"max westward",max(l[0]-f[10][0] for l,f in fs))

air=unique=other=0
outcomes=Counter()
lost={h:0 for h in targets}
for path,(h,l,f,sq) in rows.items():
    crossing=next((j for j,a in enumerate(f) if mouth(a) and a[4]==h and a[5]=="0x18008ac"),None)
    detail=h==-6144 and len(path)==19 and path[0]==(0,-26,-123)
    if h not in targets:
        other+=1
    if crossing is None and h not in targets:
        continue
    g.load_state(root)
    for pad in path:
        tick(pad)
    assert obs()==l
    cp=g.save_state()
    plain=branch([(8,*sq[0][1:])]+sq[1:])
    if crossing is None:
        lost[h]+=not any(a[4]==h and a[3]<-310 for a in plain[:11])
        continue
    air+=1
    unique+=not any(mouth(a) and a[4]==h for a in plain)
    land=next((j for j,a in enumerate(f) if a[5]=="0x4000471"),None)
    if land is not None and land+2<len(f):
        g.load_state(cp)
        again=branch(sq[:land]+[(8,*sq[land][1:])]+sq[land+1:land+3])
        outcomes[(again[-2][5],again[-1][5],abs(again[-1][3])>310,again==f[:land+3])]+=1
    if detail:
        example=tuple(A["FAST"])+path+tuple(sq[:6])
        print("prefix",path,"kick",sq[:6])
        print("C-up",plain[:6],"B+C-up",f[:6])
        for b in (0x4000,0x4008):
            g.load_state(cp)
            for j,pad in enumerate(sq[:6]):
                tick((b,*pad[1:]) if j==0 else (8,*pad[1:]) if j==3 and b==0x4008 else pad)
                a=obs()
                print(hex(b),3626+j,a,g.read("gCameraMovementFlags")&8192,r("input")&16)
                assert a==f[j]
        assert f[3][5]=="0x4000471" and f[5][3]>-100
print("other",other,"air",air,"C-up missed same fast heading",unique)
print("second C-up at landing",outcomes)
print("C-up lacked heading for first eleven",lost)

# Replay the identical example sticks and extra buttons with no A.
g,floors=S["start"](Path(sys.argv[1]),False)
for n,pad in enumerate(example,3585):
    S["tick"](g,pad,False)
    if n>=3626:
        print("A up",n,obs())
    if n==3627:
        assert r("action")==0x00800457 and r("faceAngle[1]")==-6144
    if n==3629:
        assert r("action")==0x00840452 and abs(r("forwardVel"))<100

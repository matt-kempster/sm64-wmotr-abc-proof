"""Vary air control and walking timing on the fast 982 return. See bend-inputs.md."""
import runpy,sys
from pathlib import Path
S=runpy.run_path(str(Path(__file__).resolve().parent.parent/"air-1044/starts.py"))
E=S['E']
F=S['paths']()['fast44']
movie=Path(sys.argv[1])
held=True
g,floors=S['start'](movie,held)
def tick(p=(0,0,0)):
    S['tick'](g,p,held)
def r(k):
    return g.read('gMarioState.'+k)
def obs():
    return (*r('pos'),r('forwardVel'),r('faceAngle[1]'),floors.get(r('floor')),hex(r('action')),r('actionState'),r('actionArg'),r('area.camera.yaw'),r('vel[1]'))
from bisect import bisect
W=runpy.run_path(str(Path(__file__).resolve().parent.parent/"rear-walk/walk.py"))
wrap=W["wrap"]
sticks=W["sticks"](g)
ang=sorted(sticks)
def steer(delta,b):
    a=wrap(r("faceAngle[1]")+delta-r("area.camera.yaw"))
    i=bisect(ang,a)
    z=min(ang[i-1],ang[i%len(ang)],key=lambda t:abs(wrap(a-t)))
    return (b,*sticks[z])

from random import Random
from collections import Counter
import json
def generate(out):
    rng=Random(12011026)
    root=g.save_state()
    seen=set()
    land=set()
    stats=Counter()
    with out.open("w") as rows,out.with_suffix(".jsonl").open("w") as pads:
        for j in range(1400):
            path=F[:22]
            if j%2 and j>1:
                a=rng.randrange(-88,-20)
                path[:15]=[(0,a,-117)]*15
                path[14]=(0,a+rng.randrange(-14,15),rng.randrange(-128,-92))
            path[17]=(0,-58,-117) if j==0 else (0,rng.randrange(-126,90),rng.randrange(-128,-54))
            if j%3==2:path[16]=(0,rng.randrange(-121,24),rng.randrange(-128,-90))
            g.load_state(root)
            for p in path: tick(p)
            if r('pos[2]')!=6475 or r('action')!=E['LAND'] or r("forwardVel")>=-376:continue
            key=(r('pos[0]'),r("forwardVel"),r('area.camera.yaw'))
            if key in land:continue
            land.add(key)
            cp=g.save_state()
            for n in (1,2,3,5,6):
                g.load_state(cp)
                moves=[]
                for k in range(n-1):
                    d= -8192 if n==5 or (n==6 and k) else rng.randrange(-1350,-300) if n==6 else rng.randrange(-1680,1681)
                    p=steer(d,0)
                    tick(p)
                    moves.append(p)
                if n>1 and r("action")!=0x4000440:continue
                wp=g.save_state()
                for d in [-8192,8192]+[rng.randrange(-2047,2048) for _ in range(6)]:
                    g.load_state(wp)
                    p=steer(d,8)
                    tick(p)
                    if r("action")!=0x4000440 or r('actionState')!=1 or r('actionArg')!=0:continue
                    x,y,z,v,_,floor=obs()[:6]
                    if z!=6475 or (x,v) in seen:continue
                    tick((0,0,-120))
                    if r('action')!=E['DECEL'] or r("faceAngle[1]")!=0 or r("forwardVel")>=-368:continue
                    print(len(seen),x,y,z,v,0,floor,file=rows)
                    print(json.dumps(path+moves+[p]),file=pads)
                    seen.add((x,v))
                    stats[n]+=1
            if len(land)%100==0:
                rows.flush()
                pads.flush()
                print(j,len(land),stats,flush=True)
    print("final",len(land),stats)
def exact(out):
    root=g.save_state()
    seen=set()
    with out.open("w") as rows,out.with_suffix(".jsonl").open("w") as pads:
        for b,j in [(0,19)]+[(b,j) for b in (1,2) for j in range(18,22)]:
            path=F[:22]
            path[17]=(0,-58,-117)
            path[j]=(b,*path[j][1:])
            g.load_state(root)
            for p in path:tick(p)
            if r('action')!=E['LAND']: continue
            wp=g.save_state()
            for d in range(-2048,2050,4):
                g.load_state(wp)
                p=steer(d,8)
                tick(p)
                if r("action")!=0x4000440 or r('actionState')!=1 or r('actionArg')!=0:continue
                x,y,z,v,_,floor=obs()[:6]
                if z!=6475 or (x,v) in seen or v!=-383.69781494140625: continue
                tick((0,0,-120))
                if r('action')!=E['DECEL'] or r("faceAngle[1]")!=0:continue
                print(len(seen),x,y,z,v,0,floor,file=rows)
                print(json.dumps(path+[p]),file=pads)
                seen.add((x,v))
            print("exact",b,j,len(seen))
if len(sys.argv)>2:
    if len(sys.argv)>3:exact(Path(sys.argv[2]))
    else:generate(Path(sys.argv[2]))

def trials():
    for i,early,changes,walk in (
        (3,None,{17:(-58,-117)},[(13,-60)]),
        (193,None,{17:(-58,-117)},[(12,-43)]),
        (136,None,{17:(-58,-117)},[(10,-61)]),
        (77,None,{16:(-18,-92),17:(-53,-115)},[(19,-85)]),
        (7562,-33,{14:(-44,-115),16:(-24,-119),17:(43,-65)},[(13,-53)]),
        (14233,None,{16:(1,-122),17:(-14,-98)},[(-23,-120)]),
        (32577,None,{17:(-10,-125)},[(-11,-118),(-123,-121),(-119,-97),(-128,-86),(-113,-62),(-48,-123)]),
        (5087,-49,{14:(-41,-125),16:(13,-103),17:(-4,-94)},[(-114,-122)]),
    ):
        path=F[:22]
        if early is not None:path[:14]=[(0,early,-117)]*14
        for j,p in changes.items():path[j]=(0,*p)
        yield i,path+[(0,*p) for p in walk[:-1]]+[(8,*walk[-1])]

def replay():
    cp=g.save_state()
    checks={}
    for i,path in trials():
        g.load_state(cp)
        for p in path:tick(p)
        for k in range(1,110):
            old=r("forwardVel")
            tick((0,0,-120) if k==1 else (0,0,0))
            events=S["ENTRY"]["pushes"](g)
            turns=tuple(p["surface"]+683 for p in events)
            assert not any(a["surface"]+683==903 and b["surface"]+683 in (1034,1038)
                       and a["to"]==b["from"] for a,b in zip(events,events[1:]))
            v=r("forwardVel")
            t=3584+len(path)+k
            state=(*obs()[:7],turns)
            checks[i,t]=state
            if held and (old*v<0 or k in (67,69)):
                print(i,t,k,state)
            if r("action")!=E["DECEL"] or abs(v)<280:break
    return checks

if len(sys.argv)==2:
    on=replay()
    assert on[193,3661][:5]==(-1468.375732421875,-2849.99462890625,-5323.43701171875,329.69781494140625,18402)
    assert on[32577,3683][3:5]==(307.28082275390625,15956)
    assert on[7562,3661][3:5]==(328.85626220703125,18402)
    held=False
    g,floors=S['start'](movie,held)
    assert on==replay()
    print("matched",len(on))

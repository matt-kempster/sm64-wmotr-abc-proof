"""Vary air control and walking timing on the fast 982 return. See fast1205.md."""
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
    root=g.save_state()
    rng=Random(12051008)
    seen=set()
    land=set()
    stats=Counter()
    with out.open("w") as rows,out.with_suffix(".jsonl").open("w") as pads:
        for j in range(850):
            path=F[:22]
            if j%5==1:
                path[:15]=[(0,rng.randrange(-70,-12),-117)]*15
            if j%3:path[17]=(0,rng.randrange(-66,29),rng.randrange(-128,-90))
            if j%3!=1:path[16]=(0,rng.randrange(-65,23),rng.randrange(-128,-94))
            if j%4==2:path[18]=(0,rng.randrange(-127,66),rng.randrange(-128,0))
            if j%5==3:path[19]=(2,*path[19][1:])
            if j==0:path[17]=(0,-5,-121)
            g.load_state(root)
            for p in path:tick(p)
            if r("action")!=E["LAND"] or r("pos[2]")!=6475 or r("forwardVel")>=-380:continue
            key=(r("pos[0]"),r("forwardVel"),r("area.camera.yaw"))
            if key in land:continue
            land.add(key)
            cp=g.save_state()
            for n in (1,4,5,6):
                g.load_state(cp)
                moves=[]
                for k in range(n-1):
                    delta=(-8192 if k>0 or n<6 else rng.randrange(-1750,-230))
                    p=steer(delta,0)
                    tick(p)
                    moves.append(p)
                if n!=1 and r("action")!=0x4000440:continue
                wp=g.save_state()
                for d in [-8192,8192]+[rng.randrange(-2047,2048) for _ in range(8 if n==5 else 3)]:
                    g.load_state(wp)
                    p=steer(d,8)
                    tick(p)
                    if r("action")!=0x4000440 or r('actionState')!=1 or r('actionArg')!=0:continue
                    x,y,z,v,_,floor=obs()[:6]
                    if z!=6475 or (x,v) in seen:continue
                    tick((0,0,-120))
                    if r('action')!=E['DECEL'] or r("faceAngle[1]")!=0: continue
                    print(len(seen),x,y,z,v,0,floor,file=rows)
                    print(json.dumps(path+moves+[p]),file=pads)
                    seen.add((x,v))
                    stats[n]+=1
            if len(land)%200==0:print(j,len(land),stats,flush=True)
    print("final",len(land),stats)
if len(sys.argv)>2:generate(Path(sys.argv[2]))

def trials():
    # Prefix overrides by sample. All listed walks end with a C-up press.
    for i,base,changes,walk in (
        (37430,-30,{3599:(-22,-105),3602:(63,-86)},
         [(-12,-116),(-128,-124),(-127,-102),(-127,-84),(-119,-64),(-50,-121)]),
        (24808,-79,{3599:(-90,-93),3602:(27,-73)},[(-19,-128),(8,-33)]),
        (25817,-69,{3599:(-55,-105),3602:(68,-97)},[(8,-77),(11,-38),(-7,-128)]),
        (2563,None,{3601:(-56,-96),3602:(26,-120),3603:(-77,-43)},
         [(-9,-103),(-114,-116),(-110,-93),(-113,-79),(-123,-70),(26,-53)]),
        (75,None,{3601:(9,-97),3604:(-6,-5)},[(16,-47)]),
        (15911,None,{3601:(10,-105),3602:(-11,-122),3603:(-124,-60)},
         [(-7,-128),(-114,-120),(-119,-104),(-126,-91),(-127,-75),(-67,-128)]),
        (789,None,{3601:(-5,-118),3604:(-6,-5)},
         [(-102,-128),(-105,-109),(-123,-106),(-125,-89),(-122,-71)]),
    ):
        path=F[:22]
        if base is not None:path[:14]=[(0,base,-117)]*14
        for j,p in changes.items():path[j-3585]=(2 if j==3604 else 0,*p)
        yield i,path+[(0,*p) for p in walk[:-1]]+[(8,*walk[-1])]

def replay():
    cp=g.save_state()
    results={}
    for i,path in trials():
        g.load_state(cp)
        for p in path:tick(p)
        if held: print(i,"start",obs()[:7])
        for k in range(1,66):
            prev=r('forwardVel')
            tick((0,0,-120) if k==1 else (0,0,0))
            w=tuple(p["surface"]+683 for p in S["ENTRY"]["pushes"](g))
            assert 1195 not in w and 1205 not in w
            assert r("action")==E["DECEL"]
            t=3584+len(path)+k
            state=(*obs()[:7],w)
            results[i,k]=state
            if held and (prev*r("forwardVel")<0 or 45<=k<=48):
                print(i,t,k,state)
    return results

if len(sys.argv)==2:
    on=replay()
    assert on[37430,46][3:5]==(-331.5069274902344,1532)
    assert on[789,45][3:5]==(-334.3839416503906,1532)
    assert on[25817,45][3:5]==(-332.50750732421875,9468)
    assert on[75,46][3:5]==(-337.7831726074219,9468)
    assert on[24808,45][-1][-1]==on[15911,46][-1][-1]==1008
    held=False
    g,floors=S["start"](movie,held)
    assert replay()==on
    print("matched",len(on))

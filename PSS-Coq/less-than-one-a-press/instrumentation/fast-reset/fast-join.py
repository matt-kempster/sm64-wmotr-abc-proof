"""JP controller inputs for the rear sidestep and 1189. See fast-join.md."""
import runpy,sys
from collections import Counter
from bisect import bisect
from random import Random
from pathlib import Path
S=runpy.run_path(str(Path(__file__).resolve().parent.parent/"air-1044/starts.py"))
E=S['E']
F=S['paths']()['fast44']
movie=Path(sys.argv[1])

def replay(movie,held):
    g,floors=S['start'](movie,held)
    def tick(p=(0,0,0)):
        S['tick'](g,p,held)
    def r(k):
        return g.read('gMarioState.'+k)
    cp=g.save_state()
    results={}
    for name,x,moves in (
        ("fast",None,[(-26,-123)]),
        ("other",None,[(11,-39)]),
        ("left",None,[(11,-39)]),
        ("west",None,[(-114,-120),(-123,-107),(-128,-92),(-124,-73),(-78,-120)]),
        ("six",None,[(-12,-127),(-101,-99),(-92,-75),(-124,-83),(-127,-69),(-44,-117)]),
        ("early",-72,[(-108,-122),(-121,-112),(-116,-89),(-127,-80),(-76,-125)]),
        ("negative",-69,[(-22,-127)]),
        ("positive",-49,[(25,-66)]),
        ("tuned",-49,[(-128,-128)]),
    ):
        g.load_state(cp)
        path=F[:22] if x is None else [(0,x,-117)]*15+F[15:22]
        if name=='tuned':path[14]=(0,-41,-113)
        if name=='left':path[19]=(2,*path[19][1:])
        path=path+[(0,u,v) for u,v in moves[:-1]]+[(8,*moves[-1])]
        for p in path:tick(p)
        assert r("actionState")==1 and r("actionArg")==0 and r("pos[2]")==6475
        records=[]
        for j in range(1,130):
            prev=r('forwardVel')
            tick((0,0,-120) if j==1 else (0,0,0))
            events=S["ENTRY"]["pushes"](g)
            w=tuple(p["surface"]+683 for p in events)
            k=3584+len(path)+j
            v,h=r("forwardVel"),r("faceAngle[1]")
            assert not any(a["surface"]+683==903 and b["surface"]+683 in (1034,1038)
                           and a["to"]==b["from"] for a,b in zip(events,events[1:]))
            event=(k,v,h,*r("pos"),floors.get(r("floor")),r("action"),w)
            records.append(event)
            if j==7:
                print(name,held,"gate",event)
            if prev*v<0 and held: print(name,"turn",event)
            if r("action")!=E["DECEL"] or abs(v)<260: break
        results[name]=records
    return results


if len(sys.argv)==2:
    on=replay(movie,True)
    off=replay(movie,False)
    assert on==off
    best=on["tuned"][81]
    assert best[:3]==(3689,300.31494140625,-5792) and best[-1][-1]==1189
    assert on["tuned"][6][1]==-375.31494140625
    assert on["left"][6][1]==on["other"][6][1]==-376.783966064453125
    assert on["left"][29][-1][-1]==1135 and on["other"][30][-1][-1]==1139
    sys.exit(0)

mode,output=sys.argv[2],Path(sys.argv[3])
assert mode in ("batch","tune")
held=True
g,floors=S['start'](movie,held)
def tick(p=(0,0,0)):
    S['tick'](g,p,held)
def r(k):
    return g.read('gMarioState.'+k)
def obs():
    return (*r('pos'),r('forwardVel'),r('faceAngle[1]'),floors.get(r('floor')),hex(r('action')),r('actionState'),r('actionArg'),r('area.camera.yaw'),r('vel[1]'))
W=runpy.run_path(str(Path(__file__).resolve().parent.parent/"rear-walk/walk.py"))
wrap=W["wrap"]
sticks=W["sticks"](g)
ang=sorted(sticks)
def steer(delta,b):
    a=wrap(r("faceAngle[1]")+delta-r("area.camera.yaw"))
    i=bisect(ang,a)
    z=min(ang[i-1],ang[i%len(ang)],key=lambda t:abs(wrap(a-t)))
    return (b,*sticks[z])

root=g.save_state()
def prefixes():
    yield "base",tuple(F[:22])
    rng=Random(9821055)
    for _ in range(80):
        sh=list(F[:14]);rng.shuffle(sh)
        yield "mix",tuple(sh+F[14:22])
    for x in range(-16,-129,-1):
        yield "air",tuple([(0,x,-117)]*15+F[15:22])
    for x in range(-128,128,4):
        yield "late",tuple(F[:17]+[(0,x,-117)]+F[18:22])
def batch(output):
    seen=set()
    tags=Counter()
    results=[]
    landed={}
    for name,path in prefixes():
        g.load_state(root)
        for p in path: tick(p)
        if r('pos[2]')!=6475 or r('action')!=E['LAND'] or r("forwardVel")>=-377: continue
        if obs() in landed:continue
        landed[obs()]=name
        cp=g.save_state()
        for n in (1,5,6):
            g.load_state(cp)
            moves=[]
            for i in range(n-1):
                p=steer(-8192 if n!=6 or i else -800,0)
                tick(p)
                moves.append(p)
            if n!=1 and r("action")!=0x4000440:continue
            wp=g.save_state()
            for d in range(-2048,2049,256):
                g.load_state(wp)
                p=steer(d,8)
                tick(p)
                if r('action')!=0x4000440 or r('actionState')!=1 or r('actionArg')!=0:continue
                mark=obs()
                if mark[:4] in seen:continue
                seen.add(mark[:4])
                tick((0,0,-120))
                if r('action')!=E['DECEL'] or r("faceAngle[1]")!=0 or r("forwardVel")>=-370: continue
                for _ in range(6): tick()
                x,y,z,v=obs()[:4]
                if x<-6869 or x>-5845 or z>4067 or y<=-4600 or v>=-365 or r('action')!=E['DECEL']:continue
                tags[(n,name)]+=1
                results.append((name,n,path+tuple(moves)+(p,),mark,obs()))
        if len(landed)%50==0:print("landing",len(landed),len(results),flush=True)
    print("landings",len(landed),Counter(landed.values()),len(results),tags)
    with output.open("w") as rows,output.with_suffix(".txt").open("w") as f:
        for j,(name,n,pads,mark,gate) in enumerate(results):
            print(j,*mark[:4],0,mark[5],file=rows)
            print((name,n,pads,mark,gate),file=f)
    for n in (1,5,6):
        arr=[r for r in results if r[1]==n]
        if arr:
            print(n,"strongest",min(v[-1][3] for v in arr),"exact",sum(v[-1][3]==-376.783966064453125 for v in arr),"range",min(v[-2][0] for v in arr),max(v[-2][0] for v in arr))

if mode=="batch":
    batch(output)
    sys.exit(0)
for _ in range(14): tick((0,-49,-117))
cp=g.save_state()
rows=[]
for x in range(-56,-30):
  for y in (-128,-126,-123,-121,-118,-117,-115,-113,-109,-101,-99):
    g.load_state(cp)
    tick((0,x,y))
    for p in F[15:22]:tick(p)
    wp=g.save_state()
    for u,w in [(-128,-128),(-22,-127),(25,-66)]:
        g.load_state(wp)
        tick((8,u,w))
        if r("actionState")==1 and r("actionArg")==0 and r("forwardVel")<-382.28775:
            rows.append((x,y,u,w,*obs()[:4]))
with output.open("w") as stream:
    for j,(x,y,u,w,X,Y,Z,V) in enumerate(rows):
        print(j,X,Y,Z,V,0,1795,file=stream)
with output.with_suffix(".json").open("w") as stream:
    import json
    json.dump(rows,stream)
print(len(rows))

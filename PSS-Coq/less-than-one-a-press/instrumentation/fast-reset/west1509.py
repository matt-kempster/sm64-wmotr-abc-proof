"""Controller-only tests around the 1184 return. JP on both A histories."""
from pathlib import Path
import sys
from random import Random
from collections import Counter
from argparse import ArgumentParser
from math import hypot
from functools import lru_cache

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from controller_starts import Z
from turn_before_drop import tick, CENTER, UP, MOVE, _driver, WALK
from front1191 import routes
from fixed_r import start
from movement1512 import advance
from fixed_returns import route
from steer1026 import brief, EVENTS, cases
from controller_transitions import alternatives, MOTION, WIDTH

ROOT=Path("build/pss-tyler")
OUT=ROOT/"west1509"
# Keep the seven JP replays usable without any generated tables.
PICKS={
    (103392,10498,3713):{3602:(0,-20,-84),3603:(0,4,-65),3625:(0,-121,-47),3626:(UP,-87,-126),3627:MOVE},
    (100688,10498,3713):{3625:(0,-123,-103),3626:(UP,-87,-126),3627:MOVE},
    (2379,19976,3718):{3602:(0,-79,39),3625:(0,-11,126),3626:(UP,-50,-120),3627:MOVE},
    (104202,18177,3713):{3601:(0,-18,-118),3603:(0,20,-94),3604:(2,-6,-5),
        3621:(0,-120,60),3626:(UP,-57,-127),3627:MOVE},
    (100793,26880,3722):{3602:(0,7,-127),3603:(0,-79,16),3625:(0,122,115),
        3626:(0,-37,17),3627:(UP,-23,-128),3628:MOVE},
    (25478,35139,3683):{3601:(0,-18,-117),3602:(0,-32,-106),3603:(0,71,54),3604:(2,-6,-5),
        3607:(0,6,-88),3608:(0,-122,-77),3609:(0,-110,-31),3610:(0,-87,-50),
        3611:(0,-87,-56),3612:(UP,9,-61),3613:MOVE},
    (105399,21249,3714):{3601:(0,-48,-114),3603:(0,-14,20),3604:(1,-6,-5),3621:(0,5,68),
        3626:(UP,-45,-127),3627:MOVE},
}
EXPECTED={
    103392:(1509,23310,1403.735,-5576.769,-275.629),
    100688:(1509,23310,1404.793,-5573.993,-275.884),
    2379:(1509,23671,1522.292,-5451.718,-257.108),
    104202:(1509,23332,1405.136,-5574.231,-275.783),
    100793:(1509,-1426,1502.682,-5472.568,265.366),
    25478:(1504,20476,829.367,-5858.878,-304.648),
    105399:(1653,-12120,932.711,-5589.858,273.210),
}

def named(b,k,target):
    edits=PICKS[b,k,target]
    path=_driver()["S"]["paths"]()["close" if b==2379 else "fast44"]
    return dict(enumerate(path[:max(edits)-3584],3585))|edits

def seeds(movie,count):
    """Vary the approach to the first walk without editing game state."""
    g,s=start(movie,True,False)
    read=lambda k:g.read("gMarioState."+k)
    jump=routes()["direct"][:22]
    for p in jump[:15]:tick(g,p,True)
    root=g.save_state()
    seen=set()
    rng=Random(11841509)
    xy=rng.randint
    OUT.mkdir(parents=True,exist_ok=True)
    stats=Counter()
    with (OUT/"seeds").open("w") as f,(OUT/"paths").open("w") as h:
        for i in range(count):
            g.load_state(root)
            path=jump[:]
            if i%2:path[16]=(0,xy(-65,20),xy(-128,-86))
            if i%3:path[17]=(0,xy(-100,75),xy(-128,-61))
            if i%4:path[18]=(0,xy(-128,103),xy(-128,90))
            if i%5==4:path[19]=(2,*path[19][1:])
            for p in path[15:]:tick(g,p,True)
            if read("pos[2]")!=6475 or read("forwardVel")>=-380:continue
            stats["landing"]+=1
            for j in range(7):
                if j:
                    p=(0,xy(-128,-81),xy(-128,-25)) if j>1 else (0,xy(-128,65),xy(-128,-55))
                    path.append(p)
                    tick(g,p,True)
                    if read("action")!=WALK:break
                if read("floor.normal.y")<.99999 or read("pos[1]")!=-4587:break
                fields=(3584+len(path),*read("pos"),read("forwardVel"),read("faceAngle[1]"),
                        s[read("floor")],read("area.camera.yaw"))
                if fields in seen:continue
                seen.add(fields)
                stats[j]+=1
                print(len(seen),*fields,file=f)
                print("rear",*(n for p in path for n in p),file=h)
            if i%1000==0:print(i,stats,flush=True)
    print(len(seen),stats)

def bends(movie,count):
    """Try the later turn via 770 on walking prefixes near the lip."""
    g,s=start(movie,True,False)
    read=lambda k:g.read("gMarioState."+k)
    west=dict(cases(False))["west"]
    base=[west[t] for t in range(3585,3626)]
    for p in base[:15]:tick(g,p,True)
    root=g.save_state()
    seen=set()
    rng=Random(7701184)
    xy=rng.randint
    OUT.mkdir(parents=True,exist_ok=True)
    stats=Counter()
    with (OUT/"bends").open("w") as f,(OUT/"walks").open("w") as h:
        for i in range(count):
            g.load_state(root)
            path=base[:]
            if i%2:path[16]=(0,xy(-65,20),xy(-128,-86))
            if i%3:path[17]=(0,xy(-100,75),xy(-128,-61))
            if i%4:path[18]=(0,xy(-128,103),xy(-128,90))
            if i%5==4:path[19]=(xy(1,2),*path[19][1:])
            if i%7:path[xy(22,40)]=(0,xy(-128,127),xy(-128,127))
            if i%3==1:path.pop()
            if i%4==2:path.append((0,xy(-128,127),xy(-128,127)))
            for p in path[15:]:tick(g,p,True)
            if read("action")!=WALK or read("forwardVel")>=-346:continue
            if read("floor.normal.y")<.99999 or read("pos[1]")!=-4587:continue
            fields=(3584+len(path),*read("pos"),read("forwardVel"),read("faceAngle[1]"),
                    s[read("floor")],read("area.camera.yaw"))
            if fields in seen:continue
            seen.add(fields)
            stats[len(path)]+=1
            print(len(seen),*fields,file=f)
            print("bend",*(n for p in path for n in p),file=h)
    print(len(seen),stats)

@lru_cache(maxsize=16)
def pads(b,k):
    if b==11:
        _,name,a,z,x,y,*_= (ROOT/"fixed-r/held.pads").read_text().splitlines()[k-1].split()
        return route(name,int(a),int(z),int(x),int(y))
    if b==10:
        c,*xy=map(int,(ROOT/"bend1200/sticks").read_text().splitlines()[k-1].split())
        path=_driver()["S"]["paths"]()["fast44"][:38]
        path[19]=(c,*path[19][1:])
        path.extend([(0,x,y) for x,y in zip(xy[::2],xy[1::2])])
        path[-1]=(UP,*path[-1][1:])
        return dict(enumerate(path+[MOVE],3585))
    src,offset=(OUT,10001) if b>10000 else (ROOT/"drop-direction",13)
    key="paths"
    if b>100000:offset,key=100001,"walks"
    _,*row=(src/key).read_text().splitlines()[b-offset].split()
    path=list(zip(*[iter(map(int,row))]*3))
    return dict(enumerate(path+[(UP,k//256-128,k%256-128),MOVE],3585))

def menu(g,s,held,path,saves,trace,turns,target):
    lock=max(path)-1
    late={target-1,target}
    for t,w in turns:
        if w in (1184,1189,1190,1191) and t<=target:late.add(t)
    for name,tests in [("lock",[lock-1,lock,lock+1]),("late",sorted(late))]:
        tally=Counter()
        for first in tests:
            for kind,side,seq in alternatives(path.get(first,CENTER)):
                g.load_state(saves[first])
                flags={"tests"}
                for t in range(first,target+4):
                    p=advance(g,s,seq[t-first] if t-first<len(seq) else path.get(t,CENTER),held)
                    if p is None:
                        flags.add("exit")
                        break
                    if any(p[key]!=trace[t][key] for key in MOTION):flags.add("motion")
                    flags.update(EVENTS.intersection(p["events"]))
                    if t>=3658 and abs(p["speed"])>=306:
                        if p["vx"]<0 and p["floor"]==1509:flags.add("west306")
                        if not p["first"] and not p["request"]:flags.add("control")
                tally.update(flags)
        assert tally["tests"]==WIDTH*len(tests)
        print("menu",name,tests,dict(sorted(tally.items())),flush=True)

def replay(movie,rows,compare,local):
    for fixed in (False,True):
        tests=[r for r in rows if fixed==(r[0]==11)]
        if not tests:continue
        for held in (True,False):
            g,s=start(movie,held,fixed)
            cp=g.save_state()
            for b,k,target in tests:
                g.load_state(cp)
                path=named(b,k,target) if local else pads(b,k)
                turns=[]
                events=set()
                prev=None
                saves={}
                trace={}
                for t in range(3585,target+12):
                    if compare and (t>=3658 or max(path)-2<=t<=max(path)):
                        saves[t]=g.save_state()
                    p=advance(g,s,path.get(t,CENTER),held)
                    if p is None:break
                    trace[t]=p
                    events.update(EVENTS.intersection(p["events"]))
                    if t>max(path) and p["speed"]*prev["speed"]<0:
                        turns.append((t,p["wall"]))
                    if (t==target or (p["floor"]==1509 and t<target) or t in (max(path),max(path)-1)
                        or (turns and turns[-1][0]==t and turns[-1][1] in (1184,1189,1190))):
                        print(b,k,held,t,*brief(p),flush=True)
                    prev=p
                print(b,k,held,turns,sorted(events),flush=True)
                if local:
                    floor,yaw,x,z,speed=EXPECTED[b]
                    q=trace[target]
                    assert (q["floor"],q["yaw"])==(floor,yaw)
                    assert hypot(q["x"]-x,q["z"]-z)<.001 and abs(q["speed"]-speed)<.001
                    assert (1184 in [w for t,w in turns if t<=target])==(floor==1509)
                    assert not events,events
                    if b in (100688,104202):
                        t = 3708 if b==100688 else 3707
                        start1037 = trace[t]
                        assert start1037["wall"]==1037 and trace[3711]["wall"]==(1190 if b==100688 else 1189)
                        assert start1037["yaw"]==trace[3710]["yaw"]==(20576 if b==100688 else 20554)
                        assert start1037["x"]+start1037["z"] < -4500
                        print("1037",b,held,t,*brief(start1037),
                              "sum",start1037["x"]+start1037["z"],flush=True)
                if compare:menu(g,s,held,path,saves,trace,turns,target)

def summarize(file):
    best={}
    totals=Counter()
    def consider(key,cost):
        totals[key]+=1
        if key not in best or cost<best[key][0]:best[key]=cost,row
    for row in file.open():
        *values,path=row.split()
        b,k,t,x,y,z,s,a,f,w,last,p,v,pair,vx,vz=map(float,values)
        if pair:consider("pair",-abs(s))
        if w==-1:consider("drop",hypot(x-921.32,z+5599.14))
        if w<0 or vx>=0:continue
        d=hypot(x-1221.522,z+5667.026)
        if abs(s)>=304 and vx< -260:consider("fastWest",d)
        if f!=1509:continue
        if v:consider("order "+path,-abs(s))
        for mode in ["all"]+(["via"] if v else [])+(["again"] if v and p>=2 else []):
            consider(mode+"Velocity",vx)
            consider(mode+"Speed",-abs(s))
            consider(mode+"Dist",d)
            if abs(s)>=275:consider(mode+"275Dist",d)
            if abs(s)>=280:consider(mode+"280Dist",d)
            if abs(s)>=300:consider(mode+"300Dist",d)
            if abs(s)>=306:consider(mode+"306Dist",d)
    for key,(cost,row) in sorted(best.items()):
        print(key,totals[key],round(cost,5),row.rstrip())

def pound(movie):
    path=named(105399,21249,3714)
    for held in (True,False):
        g,s=start(movie,held,False)
        for n in range(3585,3731):
            p=advance(g,s,path.get(n,(Z,0,0) if n==3715 else CENTER),held)
            assert p and EVENTS.isdisjoint(p["events"])
            if n==3714:assert p["action"]=="freefall" and p["speed"]>273
            if n in (3714,3715,3730):print(n,held,brief(p))
        assert p["action"]=="ground pound land" and p["floor"]==1033 and p["speed"]==0


def handoffs(movie):
    """Check the two position bounds and the separate lookup-angle condition."""
    attempts=Counter()
    best=None
    highest=largest=float("-inf")
    for name in ("handoffA","handoffB","handoffR"):
        with (OUT/name).open() as table:
            for row in table:
                b,k,t,x,z,s,h,n,w,v,yaw=map(float,row.split())
                assert v*s<0 and w in (1189,1190)
                attempts[name]+=1
                attempts["total"]+=1
                largest=max(largest,x+z)
                highest=max(highest,12*x+11*z)
                attempts["tight"]+=12*x+11*z > -44577
                attempts["yaw"]+=(25135<=h<=25150 if s>0 else -7633<=h<=-7618)
                if x+z > -4254:
                    assert s>0 and w==1190 and h<25135
                    attempts["sum"]+=1
                    if best is None or h>best[0]:
                        best=(h,int(b),int(k))
    print(attempts,largest,highest,best)
    assert best==(24019,11,11697)
    path=route("batch1-243",3616,3625,-121,-59)
    for held in (True,False):
        g,s=start(movie,held,True)
        seen=False
        last=0
        for t in range(3585,3721):
            p=advance(g,s,path.get(t,CENTER),held)
            assert p and EVENTS.isdisjoint(p["events"])
            if p["wall"]==1184 and p["speed"]*last<0:seen=True
            last=p["speed"]
            if t in (3713,3714,3717,3719):print(t,held,brief(p))
            if t==3714:
                assert seen and p["wall"]==1037 and p["yaw"]==24019
                assert p["x"]+p["z"]>-4254 and 12*p["x"]+11*p["z"]<=-44577
            if t==3717:assert p["wall"]==1190 and p["yaw"]==19867


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--seed",type=int)
    ap.add_argument("--bend",type=int)
    ap.add_argument("--test",nargs=3,type=int,action="append")
    ap.add_argument("--menu",action="store_true")
    ap.add_argument("--named",action="store_true")
    ap.add_argument("--summary",type=Path)
    ap.add_argument("--handoff",action="store_true")
    a=ap.parse_args()
    if a.handoff:handoffs(a.movie)
    if a.seed:seeds(a.movie,a.seed)
    if a.bend:bends(a.movie,a.bend)
    if a.named:replay(a.movie,list(PICKS),a.menu,True)
    if a.named:pound(a.movie)
    if a.test:replay(a.movie,a.test,a.menu,False)
    if a.summary:summarize(a.summary)

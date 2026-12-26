"""Joint JP flight, bend and C-up search after floor 982. Only pad changes.
Use Kieran's fast44 entry and nim's T11 endpoint. See sweep1184.md.
"""
import argparse
from collections import Counter
from math import sin,cos,pi
from pathlib import Path
from random import Random
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from controller_starts import _driver,tick,UP,MOVE,CENTER
from joint3603 import WALK,EVENTS
from movement1512 import advance
from steer1026 import brief

OUT=Path("build/pss-tyler/sweep1184")

def flight(f,i,rng):
    path=list(f[:22])
    if i:
        mode=i%4
        x=rng.randint(-78,-14)
        if mode==0:
            path[:15]=[(0,x,rng.randint(-128,-98))]*15
        if mode==1:
            path[:14]=[(0,rng.randint(-42,-14),rng.randint(-128,-114)) for _ in range(14)]
        if mode==2:
            j=rng.randrange(1,15)
            path[:j]=[(0,x,-117)]*j
            path[j:15]=[(0,rng.randint(-76,-4),-117)]*(15-j)
        if mode==3:
            path[:15]=[(0,-15,-120)]*15
            j=rng.randrange(15)
            path[j]=(0,rng.randint(-128,80),rng.randint(-127,-30))
        if i%3:path[14]=(0,rng.randint(-100,60),rng.randint(-128,-79))
        if i%5:path[17]=(0,rng.randint(-90,70),rng.randint(-128,-69))
        if i%7:path[18]=(0,rng.randint(-121,105),rng.randint(-128,28))
        if i%3!=1:path[19]=(rng.randrange(3),*path[19][1:])
    return path

def generate(movie,count,mirror):
    OUT.mkdir(exist_ok=True,parents=True)
    S=_driver()["S"]
    g,s=S["start"](movie,True)
    f=S["paths"]()["fast44"]
    read=lambda k:g.read("gMarioState."+k)
    cp=g.save_state()
    rng=Random(35851184)
    stats=Counter()
    seen=set()
    prefix="east-" if mirror else ""
    with (OUT/(prefix+"seeds")).open("w") as out,(OUT/(prefix+"paths")).open("w") as pads:
        for i in range(count):
            g.load_state(cp)
            start=flight(f,i,rng)
            for p in start:tick(g,p,True)
            if read("action")!=S["E"]["LAND"] or read("forwardVel")>=-376 or read("pos[2]")!=6475:continue
            stats["land"]+=1
            rear=g.save_state()
            for sign in ((3,4,5) if mirror else (-1,1)):
                path=start[:]
                g.load_state(rear)
                adjust=rng.choice([0,0,0,1,2,3,13,14,15,16,17,18])
                corner = rng.choice([0,0,0,0,2,3,4,5]) if mirror else 0
                for j in range((2*sign+23) if mirror else 22):
                    sample=(2*sign+18<=j<=2*sign+22) if mirror else j in (0,4,5,18,19,20,21)
                    if sample and read("floor.normal.y")>.9998477 and abs(read("pos[1]")+4587)<.01:
                        state=(3606+j,*read("pos"),read("forwardVel"),read("faceAngle[1]"),s[read("floor")],read("area.camera.yaw"))
                        if state not in seen:
                            seen.add(state)
                            stats[sign*j]+=1
                            print(len(seen),*state,file=out)
                            print(*(k for pad in path for k in pad),file=pads)
                    if j==((2*sign+22) if mirror else 21):break
                    if mirror:
                        offset=-1 if j<sign else 1
                        delta=offset*(rng.randint(0,2048) if j+1==corner or j+1==2*sign+adjust else 8192)
                    else:
                        delta=sign*(8192 if j+1!=adjust else rng.randint(-750,1950))
                    a=(read("faceAngle[1]")-read("area.camera.yaw")+delta)*pi/32768
                    p=(0,round(118*sin(a)),round(-118*cos(a)))
                    path.append(p)
                    tick(g,p,True)
                    if read("action")!=WALK:break
            if i%250==0:print(i,stats,flush=True)
    print(count,len(seen),stats,flush=True)

def tuned(movie,count):
    """Keep fast44's speed through the landing and bias the turn east."""
    from bisect import bisect_left
    S=_driver()["S"]
    g,s=S["start"](movie,True)
    base=S["paths"]()["fast44"][:22]
    base[19]=(1,*base[19][1:])
    read=lambda k:g.read("gMarioState."+k)
    for pad in base:tick(g,pad,True)
    cp=g.save_state()
    table=[tuple(map(int,l.split())) for l in (OUT.parent/"joint3603"/"angles").read_text().splitlines()]
    angles=[v[0] for v in table]
    seen=set()
    rng=Random(16156832)
    keep=Counter()
    with (OUT/"tune-seeds").open("w") as out,(OUT/"tune-paths").open("w") as pads:
        for i in range(count):
            g.load_state(cp)
            path=list(base)
            t=rng.randint(-900,1950)
            u=(rng.randint(1600,2500) if i%3 else rng.randint(900,4100))-t
            angle_changes={3:t,5:u}
            if i%4==2:angle_changes[4]=angle_changes.pop(5)
            if i%4==3:angle_changes[1]=rng.randint(-1700,750)
            if i%6==0:angle_changes[rng.randint(18,26)]=rng.randint(-1600,1880)
            for j in range(30):
                if j>=24 and read("floor.normal.y")>.9998477 and abs(read("pos[1]")+4587)<.01:
                    state=(3606+j,*read("pos"),read("forwardVel"),read("faceAngle[1]"),s[read("floor")],read("area.camera.yaw"))
                    if state not in seen and -6100<state[1]<-5280 and 3920<state[3]<4300:
                        seen.add(state)
                        keep[j]+=1
                        print(len(seen),*state,file=out)
                        print(*(k for pad in path for k in pad),file=pads)
                delta=angle_changes.get(j,-8192 if j<3 else 8192)
                a=(read("faceAngle[1]")-read("area.camera.yaw")+delta+32768)%65536-32768
                ix=bisect_left(angles,a)%len(table)
                x,y=table[ix][1:]
                p=(0,x,y)
                path.append(p)
                tick(g,p,True)
                if read("action")!=WALK:break
    print(count,len(seen),keep)

# Row IDs, last C-up stick, target sample and JP endpoint on either A history.
CASES={
    "short":("tune-",19,19,-37,3702,1509,30007,1446.897,-5370.498,-286.184),
    "first":("east-",1615,13,-16,3702,1509,30012,1445.423,-5373.796,-285.992),
    "bank":("tune-",2803,-61,126,3694,1507,-1241,1736.435,-6078.121,294.184),
    "left":("",21015,-108,-122,3716,1509,23305,1406.377,-5586.870,-271.850),
    "near":("",19368,-100,-126,3713,1509,23310,1403.715,-5576.813,-275.627),
    "fast":("",7605,-12,-127,3674,1509,8508,1221.518,-5667.028,316.587),
    "drop":("",16526,-101,-126,3708,1653,26792,956.560,-5556.374,-280.270),
}
def make_pads():
    return {label:list(map(int,(OUT/(pre+"paths")).read_text().splitlines()[k-1].split()))
            for label,(pre,k,*_) in CASES.items()}

def summarize(prefix):
    rows=[line.split() for line in (OUT/(prefix+"best")).read_text().splitlines()]
    for key in sorted(set(r[0] for r in rows)):
        print(*min((r for r in rows if r[0]==key),key=lambda r:(float(r[1]),int(r[2]))))

def replay(movie,tests,prefix,named,menu):
    from controller_transitions import alternatives,MOTION
    if named:
        records={name:list(map(int,data.split())) for name,data in
                 (row.split(maxsplit=1) for row in HERE.joinpath("sweep1184.pads").read_text().splitlines())}
        tests=[(label,v[2],v[3],v[4]) for label,v in CASES.items()]
    else:
        records={k:list(map(int,line.split())) for k,line in
                 enumerate((OUT/(prefix+"paths")).read_text().splitlines(),1)}
    for held in (True,False):
        g,s=_driver()["S"]["start"](movie,held)
        cp=g.save_state()
        for k,x,y,t in tests:
            g.load_state(cp)
            line=iter(records[k])
            path=list(zip(line,line,line))+[(UP,x,y),MOVE]
            print("inputs",k,x,y,t,held,path,flush=True)
            assert not any(p[0]&0x8000 for p in path)
            def control(j):return path[j-3585] if j-3585<len(path) else CENTER
            lock=3583+len(path)
            walls=[]
            trace={}
            saves={}
            events=set()
            for j in range(3585,t+12):
                if menu and (lock-1<=j<=lock+1 or 3660<=j<=t):saves[j]=g.save_state()
                v=advance(g,s,control(j),held)
                if not v:break
                trace[j]=v
                if j>=3585+len(path) and trace[j-1]["speed"]*v["speed"]<0:walls.append((j,v["wall"]))
                if j in (lock,lock+1) or j in range(t-1,t+3) or v["floor"]==1509 or 1184 in v["pushes"] or 1190 in v["pushes"]:
                    print("obs",k,x,y,held,j,*brief(v),flush=True)
                events.update(EVENTS.intersection(v["events"]))
            print("end",walls,sorted(events),flush=True)
            if named:
                _,_,_,_,_,floor,yaw,X,N,speed=CASES[k]
                v=trace[t]
                assert (v["floor"],v["yaw"])==(floor,yaw)
                assert max(abs(v["x"]-X),abs(v["z"]-N),abs(v["speed"]-speed))<.001
                assert any(w==1184 and j<t for j,w in walls)
                assert not events
            if not menu:continue
            late={t,t-1}|{j for j,w in walls if w in (1184,1190,1191,1189) and j<=t}
            for tag,checkpoints in (("lock",[lock-1,lock,lock+1]),("late",sorted(late))):
                tally=Counter()
                for first in checkpoints:
                    for family,label,seq in alternatives(control(first)):
                        g.load_state(saves[first])
                        flags={"trials"}
                        for j in range(first,t+4):
                            p=advance(g,s,seq[j-first] if j-first<len(seq) else control(j),held)
                            if not p:
                                flags.add("exit")
                                break
                            flags.update(EVENTS.intersection(p["events"]))
                            if any(p[a]!=trace[j][a] for a in MOTION):flags.add("motion")
                            if j>=3660 and abs(p["speed"])>=306:
                                if p["floor"]==1509 and p["vx"]<0:flags.add("west306")
                                if "air" in p["events"]:flags.add("air306")
                        tally.update(flags)
                print("menu",tag,k,held,checkpoints,dict(sorted(tally.items())),flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("movie",type=Path)
    ap.add_argument("--generate",type=int)
    ap.add_argument("--test",type=int,nargs=4,action="append")
    ap.add_argument("--mirror",action="store_true")
    ap.add_argument("--tune",action="store_true")
    ap.add_argument("--named",action="store_true")
    ap.add_argument("--menu",action="store_true")
    ap.add_argument("--summary",action="store_true")
    a=ap.parse_args()
    prefix="tune-" if a.tune else "east-" if a.mirror else ""
    if a.summary:summarize(prefix)
    if a.generate:
        if a.tune:tuned(a.movie,a.generate)
        else:generate(a.movie,a.generate,a.mirror)
    if a.test or a.named:replay(a.movie,a.test,prefix,a.named,a.menu)

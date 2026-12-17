"""Controller variations on the fork return via 1184. See fork-kick.md."""
from collections import Counter
from math import sin,cos,tau
from pathlib import Path
import argparse
import runpy

HERE = Path(__file__).resolve().parent
K = runpy.run_path(str(HERE/"kick-return.py"))
J = runpy.run_path(str(HERE.parent/"bypass-1192"/"positive-join.py"))
S, G, N, wrap = (K[k] for k in ("S","G","N","wrap"))
STICKS = K["STICKS"]
B, UP = 0x4000, 8
FORK = S["paths"]()["fork"]


def opening(movie, held=True):
    g, floors = S["start"](movie,held)
    r = lambda k:g.read("gMarioState."+k)
    tick = lambda pad=N:S["tick"](g,pad,held)
    for pad in FORK[:17]:
        tick(pad)
    return g,floors,r,tick


def state(r,floors):
    return (*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors[r("floor")])


def direct(movie,out):
    g,floors,r,tick=opening(movie)
    start=g.save_state()
    seen={}
    count=Counter()
    with out.open("w") as f:
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(start)
                tick((0,x,y))
                for pad in FORK[18:22]:
                    tick(pad)
                pre=g.save_state()
                for i,(_,_,end,*_) in enumerate(J["CASES"]):
                    if i: g.load_state(pre)
                    tick((UP,*end))
                    tick(FORK[-1])
                    count[i,hex(r("action"))]+=1
                    if r("action")!=G["DECEL"] or r("forwardVel")>=-350:
                        continue
                    key=state(r,floors)
                    if key not in seen:
                        seen[key]=i
                        print(len(seen),"direct",3602,x,y,*end,3608,*key,file=f)
                    count[i,"saved" if seen[key]==i else "same"]+=1
            if not x%32:
                print(x,len(seen),count,flush=True)
    print("direct",len(seen),count)

# Seven offsets in yaw units relative to backward plus a centered stick.
OFFSETS = (0,-4096,4096,-8192,8192,None,-14336,14336)
def attack(r,tick,phase,walk,offset):
    for _ in range(phase):
        tick((0,*walk))
    a=r("faceAngle[1]")
    for j in range(11):
        if offset is None:
            q=(0,0)
        else:
            theta=tau*(a+32768+offset-r("area.camera.yaw"))/65536
            q=(round(112*sin(theta)),round(-112*cos(theta)))
        tick(((B|UP) if not j else 0,*q))
        if not j and r("action")!=G["KICK"]:
            return False
    if r("action")!=G["LAND"]:
        return False
    for _ in range(3):
        tick()
    return r("action")==G["LAND"] and r("pos[2]")>4067 and r("forwardVel")<-345


def kicks(movie,out):
    g,floors,r,tick=opening(movie)
    start=g.save_state()
    seen=set()
    count=Counter()
    with out.open("w") as f:
        for row,xy,raw,*_ in J["CASES"]:
            # The first attack replaces the initial walk on 3607.
            for dx in (0,-8,8,-32,24):
                for dy in (0,-8,8,32,96):
                    x,y=xy[0]+dx,xy[1]+dy
                    g.load_state(start)
                    tick((0,x,y))
                    for pad in FORK[18:22]:
                        tick(pad)
                    before=g.save_state()
                    for phase in range(4):
                        for j,offset in enumerate(OFFSETS):
                            g.load_state(before)
                            count["starts"]+=1
                            if not attack(r,tick,phase,raw,offset):
                                continue
                            count["land"]+=1
                            ready=g.save_state()
                            for i,q in enumerate(STICKS):
                                g.load_state(ready)
                                for steps in range(1,7):
                                    if r("pos[2]")<=4067 or r("forwardVel")>=-345:
                                        break
                                    step=g.save_state()
                                    tick((UP,*q))
                                    tick((0,0,-120))
                                    count["attempts"]+=1
                                    if r("action")==G["DECEL"] and r("forwardVel")<-340:
                                        current=state(r,floors)
                                        if current not in seen:
                                            seen.add(current)
                                            print(len(seen),f"{row}:{j}:{i}",phase,x,y,steps,0,
                                                  3621+phase+steps,*current,file=f)
                                    g.load_state(step)
                                    tick((0,*q))
                                    if r("action")!=G["WALK"]:
                                        break
                    f.flush()
            print(row,len(seen),count,flush=True)

def early(movie,held):
    g,floors,r,tick=opening(movie,held)
    start=g.save_state()
    for row,xy,raw,*_ in J["CASES"]:
        for n in range(3602,3608):
            g.load_state(start)
            for k in range(3602,n):
                tick((0,*xy) if k==3602 else FORK[k-3585])
            for j in range(14):
                tick(((B|UP) if not j else 0,0,127 if j<11 else 0))
                if j in (0,1,13):
                    print("early",held,row,n,n+j,hex(r("action")),r("forwardVel"))
                if n in (3602,3603) and j==1:
                    assert r("action")==0x00880456
                if 3604<=n<=3606 and j==1:
                    assert r("action")==0x0C000227 and r("forwardVel")==0
                if n==3607 and j==0:
                    assert r("action")==(G["KICK"] if held else G["PUNCH"])

DIRECT = [
    ((-98,126),3693,(1591.405029,-5312.97998,292.245544,-5792)),
    ((47,-55),3674,(1220.09729,-5667.72998,316.331238,8508)),
    ((38,-22),3679,(2207.576416,-4601.223145,-310.451996,24912)),
]

def verify_direct(movie,held):
    g,floors,r,tick=opening(movie,held)
    base=g.save_state()
    for row,_,raw,*_ in J["CASES"]:
        for xy,end,target in DIRECT:
            g.load_state(base)
            tick((0,*xy))
            for pad in FORK[18:22]:
                tick(pad)
            tick((UP,*raw))
            tick(FORK[-1])
            turns=[]
            for n in range(3609,end+1):
                old=r("forwardVel")
                tick()
                assert r("action")==G["DECEL"]
                walls=[e["surface"]+683 for e in S["ENTRY"]["pushes"](g)]
                assert not any(u==903 and v in (1034,1038) for u,v in zip(walls,walls[1:]))
                if old*r("forwardVel")<0:
                    turns.append((n,walls[-1]))
                if xy==(-98,126) and n==3691:
                    assert floors[r("floor")]==1507
                    assert (r("pos[0]"),r("pos[2]"),r("forwardVel"),r("faceAngle[1]"))==(
                         1897.1754150390625,-5805.82177734375,294.24554443359375,-5792)
            actual=(r("pos[0]"),r("pos[2]"),r("forwardVel"),r("faceAngle[1]"))
            print(held,row,xy,turns,n,actual,floors.get(r("floor")))
            assert all(abs(x-y)<.001 for x,y in zip(actual,target))

KICKS = [
    # Row, fork, 3602, walk count before kick, offset index, stick index,
    # walk count after kick, sample, X, Z, speed, heading.
    (2359,36145,(29,-39),0,5,0,1,3690,196.218002,-6760.962402,287.884949,8508),
    (1916,36145,(69,25),1,5,0,6,3703,1281.354004,-5646.508301,270.312683,8508),
    (2138,36145,(29,-79),1,0,0,1,3688,1210.174316,-5867.345215,307.203705,23410),
    (2149,36145,(29,-79),1,2,0,1,3686,901.091431,-5763.750488,-307.999207,31702),
    (1614,36145,(69,-63),0,7,0,2,3716,1662.173462,-5285.709473,264.775848,-5792),
    (4052,36437,(89,-122),0,7,0,2,3705,225.856873,-6769.621582,276.010559,5434),
    (5267,36437,(65,-122),0,0,1,1,3687,2109.448486,-5234.012695,308.193665,-4196),
]

def replay(movie,held):
    g,floors,r,tick=opening(movie,held)
    base=g.save_state()
    ends={row:raw for row,_,raw,*_ in J["CASES"]}
    for row,prefix,xy,phase,j,i,steps,check,x,z,s,a in KICKS:
        g.load_state(base)
        tick((0,*xy))
        for pad in FORK[18:22]:
            tick(pad)
        ok=attack(r,tick,phase,ends[prefix],OFFSETS[j])
        if not held:
            assert not ok
            print("up",row,hex(r("action")),r("forwardVel"))
            continue
        assert ok
        for k in range(steps):
            tick((UP if k==steps-1 else 0,*STICKS[i]))
        turns=[]
        for n in range(3621+phase+steps,3751):
            old=r("forwardVel")
            tick((0,0,-120) if n==3621+phase+steps else N)
            events=S["ENTRY"]["pushes"](g)
            walls=[e["surface"]+683 for e in events]
            assert not any(u==903 and v in (1034,1038) for u,v in zip(walls,walls[1:]))
            if old*r("forwardVel")<0:
                turns.append((n,walls[-1]))
            if n==check:
                actual=(r("pos[0]"),r("pos[2]"),r("forwardVel"),r("faceAngle[1]"))
                print(row,turns,n,actual,floors.get(r("floor")),flush=True)
                assert all(abs(t-u)<.001 for t,u in zip((x,z,s,a),actual))
            if r("action")!=G["DECEL"] or abs(r("forwardVel"))<260:
                break
        print(row,n,turns)
        assert n>=check

def assisted(movie,held):
    """Compare speed and facing changes on the 1189 approach."""
    g,floors,r,tick=opening(movie,held)
    pool=[f"gObjectPool[{i}]" for i in range(240)]
    box,=[o for o in pool if g.read(o+".behavior")==g.address("bhvExclamationBox")
          and g.read(o+".oPosX")==-6385 and g.read(o+".oPosZ")==5770]
    star=g.address("bhvSpawnedStar")
    tail=runpy.run_path(str(HERE.parent/"lower-t11/verify.py"))["TAILS"]["matched"]
    for pad in [(0,-98,126),*FORK[18:22],(8,-76,-51),FORK[23]]:
        tick(pad)
    for _ in range(3609,3692):
        tick()
    assert (r("forwardVel"),r("faceAngle[1]"))==(294.24554443359375,-5792)
    assert floors[r("floor")]==1507
    checkpoint=g.save_state()
    for mask in range(4):
        g.load_state(checkpoint)
        if mask&1:
            g.write("gMarioState.forwardVel",314.1640625)
        if mask&2:
            g.write("gMarioState.faceAngle[1]",-14208)
        for n in range(3692,3696):
            tick()
            events=S["ENTRY"]["pushes"](g)
            pair=any(a["surface"]==220 and b["surface"] in (351,355) and a["to"]==b["from"]
                     for a,b in zip(events,events[1:]))
            assert pair==(mask==3 and n==3695)
        print("assist",held,mask,r("pos"),r("forwardVel"),hex(r("action")))
        if mask!=3:
            continue
        assert [e["surface"]+683 for e in events]==[903,1034]
        assert r("action")==S["E"]["AIR"] and r("forwardVel")==310.1640625
        times={}
        child=None
        for n,pad in enumerate(tail,3696):
            tick(pad)
            if n==3697:
                assert floors[r("floor")]==1033 and r("action")==G["LAND"]
            if g.read(box+".oAction")==3:
                times.setdefault("break",n)
            if "break" in times and child is None:
                kids=[g.address(o) for o in pool if g.read(o+".behavior")==star
                      and g.read(o+".parentObj")==g.address(box)]
                if kids:
                    child,=kids
                    times["spawn"]=n
            if child is not None and r("usedObj")==child and r("action")==0x1904:
                times.setdefault("pickup",n)
        print("result",held,times)
        if held:
            assert times=={"break":3756,"spawn":3765,"pickup":3868}
        else:
            assert not times and g.read(box+".oAction")==2


def previous_finish(movie, held):
    """Retry the earlier facing-only diagnostic for the nearest return."""
    join = runpy.run_path(str(HERE.parent/"bypass-1192"/"positive-join.py"))
    join["CASES"][:] = [
        (13541, (47, -55), (-76, -51), 1220.0972900390625, -5667.72998046875,
         316.33123779296875, 1038)
    ]
    join["verify"](movie, held, held)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--direct",type=Path)
    ap.add_argument("--kicks",type=Path)
    args=ap.parse_args()
    for held in (True,False):
        early(args.movie,held)
        verify_direct(args.movie,held)
        replay(args.movie,held)
        assisted(args.movie,held)
        previous_finish(args.movie,held)
    if args.kicks:
        kicks(args.movie,args.kicks)
    if args.direct:
        direct(args.movie,args.direct)

"""Before the first paired contact with the right arch. See right-entry.md."""
from pathlib import Path
from collections import Counter
import math
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from right_inside import hold,rightpad,advance,tick,check_a,show,B,UP
from rory_arch import air_sticks,CENTER,alternatives
from rory_bounces import aim
from rory_landing import steer
from controller_observe import observe

RIGHT={1661,1662,1663,1667,1670,1671,1675,1676}
AIR="butt slide air"
def step(g,s,pad,held=True):
    p=advance(g,s,pad,held)
    if p: check_a(g,held)
    return p

def describe(p):
    return [*show(p),p["vx"],p["vz"],p["wall"]]

def baseline(m):
    for fast in (True,False):
        g,s=hold(m,True,528,fast=fast)
        tally=Counter()
        best={}
        for n in range(528,535):
            root=g.save_state()
            seqs=[cmd for _,_,cmd in alternatives(CENTER)]
            seqs+=[[(B,x,y)] for _,x,y in air_sticks()]
            for cmd in seqs:
                g.load_state(root)
                post=False
                for j in range(35):
                    pad=cmd[j] if j<len(cmd) else aim(g,0)
                    q=step(g,s,pad)
                    if not q:break
                    post |= bool(RIGHT.intersection(q["pushes"]))
                    if j==0:tally[q["action"]]+=1
                    if post and q["vx"]<0:
                        for tag,value in (("west",-q["vx"]),("down",-q["z"])):
                            if tag not in best or value>best[tag][0]:
                                best[tag]=value,n,cmd,j,describe(q)
                    if q["y"]< -2400:break
            g.load_state(root)
            p=step(g,s,rightpad(n,fast))
            print("base",fast,n,describe(p),flush=True)
        print("baseline",fast,tally,best,flush=True)

def along(g,d=0):
    return steer(g.read("gMarioState.slideYaw")+d,g.read("gMarioState.area.camera.yaw"))

def edge(m):
    tally=Counter()
    best={}
    def choose(tag,key,start,n,pads,q):
        if tag not in best or key>best[tag][0]:
            best[tag]=key,start,n,pads[:],describe(q)
    for fast in (True,False):
        g,s=hold(m,True,513,fast=fast)
        step(g,s,rightpad(513,fast))
        for n in range(514,535):
            base=g.save_state()
            for d in range(-16384,16385,1024):
                g.load_state(base)
                seq=[]
                for j in range(n,536):
                    pad=aim(g,d)
                    if j==n:pad=(B,*pad[1:])
                    seq.append(pad)
                    q=step(g,s,pad)
                    if RIGHT.intersection(q["pushes"]):
                        tally["contact"]+=1
                        if q["vx"]>=0 or q["vz"]>=0:break
                        tally["west"]+=1
                        start=fast,n,d,j
                        choose("west",math.hypot(q["vx"],q["vz"]),start,j,seq,q)
                        cp=g.save_state()
                        for off in range(-12288,12289,2048):
                            g.load_state(cp)
                            path=seq[:]
                            approach=start+(off,)
                            tally["follow"]+=1
                            air=False
                            for k in range(j+1,j+31):
                                path.append(along(g,off))
                                r=step(g,s,path[-1])
                                if not r or r["y"]< -2400 or 894 in r["pushes"]:break
                                if r["action"]==AIR:air=True
                                if r["z"]< -2810:
                                    if r["floor"]==1584:
                                        tally["road"]+=1
                                        choose("road",abs(r["speed"]),approach,k,path,r)
                                        if air:choose("air",abs(r["speed"]),approach,k,path,r)
                                    break
                        break
            g.load_state(base)
            step(g,s,rightpad(n,fast))
            if n%5==4:print("checkpoint",fast,n,tally,flush=True)
    print("edge",tally,best,flush=True)

def roll(m):
    g,s=hold(m,True,462)
    base=g.save_state()
    tally=Counter()
    winners={}
    def add(tag,score,start,seq,p):
        if tag not in winners or score>winners[tag][0]:
            winners[tag]=score,start,seq[:],describe(p)
    for d in range(-18,32,2):
        g.load_state(base)
        for i in range(462,480):
            tick(g,(0,d,127),True)
        dive=g.save_state()
        for x in range(-60,121,20):
            g.load_state(dive)
            for i in range(480,502):
                tick(g,(B if i==480 else 0,x,127),True)
            p=observe(g,s)
            if p["action"]!="freefall land stop" or p["speed"]<90:continue
            if x==0:print("rollout",d,x,describe(p),flush=True)
            key=g.save_state()
            for n in (502,503,505,507):
                g.load_state(key)
                for i in range(502,n):
                    tick(g,(0,0,-120) if i==502 else (UP,0,0),True)
                cp=g.save_state()
                for turn in range(-16384,1,2048):
                    tally["starts"]+=1
                    g.load_state(cp)
                    seq=[]
                    for i in range(n,521):
                        pad=along(g,turn)
                        if i==n:pad=(0x2000 if i==502 else B,*pad[1:])
                        seq.append(pad)
                        p=step(g,s,pad)
                        if not p or p["z"]< -1850 or p["x"]>2350:break
                        if RIGHT.intersection(p["pushes"]):
                            tally["post"]+=1
                            if p["vx"]>=0 or p["vz"]>=0:break
                            tally["west"]+=1
                            start=d,x,n,turn,i
                            add("west",math.hypot(p["vx"],p["vz"]),start,seq,p)
                            if p["z"]> -1650:break
                            s0=g.save_state()
                            for off in range(-12288,12289,2048):
                                g.load_state(s0)
                                path=seq[:]
                                for j in range(i+1,i+32):
                                    pad=along(g,off)
                                    path.append(pad)
                                    q=step(g,s,pad)
                                    if not q or q["y"]< -2400 or 894 in q["pushes"]:break
                                    if q["z"]< -2810:
                                        if q["floor"]==1584:
                                            tally["road"]+=1
                                            add("road",abs(q["speed"]),start+(off,j),path,q)
                                            if q["action"]==AIR:
                                                add("air",abs(q["speed"]),start+(off,j),path,q)
                                        break
                            break
        print("roll",d,tally,{k:v[:2] for k,v in winners.items()},flush=True)
    print("best",winners)

def replay(m):
    for n,d,off,last in ((526,-7168,0,551),(527,-3072,-2048,549)):
        saved=[]
        for held in (True,False):
            g,s=hold(m,held,n,fast=True)
            for i in range(n,last+1):
                if held:
                    pad=aim(g,d) if i<=533 else along(g,off)
                    if i==n:pad=(B,*pad[1:])
                    saved.append(pad)
                else:
                    pad=saved[i-n]
                q=step(g,s,pad,held)
                assert 894 not in q["pushes"]
                if i==533:
                    assert 1662 in q["pushes"] and 1667 not in q["pushes"]
                    assert q["vx"]<0 and q["vz"]<0
                if q["pushes"] or i>=last-4 or i in (n,534):
                    print("route",n,held,i,pad,describe(q),flush=True)
            assert q["floor"]==1584 and q["z"]< -2810
            assert abs(q["speed"]-(84.663353 if n==526 else 89.839218))<.00001
            cp=g.save_state()
            best={}
            tally=Counter()
            for turn in range(-16384,16385,1024):
                for length in (4,8,12,20,32):
                    g.load_state(cp)
                    tags=set()
                    for i in range(1,57):
                        q=step(g,s,aim(g,turn if i<=length else 0),held)
                        if not q or q["y"]< -3100:break
                        if q["vy"]>0:tags.add("bounce")
                        if q["action"]==AIR and i>28:tags.add("late air")
                        if q["floor"] in (1508,1509):
                            tags.add("1508/9")
                            k="near"
                            err=math.hypot(q["x"]-1221.5218505859375,q["z"]+5667.02587890625)
                            if k not in best or err<best[k][0]:
                                best[k]=err,turn,length,i+last,describe(q)
                        tags.update(set(q["events"])&{"pair","box","child","pickup"})
                        if q["action"]==AIR and i>=20 and ("air" not in best or q["speed"]>best["air"][0]):
                            best["air"]=q["speed"],turn,length,i+last,describe(q)
                    tally.update(tags)
            print("later",n,held,tally,best,flush=True)

def crouch(m):
    saved=[]
    for held in (True,False):
        g,s=hold(m,held,462)
        for n in range(462,530):
            if held:
                if n<480:pad=(0,8,127)
                elif n<502:pad=(B if n==480 else 0,0,127)
                else:
                    pad=along(g,-12288 if n<=515 else -2048)
                    if n==502:pad=(0x2000,*pad[1:])
                saved.append(pad)
            else:
                pad=saved[n-462]
            q=step(g,s,pad,held)
            if n>=502:assert 894 not in q["pushes"]
            if n in (501,502,514,515,516,529) or q["pushes"]:
                print("Z",held,n,pad,describe(q),flush=True)
            if n==515:
                assert q["vx"]<0 and q["vz"]<0 and q["pushes"]==[1661]
                root=g.save_state()
        assert q["floor"]==1584 and abs(q["speed"]-100.891769)<.00001
        if not held:continue
        counts=Counter()
        best={}
        for turn in range(2048,16385,1024):
            for length in range(3,13):
                for after in range(-16384,1,2048):
                    g.load_state(root)
                    seq=[]
                    counts["runs"]+=1
                    for i in range(1,25):
                        pad=along(g,turn if i<=length else after)
                        seq.append(pad)
                        p=step(g,s,pad,held)
                        if not p or p["y"]< -2300 or 894 in p["pushes"]:break
                        if p["z"]< -2810:
                            if p["floor"]==1584:
                                counts[p["action"]]+=1
                                if p["action"] not in best or p["speed"]>best[p["action"]][0]:
                                    best[p["action"]]=p["speed"],(turn,length,after),515+i,seq,describe(p)
                            break
        print("follow Z",counts,best,flush=True)
    for label,(v,key,last,pads,end) in best.items():
        g,s=hold(m,False,462)
        for pad in saved[:54]+pads:
            q=step(g,s,pad,False)
        assert describe(q)==end
        print("confirmed",label,last,describe(q))

def tune(m):
    """Keep the fast walking prefix and optimize B through the rail in JP."""
    import random
    rng=random.Random(1662)
    g,s=hold(m,True,526,fast=True)
    cp=g.save_state()
    plan=[-7168]*8+[0]*22
    best=(-1,)
    passed=0
    for trial in range(1801):
        g.load_state(cp)
        angles=plan[:]
        if trial:
            at=rng.randrange(24)
            shift=rng.choice((-1,1))*rng.choice((64,128,256,512,1024,2048,4096))
            for j in range(at,min(at+rng.randint(1,5),30)):
                angles[j]+=shift
        pads=[]
        touched=False
        air=False
        for j,a in enumerate(angles):
            pad=aim(g,a) if not touched or air else along(g,a)
            if not j:pad=B,*pad[1:]
            pads.append(pad)
            p=step(g,s,pad)
            if not p or 894 in p["pushes"]:break
            air=p["action"]==AIR
            if not touched and RIGHT.intersection(p["pushes"]):
                if p["vx"]>=0 or p["vz"]>=0:break
                touched=True
            if j>=10 and not touched:break
            if p["z"] < -2810:
                if touched and air and p["floor"]==1584:
                    passed+=1
                    if p["speed"]>best[0]:
                        best=(p["speed"],526+j,pads,describe(p))
                        plan=angles
                break
    print("tuned",passed,best,flush=True)
    assert best[0]>0
    for h in (True,False):
        g,s=hold(m,h,526,fast=True)
        for j,pad in enumerate(best[2],526):
            p=step(g,s,pad,h)
            if p["pushes"] or p["action"]==AIR:
                print("tuned",h,j,pad,describe(p))
        assert describe(p)==best[-1]
        cp=g.save_state()
        stats=Counter()
        near=1e9
        qbest=None
        for turn in range(-16384,16385,1024):
            for length in (4,8,12,20,32):
                g.load_state(cp)
                tags=set()
                for i in range(1,57):
                    q=step(g,s,aim(g,turn if i<=length else 0),h)
                    if not q or q["y"]< -3100:break
                    if q["vy"]>0:tags.add("bounce")
                    if q["floor"] in (1508,1509):
                        tags.add("1508/9")
                        err=math.hypot(q["x"]-1221.5218505859375,q["z"]+5667.02587890625)
                        if err<near:
                            near=err
                            qbest=turn,length,i+best[1],describe(q)
                    tags.update(set(q["events"])&{"pair","box","child","pickup"})
                stats.update(tags)
        print("follow tuned",h,stats,near,qbest,flush=True)

AIR_XY=[(94,81),(87,88),(82,92),(82,92),(82,93),(72,100),(46,114),(34,118),
        (-118,-32),(-121,11),(-115,42),(-107,62),(-106,62),(-101,70),(-95,79),
        (-89,86),(-83,92),(-75,98),(-68,103),(-61,107),(-57,109),(-54,111),
        (-51,112),(36,117),(31,118),(28,119)]

def air_prefix(m,h):
    g,s=hold(m,h,526,fast=True)
    for i,(x,y) in enumerate(AIR_XY,526):
        q=step(g,s,(B if i==526 else 0,x,y),h)
        if i==533:
            assert q["pushes"]==[1661,1662] and q["vx"]<0
        assert 894 not in q["pushes"]
    assert q["floor"]==1584 and abs(q["speed"]-86.920578)<.00001
    return g,s

def target(m):
    import random
    rng=random.Random(1541)
    g,s=air_prefix(m,True)
    cp=g.save_state()
    plan=[10240]*4+[0]*28
    best=1e6,None
    for j in range(1201):
        g.load_state(cp)
        test=plan[:]
        if j:
            i=rng.randrange(32)
            shift=rng.choice((-1,1))*rng.choice((64,128,256,512,1024,2048,4096,8192,16384))
            for k in range(i,min(i+rng.randint(1,5),32)):
                test[k]+=shift
        pads=[]
        for off in test:
            pad=aim(g,off)
            tick(g,pad,True)
            pads.append(pad)
        q=observe(g,s)
        if q["action"]!=AIR or q["floor"]!=1509 or q["speed"]<90:continue
        err=math.hypot(q["x"]-1221.5218505859375,q["z"]+5667.02587890625)
        if err<best[0]:
            plan=test
            best=err,pads,describe(q)
    print("optimized",best,flush=True)
    extra=[]
    for h in (True,False):
        g,s=air_prefix(m,h)
        prev=None
        for j in range(552,611):
            if j<=583:
                pad=best[1][j-552]
            elif h:
                pad=aim(g,16384 if j<=589 else 0)
                extra.append(pad)
            else:
                pad=extra[j-584]
            p=step(g,s,pad,h)
            assert not (set(p["events"])&{"pair","box","child","pickup"})
            if j==583:assert describe(p)==best[-1]
            if p["action"]!=prev or j in (583,589,610) or p["vy"]>0:
                print("over",h,j,pad,describe(p),p["y"]-p["floorHeight"])
            prev=p["action"]

def winner(m):
    """Replay the two airborne departures without searching or restoring."""
    xy=[(-91,83),(-98,75),(-101,71),(-102,69),(-10,121),
        (-15,121),(-16,121),(-13,121),(-13,121),(7,121),
        (-7,121),(9,121),(0,121),(7,121),(0,121),
        (0,121),(0,121),(0,121),(7,121),(-7,121),
        (-7,121),(-7,121),(-10,121),(0,121),(0,121),
        (0,121),(-10,121),(-12,121),(-13,121),(-51,112),
        (-61,107),(-62,106)]
    path=[(0,x,y) for x,y in xy]
    rows=[]
    for h in (True,False):
        g,s=air_prefix(m,h)
        for n in range(552,611):
            if n>583 and h:
                path.append(aim(g,16384 if n<=589 else 0))
            p=step(g,s,path[n-552],h)
            assert not set(p["events"])&{"pair","box","child","pickup"}
            if h:rows.append(describe(p))
            else:assert rows[n-552]==describe(p)
            if n in (555,563,577,578,579,583,589,590,610):
                print("winner",h,n,describe(p),p["y"]-p["floorHeight"])
            if n==583:
                assert p["floor"]==1509 and p["action"]==AIR and p["yaw"]==-30814
                assert math.hypot(p["x"]-1221.5218505859375,p["z"]+5667.02587890625)<.091

if __name__=="__main__":
    import argparse
    modes={fn.__name__:fn for fn in [baseline,edge,roll,replay,crouch,tune,target,winner]}
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("mode",choices=modes)
    args=ap.parse_args()
    modes[args.mode](args.movie)

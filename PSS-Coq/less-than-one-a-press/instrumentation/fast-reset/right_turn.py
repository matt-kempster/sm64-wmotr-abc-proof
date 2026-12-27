"""Can a west turn after the post hold also get airborne before 894?"""
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from right_ground import pad,pack,branch,hold,rightpad,B

def check(movie,held):
    releases=list(range(535,801,5))+[840,920,1000,1050,1100,1200,1500,2000,2103]
    first=releases[0]
    g,s=hold(movie,held,first,fast=True)
    counts=Counter()
    best={}
    def keep(tag,p,item):
        counts[tag]+=1
        if tag not in best or p["speed"]>best[tag][0]:
            best[tag]=(p["speed"],item,pack(p))
    for n in range(first,releases[-1]+1):
        if n in releases:
            base=g.save_state()
            p=branch(g,s,(B,10,64),held)
            counts[p["action"]]+=1
            start=g.save_state()
            if p["action"]=="butt slide":
                for a in range(-32768,32768,2048):
                    g.load_state(start)
                    for j in range(1,13):
                        q=branch(g,s,pad(g,a),held)
                        if q["action"]!="butt slide":break
                        if q["vx"]<0 and q["vz"]<0:
                            keep("west",q,(n,a,j))
                            turn=g.save_state()
                            for d in range(-12288,12289,2048):
                                g.load_state(turn)
                                air=False
                                hit=False
                                counts["continued"]+=1
                                for k in range(1,31):
                                    t=branch(g,s,pad(g,d),held)
                                    if not t:break
                                    hit=hit or 894 in t["pushes"]
                                    item=(n,a,j,d,k)
                                    if not air and t["action"]=="butt slide air":
                                        air=True
                                        keep("air",t,item)
                                    if t["z"] < -2810:
                                        if not hit and t["floor"]==1584 and t["x"]>1506 and t["y"]>-2400:
                                            keep("cross",t,item)
                                            if air:keep("air cross",t,item)
                                        break
                                    if t["y"] < -2500 or t["x"] < 1240:break
                            break
            g.load_state(base)
        branch(g,s,rightpad(n,True),held)
    print(held,counts,best,flush=True)
    return counts,best

def lip(movie,held,winner=None):
    from right_release import aim
    releases=list(range(535,806,5))+[850,920,1050,1200,1500,2103] if not winner else [winner[0]]
    g,s=hold(movie,held,releases[0],fast=True)
    counts=Counter()
    best={}
    for n in range(releases[0],releases[-1]+1):
        if n in releases:
            base=g.save_state()
            p=branch(g,s,(B,10,64),held)
            start=g.save_state()
            for a in range(-32768,32768,2048) if not winner else [winner[1]]:
                g.load_state(start)
                for j in range(1,13):
                    q=branch(g,s,pad(g,a),held)
                    if q["action"]!="butt slide":break
                    if q["vx"]<0 and q["vz"]<0:
                        turn=g.save_state()
                        counts["west"]+=1
                        for d in range(0,10241,512) if not winner else [winner[2]]:
                            g.load_state(turn)
                            counts["continued"]+=1
                            for k in range(1,28):
                                t=branch(g,s,pad(g,d),held)
                                if not t or 894 in t["pushes"] or t["z"] < -2810:break
                                if t["action"]=="butt slide air":
                                    counts["air"]+=1
                                    takeoff=g.save_state()
                                    for h in (-16384,-8192,0,8192,16384) if not winner else [winner[3]]:
                                        g.load_state(takeoff)
                                        for i in range(1,7):
                                            u=branch(g,s,aim(g,h),held)
                                            if not u or 894 in u["pushes"]:break
                                            if u["z"] < -2810:
                                                if u["floor"]==1584 and u["y"]>-2400:
                                                    tag=u["action"]
                                                    counts[tag]+=1
                                                    if tag not in best or u["speed"]>best[tag][0]:
                                                        best[tag]=(u["speed"],(n,a,d,h),j,k,i,pack(q),pack(t),pack(u))
                                                break
                                    break
                            if winner:print("input",n,a,d,j,pack(q),flush=True)
                        break
            g.load_state(base)
        branch(g,s,rightpad(n,True),held)
    print("lip",held,counts,best,flush=True)
    return best

def refine(movie):
    """Adjust the launch stick, the turn and air steering as one sequence."""
    import random
    from right_release import aim
    rng=random.Random(1662)
    g,s=hold(movie,True,670,fast=True)
    start=670
    seed=[(10,64)]+[24576]*4+[7168]*14+[-8192]*11
    champion=None
    for n in [670,740,2103]:
        for i in range(start,n):branch(g,s,rightpad(i,True),True)
        start=n
        base=g.save_state()
        scores=Counter()
        best=-1
        nearest=1e6
        plan=seed[:]
        for j in range(1301):
            g.load_state(base)
            trial=plan[:]
            if j:
                if rng.random()<0.12:
                    trial[0]=(rng.randint(-127,127),rng.randint(-127,127))
                else:
                    i=rng.randint(1,23)
                    delta=rng.choice([-1,1])*rng.choice([64,128,256,512,1024,2048,4096,8192,16384])
                    for z in range(i,min(i+rng.randint(1,7),len(plan))):trial[z]+=delta
            air=west=False
            raw=[]
            for i,a in enumerate(trial):
                cmd=(B,*a) if i==0 else aim(g,a) if air else pad(g,a)
                raw.append(cmd)
                t=branch(g,s,cmd,True)
                if not t or 894 in t["pushes"]:break
                if not west and t["vx"]<0 and t["vz"]<0 and 1662 in t["pushes"]:
                    west=True
                    scores["turn"]+=1
                if i>=8 and not west:break
                if not air and t["action"]=="butt slide air":
                    if not west:break
                    air=True
                    scores["takeoff"]+=1
                    err=abs(t["x"]-1455)+abs(t["z"]+2530)/15+abs(32768-abs(t["yaw"]))/30
                    if best<0 and err<nearest:
                        plan=trial
                        nearest=err
                if t["z"]<-2810:
                    if west and air and t["floor"]==1584 and t["action"]=="butt slide air":
                        scores["air cross"]+=1
                        if t["speed"]>best:
                            best=t["speed"]
                            plan=trial
                            record=(best,n,raw,pack(t))
                            if not champion or champion[0]<best:champion=record
                    break
        print("refine",n,scores,record if best>0 else nearest,flush=True)
        g.load_state(base)
    v,n,raw,result=champion
    for held in (True,False):
        g,s=hold(movie,held,n,fast=True)
        for i,cmd in enumerate(raw,n):
            q=branch(g,s,cmd,held)
            assert 894 not in q["pushes"]
            if (i==n or 1662 in q["pushes"] or q["action"]=="butt slide air") and held:
                print("winner",i,cmd,pack(q))
        assert pack(q)==result
        follow(g,s,held)

def follow(g,s,held):
    from right_release import aim
    stats=Counter()
    start=g.save_state()
    for d in range(-16384,16385,1024):
        for count in (2,4,6,8,10):
            g.load_state(start)
            tags=set()
            for j in range(56):
                t=branch(g,s,aim(g,d if j<count else 0),held)
                if not t or t["y"] < -3500:break
                if t["vy"]>0 and t["floor"]==1584:tags.add("bounce")
                if t["floor"] in (1508,1509):tags.add("near")
                tags.update(set(t["events"])&{"pair","box","child","pickup"})
            stats.update(tags)
    print("follow",held,stats,flush=True)
    return stats

REPLAYS={
    670: (79.7843246459961, [
        (10,64),(-87,-87),(-85,-90),(-83,-92),(-80,-94),
        (-112,-50),(-115,-42),(-118,-34),(-119,-27),(-120,-22),
        (-121,-16),(-121,-10),(-121,7),(-121,13),(-120,23),
        (-119,26),(-118,32),(-118,34),(-119,28),(100,72),
        (98,74),(82,92),(83,91),(27,119),
    ]),
    740: (78.91388702392578, [
        (-45,-94),(-86,-89),(-78,-96),(-76,-97),(24,-120),
        (-121,-11),(-118,-33),(-119,-30),(-120,-21),(-121,-14),
        (-111,-52),(-119,-26),(-117,-35),(-118,-34),(-118,-33),
        (-119,28),(-113,48),(-118,31),(-83,92),(78,96),
        (121,16),(121,10),(116,41),(80,94),
    ]),
    2103: (78.2442398071289, [
        (8,-63),(-82,-92),(-46,-114),(-33,-118),(-17,-120),
        (-119,28),(-116,40),(-98,-75),(-99,-74),(-119,-29),
        (-120,-22),(-121,-14),(-121,-8),(-121,10),(-121,15),
        (-120,20),(-120,24),(-119,28),(-119,28),(10,121),
        (23,120),(121,-8),(121,-8),(121,12),(121,10),
    ]),
}

def replay(movie):
    """Unbranched from entry through the rail, then compare steering."""
    for n,(speed,pads) in REPLAYS.items():
        traces=[]
        for h in (True,False):
            g,s=hold(movie,h,n,fast=True)
            trace=[]
            turned=air=False
            for i,(x,y) in enumerate(pads,n):
                q=branch(g,s,(B if i==n else 0,x,y),h)
                assert 894 not in q["pushes"] and not set(q["events"])&{"pair","box","child","pickup"}
                turn=1662 in q["pushes"] and q["vx"]<0 and q["vz"]<0
                launch=not air and q["action"]=="butt slide air"
                if turn:assert q["action"]=="butt slide"
                if launch:assert turned
                turned|=turn
                air|=launch
                trace.append(pack(q))
                if h and (i in (n,n+1,n+len(pads)-1) or turn or launch):
                    print("replay",n,i,pack(q),flush=True)
            assert air and q["action"]=="butt slide air" and q["floor"]==1584
            assert q["z"]<-2810 and abs(q["speed"]-speed)<0.00001
            traces.append((trace,follow(g,s,h)))
        assert traces[0]==traces[1]


if __name__=="__main__":
    movie=Path(sys.argv[1])
    if "replay" in sys.argv:
        replay(movie)
        sys.exit(0)
    if "refine" in sys.argv:
        refine(movie)
        sys.exit(0)
    if "lip" in sys.argv:
        best=lip(movie,True)
        for tag,record in best.items():
            assert lip(movie,False,record[1])[tag]==record
        sys.exit(0)
    r=check(movie,True)
    if "both" in sys.argv:
        assert r==check(movie,False)

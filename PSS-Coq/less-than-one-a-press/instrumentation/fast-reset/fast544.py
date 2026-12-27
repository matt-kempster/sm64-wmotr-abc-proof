"""Find higher-speed JP butt slides across the near end of 1050.

Controller input from the window only. Replay exact pads after Kieran's opening.
"""
from collections import Counter
from pathlib import Path
import argparse
import json
import math
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from rory_arch import E,A,enter,check_a
from rory_bounces import aim
from controller_starts import tick,CENTER,B,UP
from movement1512 import advance,observe
from air_landing import describe

OUT=Path("build/pss-tyler/fast544")
OUT.mkdir(exist_ok=True)
BRAKE=0x04000445

def prefix(g,movie,held,first):
    for n,(b,x,y) in E["inputs"](E["pads"](movie)[:first-1],held):
        if n>=462:
            tick(g,(b & ~A,x,y),held)
            check_a(g,held)
    assert n==first-1

def route(d):
    n,x,y,walk,u,v=d
    return [(B if i==n else 0,x,y) for i in range(n,walk)]+[(0,u,v),(UP,0,0)]

def walksets(mode):
    if mode=="coarse":
        for n in (480,478,482,476,484):
            for x in range(-120,-55,4):
                for y in (36,44,52,60,68,76):
                    yield n,x,y,n+22,(-110,-48,-24,-8)
    if mode=="walk":
        for n in (480,481,482):
            for y in range(-120,59,8):
                yield n,-120,y,n+22,range(-110,-27,3)
    if mode=="fine":
        for n in (480,481,482):
            for y in range(-90,71,2):
                yield n,-120,y,n+22,(-110,-75,-64,-52,-40)
    if mode=="wide":
        for n in range(469,490):
            for angle in range(75,166,4):
                yield n,round(-120*math.sin(math.radians(angle))),round(-120*math.cos(math.radians(angle))),n+22,(-110,-32,-8)

def crossing(q):
    if q["action"]!="butt slide air" or q["z"]>=-2810:
        return None
    return "west" if q["x"]<1405 else "road" if q["x"]>=1456 else "between"

def prepare(movie,mode):
    g,s=enter(movie,True)
    checkpoints={}
    sets=list(walksets(mode))
    first=min(n for n,*_ in sets)
    last=max(n for n,*_ in sets)
    prefix(g,movie,True,first)
    for n,(b,x,y) in E["inputs"](E["pads"](movie)[:last],True):
        if n>=first:
            checkpoints[n]=g.save_state()
            tick(g,(b & ~A,x,y),True)
    seen=set()
    starts=[]
    hist=Counter()
    for n,x,y,walk,us in sets:
        g.load_state(checkpoints[n])
        for i in range(n,walk):
            tick(g,(B if i==n else 0,x,y),True)
        cp=g.save_state()
        for u in us:
            g.load_state(cp)
            hist["trials"]+=1
            tick(g,(0,u,127),True)
            tick(g,(UP,0,0),True)
            if g.read("gMarioState.action")!=BRAKE:
                continue
            key=(*g.read("gMarioState.pos"),g.read("gMarioState.forwardVel"),g.read("gMarioState.faceAngle[1]"))
            if key in seen:
                continue
            seen.add(key)
            hist["brake"]+=1
            for i in range(walk+2,walk+68):
                xx,yy,zz=g.read("gMarioState.pos")
                if zz < -2810 or xx<1455:
                    break
                if -2780<zz<-1880 and xx<1480:
                    p=observe(g,s)
                    starts.append([[n,x,y,walk,u,127],i,describe(p)])
                tick(g,CENTER,True)
                if g.read("gMarioState.action")!=BRAKE:
                    break
                if g.read("gMarioState.pos[0]")<1510 and g.read("gMarioState.pos[2]")<-2710 and 894 in observe(g,s)["pushes"]:
                    break
    print("prepare",mode,hist,len(starts),flush=True)
    (OUT/(mode+".json")).write_text(json.dumps(starts))

def restore(movie,held,d,t):
    g,s=enter(movie,held)
    prefix(g,movie,held,d[0])
    for i,pad in enumerate(route(d)+[CENTER]*(t-d[3]-2),d[0]):
        p=advance(g,s,pad,held)
        check_a(g,held)
        assert 894 not in p["pushes"]
    assert i==t-1 and p["action"]=="braking"
    return g,s

def scan(movie,mode):
    starts=json.loads((OUT/(mode+".json")).read_text())
    cache={}
    hist=Counter()
    winners={}
    g,s=enter(movie,True)
    original=g.save_state()
    for d,t,_ in starts:
        n=d[0]
        if n not in cache:
            g.load_state(original)
            prefix(g,movie,True,n)
            cache[n]=g.save_state()
    for d,t,p in starts:
        if p[2]>1469 or p[4]<-2750:
            continue
        g.load_state(cache[d[0]])
        for pad in route(d)+[CENTER]*(t-d[3]-2):
            tick(g,pad,True)
        cp=g.save_state()
        sticks=((0,120),(-23,118),(23,118),(-46,111),(46,111),(0,0),(-85,85),(85,85))
        if mode=="fine":
            sticks=[(i,round(math.sqrt(120**2-i**2))) for i in range(-40,101,20)]
        if mode=="walk":
            sticks=[(0,121),(23,118),(40,113),(67,100),(85,85),(100,66)]
        for x,y in sticks:
            g.load_state(cp)
            hist["releases"]+=1
            a=advance(g,s,(B,x,y),True)
            if a["action"]!="butt slide air" or 894 in a["pushes"]:
                continue
            hist["air"]+=1
            air=g.save_state()
            angles=(-16384,-11264,-8192,0) if mode!="fine" else (-9216,-7168,-5120,-3072,0,3072)
            if mode=="walk":
                angles=(-5120,-4096,-3072,0)
            for off in angles:
                hist["aims"]+=1
                g.load_state(air)
                q=a
                pads=[(B,x,y)]
                for j in range(1,18):
                    pad=aim(g,0 if mode in ("fine","walk") and j>6 else off)
                    q=advance(g,s,pad,True)
                    pads.append(pad)
                    if q["action"]!="butt slide air" or 894 in q["pushes"]:
                        break
                    side=crossing(q)
                    if side is not None:
                        hist[side]+=1
                        entry=[q["speed"],d,t,pads,describe(a),describe(q)]
                        for key in (side,str(d[0])):
                            if key not in winners or entry[0]>winners[key][0]:
                                winners[key]=entry
                                if key==side:
                                    print("best",side,entry,flush=True)
                        break
    print("scan",mode,hist,flush=True)
    (OUT/(mode+"-wins.json")).write_text(json.dumps(winners,indent=2))

def winner(movie):
    import random
    rng=random.Random(544)
    results={}
    for side in ("road","west"):
        rows=[]
        for mode in ("coarse","wide","fine"):
            options=json.loads((OUT/(mode+"-wins.json")).read_text())
            for entry in options.values():
                x=entry[-1][2]
                if (side=="road" and x>=1456) or (side=="west" and x<1405):
                    if entry not in rows:
                        rows.append(entry)
        for entry in rows:
            speed,d,t,pads,launched,crossed=entry
            g,s=restore(movie,True,d,t)
            cp=g.save_state()
            hits=0
            for trial in range(512):
                g.load_state(cp)
                j=rng.randrange(len(pads))
                k=rng.randint(j,min(j+2,len(pads)-1))
                shift=rng.choice((1,2,4,8,16,32))
                dx,dy=rng.randint(-shift,shift),rng.randint(-shift,shift)
                candidate=[]
                for i in range(20):
                    if i<len(pads):
                        mask,x,y=pads[i]
                        clip=lambda a:max(-128,min(127,a))
                        pad=(mask,clip(x+dx),clip(y+dy)) if j<=i<=k else pads[i]
                    else:
                        pad=aim(g,0)
                    candidate.append(pad)
                    p=advance(g,s,pad,True)
                    if not i:
                        a=p
                    if p["action"]!="butt slide air" or 894 in p["pushes"]:
                        break
                    if p["z"]<-2810:
                        if crossing(p)==side:
                            hits+=1
                            if p["speed"]>speed:
                                pads=candidate
                                speed=p["speed"]
                                launched=describe(a)
                                crossed=describe(p)
                        break
            print("candidate",side,hits,speed,d,t,flush=True)
            if side not in results or speed>results[side][0]:
                results[side]=[speed,d,t,pads,launched,crossed]
                print("top",side,results[side],flush=True)
    (OUT/"best.json").write_text(json.dumps(results,indent=2))


def replay(movie):
    results=json.loads((OUT/"best.json").read_text())
    outcomes={}
    for side,(speed,d,t,pads,launch,crossed) in results.items():
        outcomes[side]={}
        controls={}
        for held in (True,False):
            g,s=restore(movie,held,d,t)
            track=[]
            for i,pad in enumerate(pads,t):
                p=advance(g,s,pad,held)
                check_a(g,held)
                assert p["action"]=="butt slide air" and 894 not in p["pushes"]
                track.append([i,pad,describe(p),p["pushes"]])
            assert p["speed"]==speed and crossing(p)==side and list(describe(p))==crossed
            root=g.save_state()
            end=i
            logs={}
            for off in (0,None,-16384,16384):
                g.load_state(root)
                if held:
                    controls[off]=[]
                rows=[]
                for n in range(1,121):
                    if held:
                        controls[off].append(CENTER if off is None else aim(g,off))
                    if n>len(controls[off]):
                        break
                    pad=controls[off][n-1]
                    q=advance(g,s,pad,held)
                    if q is None:
                        break
                    check_a(g,held)
                    rows.append([end+n,pad,describe(q),q["pushes"]])
                    if (q["y"]<-4670 or q["action"] not in ("butt slide air","freefall","butt slide")
                            or "pickup" in q["events"]):
                        break
                print("end",side,held,off,rows[-1],flush=True)
                logs[str(off)]=rows
            outcomes[side][str(held)]=dict(air=track,after=logs)
    (OUT/"verified.json").write_text(json.dumps(outcomes,indent=2))


def onward(movie):
    goal=(1221.5218505859375,-5667.02587890625)
    result=json.loads((OUT/"best.json").read_text())["road"]
    speed,d,t,pads,_,_=result
    start=t+len(pads)
    checks={}
    for held in (True,False):
        g,s=restore(movie,held,d,t)
        for pad in pads:
            tick(g,pad,held)
            check_a(g,held)
        cp=g.save_state()
        hist=Counter()
        best={}
        def update(label,score,row):
            if label not in best or score>best[label][0]:
                best[label]=score,row
        for offset in range(-16384,16385,512):
            for span in (6,11,24,44):
                g.load_state(cp)
                hist["trials"]+=1
                reached=set()
                for i in range(60):
                    pad=aim(g,offset if i<span else 0)
                    p=advance(g,s,pad,held)
                    if not p or p["y"]<-2700:
                        break
                    check_a(g,held)
                    row=[offset,span,start+i,describe(p),p["pushes"]]
                    dist=math.hypot(p["x"]-goal[0],p["z"]-goal[1])
                    update("closest",-dist,row)
                    if p["floor"]==1509:
                        reached.add("1509")
                        update("1509",p["speed"],row)
                    if "pair" in p["events"]:
                        reached.add("pair")
                        update("pair",p["speed"],row)
                    if p["x"]<2000 and p["z"]<-5000 and "air" in p["events"]:
                        reached.add("air")
                        update("air",p["speed"],row)
                    if dist<100:
                        reached.add("within100")
                        update("within100",p["speed"],row)
                hist.update(reached)
        print("onward",held,hist,best,flush=True)
        checks[str(held)]=dict(stats=hist,best=best)
    (OUT/"onward.json").write_text(json.dumps(checks,indent=2))


def refine(movie):
    import random
    rng=random.Random(1509)
    goal=(1221.5218505859375,-5667.02587890625)
    _,d,t,pads,_,_=json.loads((OUT/"best.json").read_text())["road"]
    g,s=restore(movie,True,d,t)
    for pad in pads:
        tick(g,pad,True)
    root=g.save_state()
    dist=1e9
    controls=[3072]*24+[0]*11
    for j in range(501):
        g.load_state(root)
        trial=controls[:]
        if j:
            i=rng.randrange(len(trial))
            delta=rng.choice((1,-1))*rng.choice((32,64,128,256,512,1024,2048,4096,8192))
            for k in range(i,min(i+rng.randint(1,5),len(trial))):
                trial[k]+=delta
        path=[]
        for angle in trial:
            pad=aim(g,angle)
            tick(g,pad,True)
            path.append(pad)
        p=observe(g,s)
        error=math.hypot(p["x"]-goal[0],p["z"]-goal[1])
        if p["floor"]==1509 and error<dist:
            controls=trial
            dist=error
            best=[dist,controls,path,describe(p)]
    print("best",best,flush=True)
    for held in (True,False):
        g,s=restore(movie,held,d,t)
        for pad in pads+best[2]:
            q=advance(g,s,pad,held)
            check_a(g,held)
            assert 894 not in q["pushes"]
        assert describe(q)==best[-1]
        cp=g.save_state()
        from controller_transitions import alternatives
        from air_landing import air_sticks
        menu=[seq for _,_,seq in alternatives(CENTER)]
        menu += [[(b,x,y)] for b in (0,B) for _,x,y in air_sticks()]
        stats=Counter()
        for seq in menu:
            g.load_state(cp)
            flags=set()
            for i in range(10):
                r=advance(g,s,seq[i] if i<len(seq) else CENTER,held)
                check_a(g,held)
                if i==0:
                    stats["next "+r["action"]]+=1
                flags.update(set(r["events"]).intersection(("pair","air","box","child","pickup")))
            stats.update(flags)
        print("landing alternatives",held,stats,flush=True)
    (OUT/"1509.json").write_text(json.dumps(best,indent=2))

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("mode",choices=("coarse","wide","fine","walk","winner","replay","onward","refine"))
    opts=ap.parse_args()
    if opts.mode=="refine":
        refine(opts.movie)
    elif opts.mode=="onward":
        onward(opts.movie)
    elif opts.mode=="winner":
        winner(opts.movie)
        replay(opts.movie)
    elif opts.mode=="replay":
        replay(opts.movie)
    else:
        prepare(opts.movie,opts.mode)
        scan(opts.movie,opts.mode)

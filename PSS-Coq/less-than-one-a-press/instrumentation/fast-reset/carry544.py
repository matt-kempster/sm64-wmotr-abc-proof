"""Optimize a clean crossing, then check for the controllable slide after it."""
from pathlib import Path
import sys
from collections import Counter
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from rory_arch import enter,advance,check_a,B,UP,tick
from controller_starts import CENTER
from controller_transitions import alternatives
from rory_bounces import aim
from arch544 import show
AIR="butt slide air"

def step(g,s,pad,held):
    p=advance(g,s,pad,held)
    if p:
        check_a(g,held)
    return p

def prefix(movie,held,dx=-17,rx=0):
    g,s=enter(movie,held)
    for n in range(462,521):
        pad=(0,dx,127) if n<480 else (B if n==480 else 0,rx,127) if n<=501 else (
            (0,0,-120) if n==502 else (UP,0,0) if n==503 else CENTER)
        p=step(g,s,pad,held)
        if n in (479,480,501,502,503,520):
            print("start",held,dx,rx,n,show(p))
    return g,s

def optimize(movie,held,dx,rx):
    g,s=prefix(movie,held,dx,rx)
    root=g.save_state()
    best={}
    tally=Counter()
    def add(tag,metric,seq,q):
        if tag not in best or metric>best[tag][0]:
            best[tag]=metric,seq,show(q)
    for x in range(-128,128,4):
        for y in (64,92,120,127):
            g.load_state(root)
            kick=(B,x,y)
            p=step(g,s,kick,held)
            tally["B"]+=1
            if p["action"]!=AIR or 894 in p["pushes"]:
                continue
            tally["air"]+=1
            add("launch",p["speed"],[kick],p)
            launch=g.save_state()
            for d in range(-16384,16385,1024):
                g.load_state(launch)
                seq=[kick]
                tally["tests"]+=1
                for n in range(522,527):
                    seq.append(aim(g,d))
                    q=step(g,s,seq[-1],held)
                    if q["action"]!=AIR or 894 in q["pushes"]:
                        break
                    if q["z"]<-2810:
                        label="road" if q["floor"]==1584 else "outside" if q["x"]<1405 else "other"
                        tally[label]+=1
                        add(label,q["speed"],seq,q)
                        break
    print("best",held,dx,rx,tally,best,flush=True)
    return best

LINE=[(B,80,127),(0,61,107),(0,62,107),(0,62,106)]

def after(movie,held,recorded=None):
    g,s=prefix(movie,held,-18,-6)

    for n,pad in enumerate(LINE,521):
        q=step(g,s,pad,held)
        print(n,pad,show(q))
        assert q["action"]==AIR and 894 not in q["pushes"]
    assert q["floor"]==1584 and abs(q["speed"]-118.478394)<.00001
    base=g.save_state()
    best={}
    found=Counter()
    def choose(tag,score,case,n,q):
        if tag not in best or score>best[tag][0]:
            best[tag]=score,case,n,show(q)
    for off in range(-16384,16385,2048):
        for duration in (2,5,8,12,16,20,28,40):
            g.load_state(base)
            key=(off,duration)
            tags=set()
            bounced=False
            for n in range(525,610):
                q=step(g,s,aim(g,off if n-524<=duration else 0),held)
                if q is None:
                    break
                if q["vy"]>0 and q["action"]==AIR and not bounced:
                    bounced=True
                    tags.add("bounce")
                    choose("first",q["speed"],key,n,q)
                if q["action"]==AIR:
                    choose("air",q["speed"],key,n,q)
                if q["action"]!=AIR:
                    choose("post",q["speed"],key,n,q)
                    tags.add("loss")
                if q["floor"] in (1508,1509) and q["y"]>-2500:
                    choose("near",-((q["x"]-1221.522)**2+(q["z"]+5667.026)**2)**.5,key,n,q)
                    tags.add("reached")
                if q["action"]=="freefall" and q["speed"]>100:
                    choose("free",q["speed"],key,n,q)
                    tags.add("free")
                tags.update(set(q["events"])&{"pair","box","child","pickup"})
                if q["y"]<-4500:
                    break
            found.update(tags)
    print("after",held,found,best,flush=True)

    # Replay the best air-speed continuation with exactly the held-A sticks.
    g.load_state(base)
    off,duration=best["air"][1]
    seq=[]
    snaps={}
    prev=None
    for n in range(525,635):
        pad=aim(g,off if n-524<=duration else 0) if recorded is None else recorded[n-525]
        if n<=560:
            snaps[n]=g.save_state()
        p=step(g,s,pad,held)
        if not p:
            break
        seq.append(pad)
        if n<531 or (p["action"],p["floor"])!=prev or p["pushes"] or p["vy"]>0:
            print("follow",n,pad,show(p))
        prev=(p["action"],p["floor"])
        if p["y"]<-4500 or recorded is not None and n-524>=len(recorded):
            break
    # Include late controller transitions rather than assuming the slide must stick.
    totals=Counter()
    for j in range(525, min(560,525+len(seq))):
        for name,what,cmd in alternatives(seq[j-525]):
            g.load_state(snaps[j])
            tags=set()
            for k,pad in enumerate(cmd+seq[j-525+len(cmd):j-525+12]):
                q=step(g,s,pad,held)
                if not q:
                    break
                tags.update(set(q["events"])&{"box","child","pickup","pair"})
                if q["action"]=="freefall" and q["speed"]>=100:
                    tags.add("free100")
                if q["action"]=="ground pound":
                    tags.add("pound")
            totals.update(tags)
            totals["branches"]+=1
    print("menu",held,totals,flush=True)
    return seq

def compare(movie,held):
    g,s=enter(movie,held)
    for n in range(462,502):
        p=step(g,s,(0,-18,127) if n<480 else (B if n==480 else 0,-6,127),held)
    assert p["action"]=="freefall land stop" and abs(p["speed"]-104.514229)<.00001
    root=g.save_state()
    for label,pad in [("back",(0,0,-120)),("walk",(0,-110,127)),("forward",(0,0,127)),
                      ("center",CENTER),("C-up",(UP,0,0)),("Z",(0x2000,-32,127))]:
        g.load_state(root)
        for n in range(502,525):
            u=pad if n==502 else (UP,0,0) if n==503 else CENTER if n<521 else LINE[n-521]
            q=step(g,s,u,held)
            if n in (502,503,520,521,524):
                print(label,held,n,show(q))
            if label=="back" and n==524:
                assert q["action"]==AIR and abs(q["speed"]-118.478394)<.00001

def relaunch(movie,held):
    g,s=prefix(movie,held,-18,-6)
    for n in range(521,546):
        pad=LINE[n-521] if n<=524 else aim(g,8192 if n<=529 else 0)
        p=step(g,s,pad,held)
        print("input",n,pad,show(p))
    assert p["floor"]==1040 and p["action"]=="butt slide"
    assert abs(p["speed"]-119.439812)<.00001
    root=g.save_state()
    from rory_arch_sticks import AIR as ACT_AIR
    counts=Counter()
    low=high=slow=fast=None
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(root)
            tick(g,(0,x,y),held)
            check_a(g,held)
            act=g.read("gMarioState.action")
            counts[hex(act)]+=1
            if act==ACT_AIR:
                v=g.read("gMarioState.forwardVel")
                w=g.read("gMarioState.faceAngle[1]")
                a=w,v,x,y
                b=v,w,x,y
                if not low or a<low:low=a
                if not high or a>high:high=a
                if not slow or b<slow:slow=b
                if not fast or b>fast:fast=b
    print("relaunch",held,counts,low,high,slow,fast,flush=True)
    for label,(x,y) in (("minyaw",low[2:]),("maxyaw",high[2:]),("fastest",fast[2:])):
        g.load_state(root)
        p=step(g,s,(0,x,y),held)
        print(label,546,show(p))
        for n in range(547,575):
            q=step(g,s,aim(g,0),held)
            if q["action"]!=AIR or n in (547,549,555):
                print(label,n,show(q))
            if q["action"]!=AIR:
                break
    return counts,low,high,slow,fast

def finish(movie,held,recorded=None):
    """Play one fixed pad history without checkpoint branching."""
    g,s=prefix(movie,held,-18,-6)
    pads=[]
    tags=set()
    for n in range(521,635):
        if recorded is not None:
            pad=recorded[n-521]
        elif n<=524:
            pad=LINE[n-521]
        elif n==546:
            pad=(0,18,121)
        else:
            pad=aim(g,8192 if n<=529 else 0)
        pads.append(pad)
        q=step(g,s,pad,held)
        if not q:
            break
        tags.update(set(q["events"])&{"pair","box","child","pickup"})
        print("finish",held,n,pad,show(q),g.read("gMarioState.slideVelX"),g.read("gMarioState.slideVelZ"))
        if n==524:
            assert q["floor"]==1584 and abs(q["speed"]-118.478394)<.00001
        if n==545:
            assert q["floor"]==1040 and q["action"]=="butt slide"
        if n==546:
            assert q["action"]==AIR and abs(q["speed"]-120.973221)<.00001
        if n==556:
            assert q["floor"]==1501 and abs(q["speed"]-122.473236)<.00001
        if recorded is not None and len(pads)==len(recorded):
            break
    assert len(pads)>=36
    print("end",held,len(pads),sorted(tags))
    return pads

if __name__=="__main__":
    m=Path(sys.argv[1])
    if "finish" in sys.argv:
        pads=finish(m,True)
        assert pads==finish(m,False,pads)
    elif "after" in sys.argv:
        after(m,False,after(m,True))
    elif "compare" in sys.argv:
        for held in (True,False):
            compare(m,held)
    elif "relaunch" in sys.argv:
        a=relaunch(m,True)
        b=relaunch(m,False)
        assert a==b
    else:
        for dx,rx in ((-17,0),(-18,-6)):
            optimize(m,True,dx,rx)

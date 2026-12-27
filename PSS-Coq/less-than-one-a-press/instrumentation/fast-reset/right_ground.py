"""Return over the road from a grounded right arch release. See right-ground.md."""
from pathlib import Path
from collections import Counter
import math
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from right_release import hold,rightpad,branch,show,B,CENTER,alternatives,air_sticks
from rory_landing import steer

def pad(g,angle):
    return steer(g.read("gMarioState.slideYaw")+angle,g.read("gMarioState.area.camera.yaw"))

def pack(q):
    return show(q)+[q['vx'],q['vz']]

def search(movie):
    first=534
    g,s=hold(movie,True,first,fast=True)
    for n in range(first,2104):
        if n in (534,535,543,603,700,740,820,900,1010,1030,1102,1300,1700,2060,2103):
            cp=g.save_state()
            counts=Counter()
            top=None
            for x,y in ((10,64),(-120,0),(120,0),(0,0),(0,-120)):
                g.load_state(cp)
                q=branch(g,s,(B,x,y),True)
                if q["action"]!="butt slide":
                    continue
                start=g.save_state()
                for d in range(-32768,32768,1024):
                    g.load_state(start)
                    counts["trial"]+=1
                    for i in range(1,26):
                        p=pad(g,d)
                        q=branch(g,s,p,True)
                        if q["action"]!="butt slide":
                            counts[q["action"]]+=1
                            break
                        if q["vx"]<0:
                            counts["west"]+=1
                            v=math.hypot(q["vx"],q["vz"])
                            result=v,n,x,y,d,i,pack(q)
                            if top is None or result>top:
                                top=result
                            break
                    else:counts["held"]+=1
            print("search",n,counts,top,flush=True)
            g.load_state(cp)
        branch(g,s,rightpad(n,True),True)

def roll(g,s,n,held,report=False):
    pads=[]
    for i in range(6):
        p=pad(g,13312 if n==740 else 22528) if i else (B,10,64)
        q=branch(g,s,p,held)
        pads.append(p)
        if report:print("turn",n+i,p,pack(q))
    assert q["action"]=="butt slide" and q["vx"]<0 and q["vz"]<0
    return pads

def road(movie,n):
    g,s=hold(movie,True,n,fast=True)
    roll(g,s,n,True,True)
    cp=g.save_state()
    counts=Counter()
    best={}
    for angle in range(-8192,8193,128):
        g.load_state(cp)
        hit=None
        for i in range(6,36):
            q=branch(g,s,pad(g,angle),True)
            if 894 in q["pushes"]:hit=i
            if q["floor"]==1584 and q["z"]<-2810 and q["y"]>-2400:
                tag="hit" if hit else q["action"]
                counts[tag]+=1
                m=q["speed"]
                if tag not in best or best[tag][0]<m:
                    best[tag]=m,angle,n+i,pack(q)
                break
            if q["y"]<-2500 or q["z"]<-3300 or q["x"]<1240:
                counts["miss"]+=1
                break
        else:counts["late"]+=1
    print("road",n,counts,best,flush=True)

def crossing(g,s,n,held,report=False):
    controls=roll(g,s,n,held,report)
    for i in range(6,30):
        p=pad(g,-768 if n==740 else -1024)
        q=branch(g,s,p,held)
        controls.append(p)
        assert not q["pushes"] and q["action"]=="butt slide"
        if report:print("road",n+i,p,pack(q))
        if q["z"]<-2810:
            assert q["floor"]==1584 and q["x"]>1506
            return controls,pack(q)
    raise AssertionError(n)

def continue_road(movie,n):
    g,s=hold(movie,True,n,fast=True)
    controls,last=crossing(g,s,n,True,True)
    cp=g.save_state()
    results=Counter()
    best={}
    for a in range(-16384,16385,512):
        g.load_state(cp)
        paths=controls[:]
        tags=set()
        for j in range(45):
            p=pad(g,a)
            q=branch(g,s,p,True)
            paths.append(p)
            if q is None or q["y"]<-2600:break
            tags.update(set(q["events"])&{"pair","box","child","pickup"})
            def candidate(tag,v):
                tags.add(tag)
                if tag not in best or v>best[tag][0]:
                    best[tag]=v,a,n+len(paths)-1,pack(q),paths[:]
            if q["floor"]==1509:
                distance=math.hypot(q["x"]-1221.5218505859375,q["z"]+5667.02587890625)
                candidate("near",-distance)
            if q["action"]=="butt slide air":
                candidate("air",q["speed"])
                if q["floor"]==1509:candidate("air1509",-distance)
            if q["floor"]==1040:candidate("1040",q["speed"])
            if q["z"]<-5700:candidate("past",q["speed"])
        results.update(tags)
    print("after",n,results,{k:v[:-1] for k,v in best.items()},flush=True)
    g,s=hold(movie,False,n,fast=True)
    for p in controls:
        q=branch(g,s,p,False)
    assert pack(q)==last
    print("match",n,"A up",last)
    cp=g.save_state()
    for name,(_,a,end,state,pads) in best.items():
        g.load_state(cp)
        for p in pads[len(controls):]:
            q=branch(g,s,p,False)
        assert pack(q)==state
        print("A up",n,name,a,end,pack(q),flush=True)

def transitions(movie,n,held):
    g,s=hold(movie,held,n,fast=True)
    cp=g.save_state()
    controls,_=crossing(g,s,n,held)
    for i in range(36):
        p=pad(g,0)
        q=branch(g,s,p,held)
        if not q or q["y"]<-2600:break
        controls.append(p)
    g.load_state(cp)
    menu=[seq for _,_,seq in alternatives(CENTER)]
    assert len(menu)==30
    tags=Counter()
    for i,p in enumerate(controls):
        root=g.save_state()
        for seq in menu:
            g.load_state(root)
            seen=set()
            for k in range(10):
                u=seq[k] if k<len(seq) else (controls[i+k] if i+k<len(controls) else CENTER)
                q=branch(g,s,u,held)
                if not q:break
                seen.add(q["action"])
                seen.update(set(q["events"])&{"pair","box","child","pickup"})
                if q["floor"]==1584 and q["z"]<-2810 and q["speed"]>118:seen.add("road118")
            tags.update(seen)
        g.load_state(root)
        branch(g,s,p,held)
    print("transitions",n,held,len(controls)*len(menu),tags,flush=True)

def refine(movie):
    import random
    rng=random.Random(1541)
    g,s=hold(movie,True,740,fast=True)
    controls,last=crossing(g,s,740,True)
    cp=g.save_state()
    best=float("inf")
    line=[-512]*29
    for j in range(851):
        new=line[:]
        if j:
            i=rng.randrange(29)
            change=rng.choice((-1,1))*rng.choice((32,64,128,256,512,1024,2048,4096,8192))
            for k in range(i,min(i+rng.randint(1,5),29)):
                new[k]+=change
        g.load_state(cp)
        ps=[]
        for a in new:
            p=pad(g,a)
            q=branch(g,s,p,True)
            ps.append(p)
        if q["floor"]!=1509:continue
        error=math.hypot(q["x"]-1221.5218505859375,q["z"]+5667.02587890625)
        if error<best:
            best,line,pads,result=error,new,ps,pack(q)
    print("best",best,result,controls+pads,flush=True)
    for h in (True,False):
        g,s=hold(movie,h,740,fast=True)
        for i,p in enumerate(controls+pads,740):
            q=branch(g,s,p,h)
            if q["pushes"] or i>=785:
                print(h,i,p,pack(q))
        assert pack(q)==result
        cp=g.save_state()
        stats=Counter()
        menu=[seq for _,_,seq in alternatives(CENTER)]
        menu+=[[(b,x,y)] for b in (0,B) for _,x,y in air_sticks()]
        for seq in menu:
            g.load_state(cp)
            tags=set()
            for k in range(15):
                q=branch(g,s,seq[k] if k<len(seq) else CENTER,h)
                if not q:break
                if not k:stats["first "+q["action"]]+=1
                tags.add(q["action"])
                tags.update(set(q["events"])&{"pair","box","child","pickup"})
            stats.update(tags)
        print("after",h,stats,flush=True)

if __name__=="__main__":
    movie=Path(sys.argv[1])
    if "road" in sys.argv:
        for n in (740,2103):
            road(movie,n)
    elif "after" in sys.argv:
        for n in (740,2103):continue_road(movie,n)
    elif "menu" in sys.argv:
        for n in (740,2103):
            for h in (True,False):transitions(movie,n,h)
    elif "refine" in sys.argv:refine(movie)
    else:search(movie)

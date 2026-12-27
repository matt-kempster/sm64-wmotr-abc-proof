"""JP releases at the right arch. See right-release.md."""
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from right_inside import hold,rightpad,advance,tick,check_a,show,B
from rory_arch_sticks import AIR,SLIDE
from rory_arch import air_sticks,CENTER,alternatives
from rory_bounces import aim

def branch(g,s,pad,held):
    q=advance(g,s,pad,held)
    if q: check_a(g,held)
    return q

def survey(movie,held,full,fast=False):
    last=2103 if fast else 2112
    start=last if full else 534
    g,s=hold(movie,held,start,fast=fast)
    pads=([(B,x,y) for x in range(-128,128) for y in range(-128,128)] if full else
          [(B,x,y) for _,x,y in air_sticks()])
    actions=Counter()
    results={}
    for n in range(start,last+1):
        cp=g.save_state()
        for pad in pads:
            g.load_state(cp)
            tick(g,pad,held)
            check_a(g,held)
            action=g.read("gMarioState.action")
            actions[hex(action)]+=1
            if action==AIR:
                x,y,z=g.read("gMarioState.pos")
                v=g.read("gMarioState.forwardVel")
                w=g.read("gMarioState.faceAngle[1]")
                results[n,pad]=(v,w,x,y,z)
        g.load_state(cp)
        tick(g,rightpad(n,fast),held)
    print("survey",held,full,len(pads),actions,flush=True)
    for a,b in ((534,1500),(1501,2112)):
        group=[(r,k) for k,r in results.items() if a<=k[0]<=b]
        if group:
            print("range",a,len(group),min(k[0] for _,k in group),max(k[0] for _,k in group),
                  [(min(col),max(col)) for col in zip(*(r for r,k in group))],
                  "best",max(group),flush=True)
    return actions,results

def menu(movie,held):
    g,s=hold(movie,held,2104)
    for n in range(2104,2113):
        cp=g.save_state()
        counts=Counter()
        states=Counter()
        best={}
        for label,_,seq in alternatives(CENTER):
            g.load_state(cp)
            for j in range(10):
                q=branch(g,s,seq[j] if j<len(seq) else CENTER,held)
                if not q:break
                if j==0:counts[q["action"]]+=1
                if q["speed"]>118 and q["action"]!="braking":
                    if "west" not in best or q["vx"]<best["west"][0]:
                        best["west"]=q["vx"],label,j,show(q)
            states[q["action"] if q else "left"]+=1
        print("menu",held,n,counts,states,best,flush=True)
        g.load_state(cp)
        tick(g,rightpad(n),held)

def flight(movie,held,early=False):
    choices=(1102,(B,120,0)) if early else (2112,(B,7,127))
    g,s=hold(movie,held,choices[0])
    cp=g.save_state()
    outcomes=Counter()
    got=Counter()
    extremes={}
    for pad in dict.fromkeys([choices[1]]+[(B,x,y) for _,x,y in air_sticks()]):
        g.load_state(cp)
        p=branch(g,s,pad,held)
        air=p["action"]=="butt slide air"
        outcomes[p["action"]]+=1
        state=g.save_state()
        for off in range(-16384,16385,2048):
            g.load_state(state)
            tags=set()
            previous=p["action"]
            for j in range(1,66):
                q=branch(g,s,aim(g,off),held)
                if not q:break
                if pad==choices[1] and off in (0,16384) and (
                    j in (1,8,14,15,16,19,26,30) or q["action"]!=previous):
                    print("trace",held,pad,off,j,show(q))
                previous=q["action"]
                tags.update(set(q["events"])&{"pair","box","child","pickup"})
                if q["pushes"]:
                    if air and "push" not in tags:
                        print("air push",held,pad,off,j,show(q))
                    tags.add("push")
                if q["floor"]==1584 and q["y"]>-2600 and q["z"]<-2810:
                    tags.add("road")
                    if "best road" not in extremes or q["speed"]>extremes["best road"][0]:
                        extremes["best road"]=q["speed"],pad,off,j,show(q)
                if q["vy"]>0:tags.add("up")
                if q["floor"] not in (1652,1653,None) and q["y"]>-4600:
                    tags.add("other floor")
                    if abs(q["y"]-q["floorHeight"])<1: tags.add("touch")
                if q["x"]<2276 and q["y"]>-4600:tags.add("west")
                if q["y"]<-4500:break
                if not air and j==1 or j==30 and air:
                    key="ground next" if not air else "air at 30"
                    score=-q["speed"] if not air else q["x"]-q["z"]
                    if key not in extremes or score<extremes[key][0]:
                        extremes[key]=score,pad,off,j,show(q)
            got.update((air,t) for t in tags|{"trial"})
            got[air,"last",previous]+=1
    print("flight",held,outcomes,got,extremes,flush=True)

def exits(movie,held):
    # Standard movement changes and stick-only choices immediately after
    # each of the three fastest exits on the earlier of the two histories.
    g,s=hold(movie,held,fast=True)
    cp=g.save_state()
    for label,first in (("air",(B,7,127)),("ground",(B,10,64)),("fall",rightpad(2103,True))):
        g.load_state(cp)
        p=branch(g,s,first,held)
        print("start",held,label,show(p))
        start=g.save_state()
        stats=Counter()
        options=[seq for _,_,seq in alternatives(CENTER)]
        options.extend([[(b,x,y)] for b in (0,B) for _,x,y in air_sticks()])
        for seq in options:
            g.load_state(start)
            tags=set()
            for i in range(48):
                pad=seq[i] if i<len(seq) else aim(g,16384)
                q=branch(g,s,pad,held)
                if not q:break
                if not i:stats["first "+q["action"]]+=1
                tags.update(set(q["events"])&{"pair","box","child","pickup"})
                if q["y"]<-4500:break
                if q["action"]=="ground pound":tags.add("pound")
                if q["speed"]>=118 and q["vx"]<0:tags.add("turn")
                if q["speed"]>=118 and q["x"]<2276:tags.add("return")
                if q["floor"]==1584 and q["z"]<-2810 and q["y"]>-2500:tags.add("road")
            stats.update(tags)
        print("exits",held,label,len(options),stats,flush=True)

if __name__=="__main__":
    m=Path(sys.argv[1])
    if "exits" in sys.argv:
        for h in (True,False):exits(m,h)
    elif "fast" in sys.argv:
        a=survey(m,True,True,True)
        b=survey(m,False,True,True)
        assert a==b
    elif "flight" in sys.argv:
        for h in (True,False):flight(m,h,"early" in sys.argv)
    elif "menu" in sys.argv:
        for h in (True,False):menu(m,h)
    else:
        a=survey(m,True,"full" in sys.argv)
        b=survey(m,False,"full" in sys.argv)
        assert a==b

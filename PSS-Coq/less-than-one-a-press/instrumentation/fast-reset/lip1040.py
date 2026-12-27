"""JP controller-only turns after the +118.478 rail bypass."""
from collections import Counter
from pathlib import Path
import random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from airRail1509 import AIR, line, distance, step, tick, aim, observe, show

def score(g,s,root,plan):
    g.load_state(root)
    pads=[]
    for i,off in enumerate(plan,525):
        p=aim(g,off) if isinstance(off,int) else off
        tick(g,p,True)
        pads.append(p)
        if i==545:
            q=observe(g,s)
            if q["action"]!="butt slide" or q["floor"]!=1040:return
        if i==546:
            f=observe(g,s)
            if f["action"]!=AIR:return
    t=observe(g,s)
    if t["action"]==AIR and t["floor"]==1509:
        return distance(t),t["speed"],f["speed"],plan,pads,show(q),show(f),show(t)

def search(movie,end=549,n=5501):
    g,s=line(movie,True)
    root=g.save_state()
    rng=random.Random(end)
    fine=end==549 and n>4201
    winners={}
    def add(tag,merit,x):
        if tag not in winners or merit<winners[tag][0]:
            winners[tag]=(merit,x)
    for j in range(n):
        if j<50:
            duration=4+j%12
            steer=round((1800+64*(j//12))*10430/(512*duration))
            plan=[8192]*5 if j==0 else [steer]*duration
            plan+=[0]*(end-524-len(plan))
        else:
            plan=rng.choice(list(winners.values()))[1][3][:]
            idx=rng.randrange(len(plan))
            d=rng.choice((32,64,128,256,512,1024,2048,4096,8192,16384))*rng.choice((-1,1))
            count=rng.choice((1,1,2,3,4,6))
            if fine and j>=4201:
                _,p=rng.choice(list(winners.values()))
                plan=p[4][:]
                for k in range(1+j%3):
                    idx=rng.randrange(len(plan))
                    b,x,y=plan[idx]
                    axis=rng.choice([0,1])
                    scale=rng.choice([1,2,3,4,8,16])
                    d=rng.randint(-scale,scale)
                    plan[idx]=(b,min(127,max(-128,x+d*(1-axis))),min(127,max(-128,y+d*axis)))
                if j%2:
                    idx=rng.randrange(6)
                    b,x,y=plan[idx]
                    delta=rng.randint(-18,18)
                    plan[idx]=(b,min(127,max(-128,x-delta)),min(127,max(-128,y+delta)))
            else:
                for i in range(idx,min(len(plan),idx+count)):plan[i]+=d
            if j%4==0 and not (fine and j>=4201):
                idx=rng.randrange(len(plan))
                for i in range(idx,min(len(plan),idx+count)):plan[i]-=d
        x=score(g,s,root,plan)
        if x:
            dist,v,w=x[:3]
            add("near",dist,x)
            add("speed",dist*.035-v,x)
            add("launch",dist*.03-w,x)
            add("both",dist*.5-v,x)
            add("close",dist*5-v,x)
            add("rare",dist*25-v,x)
        if j in (49,199,555,n-1) or j%1000==999:
            print("pop",end,j,{k:tuple(round(t,4) for t in v[1][:3]) for k,v in winners.items()},flush=True)
    for k,(m,x) in winners.items():print(k,end,x,flush=True)
    return winners

def faster(movie):
    """Maximize the speed field on the first airborne update off 1040."""
    rng=random.Random(546)
    g,s=line(movie,True)
    cp=g.save_state()
    winners={}
    for n in range(5201):
        if not n:
            cmd=[8192]*5+[0]*16+[-1024]
        elif n<170:
            peak=(n%17+1)*540
            start=10+n//17
            cmd=[int(peak*max(0,1-i/start)) for i in range(21)]+[-1024]
        else:
            raw=rng.choice(tuple(winners.values()))[1]
            cmd=raw[:]
            for k in range(1+(n%4==0)):
                idx=rng.randrange(len(cmd))
                d=rng.choice((-1,1))*rng.choice((32,64,128,256,512,1024,2048))
                for i in range(idx,min(22,idx+rng.randint(1,5))):cmd[i]+=d
        g.load_state(cp)
        path=[]
        for i,a in enumerate(cmd,525):
            p=aim(g,a)
            path.append(p)
            tick(g,p,True)
            if i==545:
                q=observe(g,s)
                if q["action"]!="butt slide" or q["floor"]!=1040:break
        else:
            t=observe(g,s)
            if t["action"]!=AIR:continue
            x=t["speed"],cmd,path,show(q),show(t)
            for k in ("all",min(3,int(abs(q["x"]-1280)/15))):
                if k not in winners or x[0]>winners[k][0]:winners[k]=x
        if n in (169,500,2000):print("max",n,winners.get("all"),flush=True)
    for k,x in winners.items():print("max",k,x,flush=True)

def west(movie):
    """Target the approximate XZ of T11 instead of the 1509 checkpoint."""
    from math import hypot
    rng=random.Random(903)
    g,s=line(movie,True)
    cp=g.save_state()
    winners={}
    for j in range(5201):
        if j<192:
            k=3+j%12
            peak=4400+500*(j//12)
            cmd=[peak]*k+[0]*(21-k)+[16384]*6
        else:
            cmd=rng.choice(tuple(winners.values()))[1][:]
            i=rng.randrange(26)
            d=rng.choice((-1,1))*rng.choice((64,128,256,512,1024,2048,4096,8192))
            for m in range(i,min(27,i+rng.randint(1,7))):cmd[m]+=d
        g.load_state(cp)
        path=[]
        for i,a in enumerate(cmd,525):
            path.append(aim(g,a))
            tick(g,path[-1],True)
            if i==545:
                q=observe(g,s)
                if q["floor"]!=1040 or q["action"]!="butt slide":break
            if i==546:
                f=observe(g,s)
                if f["action"]!=AIR:break
            if i>=548:
                t=observe(g,s)
                if t["action"]!=AIR:break
                dist=hypot(t["x"]-919,t["z"]+5600)
                for label,m in (("near",dist),("speed",dist-4*t["speed"]),("heading",dist-t["yaw"]/80 if t["yaw"]<0 else 1000)):
                    if label not in winners or m<winners[label][0]:
                        winners[label]=(m,cmd,path[:],i,dist,show(q),show(f),show(t))
    for label,x in winners.items():print("west",label,x,flush=True)
    if "near" in winners:
        for held in (True,False):
            g,s=line(movie,held)
            for i,p in enumerate(winners["near"][2],525):
                t=step(g,s,p,held)
                assert 894 not in t["pushes"]
                assert not set(t["events"])&{"pair","box","child","pickup"}
            assert show(t)==winners["near"][-1]
            print("west verified",held,i,show(t),t["y"]-t["floorHeight"],flush=True)

PADS={
    "near":[
        (-78,97),(-62,74),(-77,99),(-70,90),(-89,109),
        (-76,92),(-20,116),(-22,120),(-21,126),(-17,127),
        (-12,127),(-10,113),(-11,123),(-3,125),(-2,120),
        (0,121),(0,119),(8,114),(7,127),(7,121),
        (7,121),(16,117),(-7,121),(12,126),(19,119),
    ],
    "launch":[
        (-70,101),(-65,105),(-60,108),(-46,114),(-43,115),
        (-48,113),(-41,116),(-36,117),(-31,118),(-25,119),
        (-21,120),(-15,121),(-10,121),(-38,116),(-16,121),
        (-14,121),(-16,121),(7,121),(7,121),(7,121),
        (7,121),(20,120),(0,121),(0,121),(0,121),
    ],
}

def replay(movie,screen=False):
    from airRail1509 import alternatives,air_sticks,CENTER,B
    for tag,path in PADS.items():
        traces=[]
        for held in (True,False):
            g,s=line(movie,held)
            trace=[]
            for i,(x,y) in enumerate(path,525):
                t=step(g,s,(0,x,y),held)
                assert 894 not in t["pushes"]
                if i==545:assert t["action"]=="butt slide" and t["floor"]==1040
                elif i>=546:assert t["action"]==AIR
                trace.append(show(t))
                if i>=545:print(tag,held,i,show(t),distance(t),t["y"]-t["floorHeight"],flush=True)
                if i==546 and tag=="launch":assert abs(t["speed"]-122.136345)<1e-5
            if tag=="near":assert distance(t)<0.0014 and t["speed"]>121.867
            traces.append(trace)
            cp=g.save_state()
            counts=Counter()
            controls=[(off,dur) for off in range(-16384,16385,1024) for dur in range(1,9)]
            opts=[[]]
            if screen:
                opts+=[seq for _,_,seq in alternatives(CENTER)]
                opts+=[[(b,x,y)] for b in (0,B) for _,x,y in air_sticks()]
            for cmd in opts:
                for off,dur in controls if not cmd else [(0,0)]:
                    g.load_state(cp)
                    seen=set()
                    first=True
                    for j in range(550,581):
                        if j-550<len(cmd):p=cmd[j-550]
                        else:p=aim(g,off if j<550+dur else 0)
                        r=step(g,s,p,held)
                        if not r:break
                        if j==550:seen.add("next "+r["action"])
                        if first and r["action"]!=AIR:
                            first=False
                            seen.add(("land",r["floor"],r["action"]))
                        if 1192 in r["pushes"]:seen.add("1192")
                        if r["action"]=="freefall":seen.add("freefall")
                        if r["action"]=="ground pound":seen.add("pound")
                        seen.update(set(r["events"])&{"pair","box","child","pickup"})
                        if held and not cmd and off in (-16384,0,16384) and dur==8 and j<=560:
                            print("later",tag,off,j,p,show(r))
                    counts.update(seen)
            print("events",tag,held,counts,flush=True)
        assert traces[0]==traces[1]

if __name__=="__main__":
    movie=Path(sys.argv[1])
    if sys.argv[2]=="west":
        west(movie)
        sys.exit(0)
    if sys.argv[2]=="replay":
        replay(movie,"screen" in sys.argv)
        sys.exit(0)
    if sys.argv[2]=="faster":
        faster(movie)
        sys.exit(0)
    search(movie,int(sys.argv[2]),int(sys.argv[3]))

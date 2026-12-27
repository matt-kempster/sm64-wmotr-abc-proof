"""Fixed 1040 landing. Explore later turns, speed and bounces in JP."""
from pathlib import Path
from collections import Counter
import sys
import math
sys.path.insert(0, str(Path(__file__).resolve().parent))
from carry544 import prefix, step, aim, LINE, AIR, alternatives, show
from rory_landing import steer

def start(movie,held):
    g,s=prefix(movie,held,-18,-6)
    for n in range(521,546):
        cmd=LINE[n-521] if n<=524 else aim(g,8192 if n<=529 else 0)
        q=step(g,s,cmd,held)
        if n==524: assert q["floor"]==1584 and abs(q["speed"]-118.478394)<.00001
    assert q["floor"]==1040 and q["action"]=="butt slide" and abs(q["speed"]-119.439812)<.00001
    return g,s

def along(g,d):
    return steer(g.read("gMarioState.slideYaw")+d,g.read("gMarioState.area.camera.yaw"))

def miss(q):return math.hypot(q["x"]-919,q["z"]+5600)


def refine(movie):
    import random
    rng=random.Random(1502)
    g,s=start(movie,True)
    base=g.save_state()
    for tag in ("bounce","west","return","keep"):
        plan={"return":[(0,18,121),-14208,-14272,-14400,-14656,-14400,-14144,-16192,-14144,-14208,-14592,-18880,-2368,10496,13248,15968,18016,17664,16128,16128,16256,16384,16384],
              "bounce":[(0,0,0)]+[-12288]*6+[0]*8,
              "west":[(0,0,121)]+[10752]*10+[0]*6,
              "keep":[(0,18,121),2560,2528,2528,2528,2464,2144,2304,2432,768,320,640,448,64]}[tag]
        best=None
        stats=Counter()
        for j in range(1451):
            g.load_state(base)
            test=plan[:]
            if j and rng.random()<.2:
                _,x,y=test[0]
                if rng.random()<.35:x,y=rng.randint(-128,127),rng.randint(-128,127)
                else:
                    dx=rng.choice([1,3,9,24])
                    x,y=max(-128,min(127,x+rng.randint(-dx,dx))),max(-128,min(127,y+rng.randint(-dx,dx)))
                test[0]=(0,x,y)
            elif j:
                a=rng.randrange(1,len(plan))
                v=rng.choice((-1,1))*rng.choice((32,64,128,256,512,1024,2048,4096,8192,16384))
                for i in range(a,min(a+rng.randint(1,5),len(test))):test[i]+=v
            pads=[]
            tags=set()
            ground=False
            for n,d in enumerate(test,546):
                cmd=d if n==546 else along(g,d) if ground else aim(g,d)
                pads.append(cmd)
                q=step(g,s,cmd,True)
                if not q:break
                ground=q["action"]=="butt slide"
                tags.update(q["events"])
                tags.update(q["pushes"])
                if q["vy"]>0 and q["action"]==AIR:tags.add("bounce")
                if q["action"]=="freefall":tags.add("freefall")
                if n<555:continue
                score=None
                if tag=="return" and "bounce" in tags and 1191 in tags and 1038 in q["pushes"] and n>=562:
                    score=abs(q["speed"]) if miss(q)<100 else None
                if tag=="bounce" and q["vy"]>0 and q["action"]==AIR:
                    score=q["speed"]
                if tag=="west" and n==559 and ground:score=q["speed"]
                if tag=="keep" and n==558 and ground:score=q["speed"]
                if score is not None and (best is None or score>best[0]):
                    best=(score,n,pads[:],show(q),q["vx"],q["vz"],test)
                    plan=test
                if tag in ("bounce","west","keep") and n>=559:break
            stats.update(tags)
        print(tag,best,stats,flush=True)

# Stick X,Y pairs beginning at 546. No extra buttons.
PADS={
    "bounce":[
        (19,8),(112,51),(112,50),(114,46),(115,44),
        (115,42),(116,41),(18,120),(15,121),(13,121),
        (10,121),(8,121),
    ],
    "west":[
        (-12,119),(-104,66),(-104,66),(-107,61),(-108,59),
        (-109,58),(-108,59),(-107,62),(-107,60),(-109,57),
        (-97,76),(-35,117),(-27,119),(36,117),
    ],
    "return":[
        (19,103),(118,30),(119,27),(120,23),(120,19),
        (121,17),(120,21),(121,-16),(117,37),(116,38),
        (120,23),(100,-73),(48,113),(-8,-121),(50,-112),
        (74,-99),(94,-80),(63,-106),(44,-115),(40,-116),
        (-46,-114),(-63,-106),(-74,-99),
    ],
    "keep":[
        (11,116),(-34,117),(-33,118),(-32,118),(-32,118),
        (-31,118),(-28,119),(-29,119),(-31,118),(-14,121),
        (-14,121),(-16,121),(13,121),
    ],
    "close":[
        (18,121),(119,30),(119,26),(120,22),(121,17),
        (120,17),(120,18),(120,-18),(121,15),(121,13),
        (121,7),(111,-53),(-17,120),(53,-111),(77,-96),
        (97,-77),(107,-60),(103,-67),(90,-84),(87,-88),
        (82,-92),(77,-96),(71,-101),
    ],
}

def line(movie,name,held,controls=None):
    g,s=start(movie,held)
    rec=[]
    phases=[]
    tags=set()
    prior=None
    for n in range(546,625):
        if controls is not None:
            cmd=controls[n-546]
        elif n-546<len(PADS[name]):
            cmd=(0,*PADS[name][n-546])
        else:
            cmd=along(g,0) if prior=="butt slide" else aim(g,0)
        rec.append(cmd)
        q=step(g,s,cmd,held)
        if not q:break
        tags.update(set(q["events"])&{"pair","box","child","pickup"})
        phases.append(show(q)+[q["vx"],q["vz"]])
        if n==546:assert q["action"]==AIR
        if name in ("return","close"):
            if n==556:assert q["action"]==AIR and q["floor"]==1502 and q["vy"]==20
            if n==557:assert q["action"]=="butt slide" and q["floor"]==1501
            if n==558:assert 1191 in q["pushes"] and q["vx"]<0<q["vz"]
            if n==568:
                assert 1038 in q["pushes"] and q["floor"]==1511 and miss(q)<100
                if name=="close":assert abs(miss(q)-97.749101)<.00001
                else:assert abs(q["speed"]+93.609734)<.00001
        if name=="bounce" and n==556:
            assert q["floor"]==1502 and q["vy"]==20 and abs(q["speed"]-114.610741)<.00001
        if name=="bounce" and n==558:
            assert q["action"]=="backward air kb" and 1192 in q["pushes"]
        if name=="keep" and n==558:
            assert q["floor"]==1501 and abs(q["speed"]-121.348206)<.00001
        if name=="west" and n==559:
            assert q["floor"]==1494 and abs(q["speed"]-115.92334)<.00001
        if held and (n==546 or 555<=n<=560 or n==568 or prior!=q["action"]):
            print(name,n,cmd,phases[-1],flush=True)
        prior=q["action"]
        if q["y"]<-4000:break
    assert len(phases)==79 and not tags
    print("line",name,held,len(rec),tags,flush=True)
    return rec,phases,tags

def menu(movie,name,held,rec):
    from air_landing import air_sticks
    g,s=start(movie,held)
    stats=Counter()
    best=-1e6
    for n in range(546,569):
        if n in (546,556,557,558,559,568):
            choices=[seq for _,_,seq in alternatives(rec[n-546])]
            choices.extend([[(b,x,y)] for b in (0,0x4000) for _,x,y in air_sticks()])
            base=g.save_state()
            act=Counter()
            for plan in choices:
                g.load_state(base)
                tags=set()
                stats["trials"]+=1
                for j in range(12):
                    cmd=plan[j] if j<len(plan) else rec[n-546+j]
                    q=step(g,s,cmd,held)
                    if not q:break
                    if not j:act[q["action"]]+=1
                    tags.update(set(q["events"])&{"pair","box","child","pickup"})
                    if q["action"] in ("freefall","ground pound"):tags.add(q["action"])
                    if q["vy"]>0 and q["action"]==AIR:tags.add("bounce")
                    if q["action"]==AIR and n+j>=558:
                        tags.add("late air")
                        best=max(best,q["speed"])
                stats.update(tags)
            if held:print("first",name,n,act,flush=True)
            g.load_state(base)
        step(g,s,rec[n-546],held)
    print("menu",name,held,stats,best if best>-1e6 else None,flush=True)

def sweep(movie,held):
    from carry544 import tick,check_a
    g,s=start(movie,held)
    for x,y in PADS["return"][:11]:
        q=step(g,s,(0,x,y),held)
    assert q["floor"]==1502 and q["vy"]==20
    base=g.save_state()
    names=g.mario_action_names()
    counts=Counter()
    best={}
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(base)
            tick(g,(0,x,y),held)
            check_a(g,held)
            action=names[g.read("gMarioState.action")]
            counts[action]+=1
            speed=g.read("gMarioState.forwardVel")
            yaw=g.read("gMarioState.faceAngle[1]")
            for tag,val in (("speed",speed),("low yaw",-yaw),("high yaw",yaw)):
                k=action,tag
                if k not in best or val>best[k][0]:
                    best[k]=val,(x,y),speed,yaw
    print("sweep",held,counts,best,flush=True)
    return counts,best

if __name__=="__main__":
    m=Path(sys.argv[1])
    if "sweep" in sys.argv:
        held=sweep(m,True)
        up=sweep(m,False)
        assert held==up
        assert held[0]==Counter(ACT_BUTT_SLIDE=31034,ACT_BACKWARD_AIR_KB=34502)
        PADS['top']=PADS['return'][:]
        PADS['top'][11]=held[1]['ACT_BUTT_SLIDE','speed'][1]
        raw,phases,tags=line(m,'top',True)
        assert (raw,phases,tags)==line(m,'top',False,raw)
    elif "search" in sys.argv:
        refine(m)
    else:
        for name in PADS:
            rec,phases,tags=line(m,name,True)
            assert (rec,phases,tags)==line(m,name,False,rec)
            if "menu" in sys.argv and name!="close":
                for h in (True,False):
                    menu(m,name,h,rec)

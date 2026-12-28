"""Replay the grounded right post plan and vary three late sticks in JP."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ground_arch import hold, crossing, branch, pad, tick, check_a, GROUND, BUILD, wrap
from collections import Counter
import math,random

RIGHT=[-5892,-5892,-5892,-5892,-5764,-5764,-1668,-18052,-22116,-22244,-22276,-21700,-21700,-21700,-21700,-21764,-21764,-21764,-21796,-22308,-21796,-21732,-22084,-21956,-24036,-24100,-24356,-22788,9961,10121,10313,14345,14313,14313,10281,12457,12457,12457,4265,4521,6825,5353,21609,18857,18409,10697,12841,10665,14313]
RAW=((-84,-90),(-84,-90),(-113,-49))
TUNED=((-59,-65),(-69,-69),(-108,-49))
EARLY=[-22148,-21700,-21828,-21572,-19524,-19652,-20164,-20164,4412,2332,-5860,-5828,-5828,-5860,-22244,-22244,-22244,-22276,-22276,-22276,-21764,-13572,-13956,-14084,-24324,-24452,-24804,-22756,9993,9929,10249,10377,10729,10697,10601,10505,10793,10793,10665,10633,11113,10825,10697,10729,6505,10473,11049,12009,13449]
FAST740=[384,384,448,960,704,832,256,256,384,416,416,160,160,160,160,416,416,2464,2336,2336,288,0,256,320,256,128,64]
FAST2103=[384,384,448,960,960,768,320,256,384,416,416,416,448,320,320,320,384,2432,2272,2144,128,608,608,192,192,64,0]
TARGET=(993.0001220703125,-5614.00048828125)

def start(movie,held=True):
    g,s=hold(movie,held,2103,fast=True)
    prefix,last=crossing(g,s,2103,held)
    for a in RIGHT:
        m=pad(g,a)
        q=branch(g,s,m,held)
        assert q["act"]==GROUND
        prefix.append(m)
    assert len(prefix)==70 and q["floor"]==1510
    return g,s,prefix

def approach(movie,held=True,n=2103,fastest=False,sticks=TUNED):
    """Return g,s and all controls from B through the selected 1510 poll."""
    assert n in (740,2103)
    if n==2103 and not fastest:
        g,s,prefix=start(movie,held)
        for x,y in sticks:
            q=branch(g,s,(0,x,y),held)
            assert q["act"]==GROUND
            prefix.append((0,x,y))
    else:
        g,s=hold(movie,held,n,fast=True)
        prefix,last=crossing(g,s,n,held)
        angles=(FAST740 if n==740 else FAST2103) if fastest else EARLY
        for a in angles:
            m=pad(g,a)
            q=branch(g,s,m,held)
            assert q["act"]==GROUND
            prefix.append(m)
    assert q["floor"]==1510
    return g,s,prefix


def verify(movie):
    from controller_observe import observe
    for n in (740,2103):
        for fastest in (False,True):
            expected=None
            for held in (True,False):
                g,s,inputs=approach(movie,held,n,fastest)
                p=observe(g,s)
                point=[p[k] for k in ("x","y","z","speed","yaw","vx","vz")]
                point.append(g.read("gMarioState.slideYaw"))
                print("checked",n,n+len(inputs)-1,fastest,held,point,flush=True)
                if held:expected=(point,inputs)
                else:assert (point,inputs)==expected
                if fastest:
                    assert point[3]==102.05970001220703
                elif n==740:
                    assert point[3]==-72.90568542480469 and point[-1]==-14216
                else:
                    assert math.hypot(point[0]-TARGET[0],point[2]-TARGET[1])==1/1024
                    assert point[3]==65.94570922851562 and point[-1]==-14225

def search(movie,count):
    g,s,_=start(movie)
    cp=g.save_state()
    seed=random.Random(2175)
    results={}
    best=[]
    seen=set()
    for i in range(count):
        if i==0: raw=RAW
        else:
            sample=seed.choice(best)[1]
            r=list(sample)
            for _ in range(seed.randint(1,4)):
                j=seed.randrange(3)
                x,y=r[j]
                xb,yb=RAW[j]
                scale=seed.uniform(.64,1.1)
                if seed.randrange(4)==0:
                    x,y=round(xb*scale),round(yb*scale)
                k=seed.choice((1,1,2,3,5,8))
                r[j]=(max(-128,min(-7,x+seed.randint(-k,k))),max(-128,min(-7,y+seed.randint(-k,k))))
            raw=tuple(r)
        if raw in seen: continue
        seen.add(raw)
        g.load_state(cp)
        for x,y in raw:
            tick(g,(0,x,y),True)
            check_a(g,True)
        if g.read("gMarioState.action")!=GROUND or s.get(g.read("gMarioState.floor"))!=1510:continue
        X,Y,Z=g.read("gMarioState.pos")
        yaw=g.read("gMarioState.slideYaw")
        d=math.hypot(X-TARGET[0],Z-TARGET[1])
        err=abs(wrap(yaw+14216))
        score=d+.003*err
        if len(best)<18 or score<best[-1][0]:
            best=sorted(best+[(score,raw)])[:18]
        for k,m in (("dist",d),("cost",score),("angle",d+err)):
            if k not in results or m<results[k][0]:
                results[k]=(m,raw,(X,Y,Z,g.read("gMarioState.forwardVel"),yaw,g.read("gMarioState.faceAngle[1]"),d))
    print(len(seen),results,flush=True)

if __name__=="__main__":
    if len(sys.argv)>2:search(Path(sys.argv[1]),int(sys.argv[2]))
    else:verify(Path(sys.argv[1]))

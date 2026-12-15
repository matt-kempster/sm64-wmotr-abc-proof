"""Replay the delayed east turn, a jump kick, braking and a later walk in JP."""
import argparse
from collections import Counter
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("walk.py")))
S, E, ENTRY, N = (R[k] for k in ("S","E","ENTRY","N"))
EAST = [(-17,-128),(50,-96),(75,-77),(95,-52),(106,-22),(108,-4),
        (108,4),(108,-5),(101,-37),(105,-27),(67,-85),(75,-78),
        (85,-67),(92,-57),(97,-47),(101,-38),(104,-28),(70,-82),
        (78,-75),(85,-67),(91,-58),(96,-49),(101,-39),(104,-29)]
AFTER = (0,0,-120)
KICK = [(0x4000,34,115),(0,-2,120)]+[(0,-3,120)]*2+[(0,-5,120)]*2


def run(movie,held,sweep):
    g,floors = S["start"](movie,held)
    read = lambda k:g.read("gMarioState."+k)
    tick = lambda p=N:S["tick"](g,p,held)
    initial = g.save_state()
    fast = S["paths"]()["fast44"]
    def prefix(pads):
        g.load_state(initial)
        for pad in pads:
            tick(pad)
        return g.save_state()

    def state(n):
        return (n,read("forwardVel"),read("faceAngle[1]"),hex(read("action")),
                floors.get(read("floor")),*read("pos"))

    west = prefix(fast[:41])
    assert 3585+len(fast[:41])==3626
    for name,path in [("kick",KICK),("brake",[(0x2008,-35,-104)]),
                      ("late",[(0,-34,-128),(8,-34,-128),AFTER])]:
        g.load_state(west)
        print("held",held,name)
        for n,pad in enumerate((path+[N]*6)[:6],3626):
            tick(pad)
            if n in (3627,3629,3631):
                print(*state(n))
            if n==3627 and name=="kick" and held:
                assert read("forwardVel")==-362.28271484375 and read("faceAngle[1]")==-6144
        assert abs(read("forwardVel"))<100

    east = fast[:25]+[(0,x,y) for x,y in EAST[:-1]]
    prefix(east)
    tick((8,*EAST[-1]))
    tick(AFTER)
    print("east",held,*state(3634))
    assert read("forwardVel")==-354.1838073730469 and read("faceAngle[1]")==7782
    for n in range(3635,3730):
        before = read("forwardVel")
        tick()
        assert not ENTRY["pair"](g)
        if read("action")!=E["DECEL"]:
            assert n==3729
            break
        if before*read("forwardVel")<0:
            print("turn",ENTRY["pushes"](g)[-1]["surface"]+683,*state(n))
        if n==3706:
            assert read("forwardVel")==-282.1838073730469 and read("faceAngle[1]")==23116
    assert read("action")!=E["DECEL"]
    if not sweep:
        return

    stick = R["sticks"](g)
    for n in range(3630,3634):
        cp = prefix(east[:n-3585])
        face,cam = read("faceAngle[1]"),read("area.camera.yaw")
        trials = {}
        for a,xy in stick.items():
            delta = R["wrap"](a+cam-face)
            h = R["wrap"](face+min(2048,max(-2048,delta)))
            trials.setdefault(h,xy)
        seen = Counter()
        best = {}
        for h,(x,y) in trials.items():
            g.load_state(cp)
            tick((8,x,y))
            if read("action")!=R["WALK"] or read("faceAngle[1]")!=h:
                continue
            tick(AFTER)
            mouth = False
            for j in range(n+1,3801):
                if j>n+1:
                    before = read("forwardVel")
                    tick()
                if ENTRY["pair"](g):
                    raise AssertionError(("pair",held,n,x,y,state(j)))
                if read("action")!=E["DECEL"] or abs(read("forwardVel"))<250:
                    break
                if not mouth and read("pos[2]")<=4067:
                    if not (-6869<=read("pos[0]")<=-5845 and read("pos[1]")>-4600):
                        break
                    mouth = True
                    seen["mouth"]+=1
                    if read("faceAngle[1]")>0:
                        seen["positive"]+=1
                if not mouth or j==n+1 or before*read("forwardVel")>=0:
                    continue
                wall = ENTRY["pushes"](g)[-1]["surface"]+683
                if wall in (1041,1042,1044,1186,1189,1190):
                    hit = (abs(read("forwardVel")),x,y,*state(j))
                    best[wall] = max(best.get(wall,hit),hit)
        print("east sweep",n,len(trials),dict(seen),best,flush=True)

    # Vary when B starts, when C-up follows, and the stick up to landing.
    # Keep A fixed. Check speed and whether Mario is through the mouth.
    for n in range(3623,3627):
        cp = prefix(fast[:n-3585])
        result = Counter()
        for t in range(6):
            for x in (-96,-32,0,32,96):
                for y in (-120,0,120):
                    g.load_state(cp)
                    for i in range(19):
                        tick(((0x4000 if i==0 else 0)|(8 if i==t else 0),x,y) if i<=5 else N)
                        if i in (8,18):
                            x0,_,z0 = read("pos")
                            fast_now = abs(read("forwardVel"))>300
                            result[i,fast_now,z0<=4067 and -6869<=x0<=-5845]+=1
        print("B and C-up",held,n,dict(result))


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--sweep",action="store_true")
    args = ap.parse_args()
    for held in (True,False):
        run(args.movie,held,args.sweep)

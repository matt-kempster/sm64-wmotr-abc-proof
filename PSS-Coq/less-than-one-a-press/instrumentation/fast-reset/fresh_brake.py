"""Try carrying braking from the 982 turnaround to a late B press in JP.

Every test begins with the same controller history to the PSS window and
Kieran's 982 charge. Keep A held. Branch only by changing controls.
"""
import argparse
from collections import Counter
import math
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from rear_incoming import approaches, opening, tick, check_a, _driver
from grounded import B, Z, N, UP, BRAKE, WALK, SLIDE

CROUCH=0x04808459
AIR=0x0300088e
GOAL=(993.0001220703125,-5614.00048828125)
def main(movie):
    g,s=opening(movie,True,"982")
    root=g.save_state()
    read=lambda k:g.read("gMarioState."+k)
    def move(p):
        tick(g,p,True)
        check_a(g,True)
    def state():
        return (s.get(read("floor")), read("forwardVel"),read("faceAngle[1]"),*read("pos"))
    def dispatch():
        return tuple(e["action"] for e in g.frame_log() if e["type"]=="FLT_EXECUTE_ACTION")
    def distance():
        x,_,z=read("pos")
        return math.hypot(x-GOAL[0],z-GOAL[1])
    def mark(key,d,item):
        if key not in best or d<best[key][0]:
            best[key]=d,item
    best={}
    counts=Counter()
    ends=Counter()
    land=Counter()
    seen=set()
    paths=[("fast44",dict(enumerate(_driver()["S"]["paths"]()["fast44"],3585)))]
    paths.extend((n,p) for n,p,_ in approaches() if n in ("6828","44","13","3425","2282","789"))
    # Different stick angles, with and without a Z press. The no-Z
    # branches also test direct walking into slide without crouch.
    sticks=[(-35,-104),(0,0),(7,0),(8,0)]
    for radius in (31,119):
        for j in range(64):
            a=j*math.pi/32
            sticks.append((round(radius*math.sin(a)),round(radius*math.cos(a))))
    for name,pads in paths:
        g.load_state(root)
        for start in range(3585,3639):
            if start<3601 or read("action")!=WALK or abs(read("forwardVel"))<300:
                move(pads.get(start,N))
                continue
            cp=g.save_state()
            for z in (Z,0):
                for x,y in sticks:
                    g.load_state(cp)
                    move((UP|z,x,y))
                    plan=(name,start,z,x,y)
                    counts["tested"]+=1
                    a=read("action")
                    if a==CROUCH:
                        counts["crouch"]+=1
                    i=start
                    if a not in (BRAKE,SLIDE,AIR):
                        move(N)
                        i+=1
                        a=read("action")
                    if a in (SLIDE,AIR) and abs(read("forwardVel"))>=300:
                        counts["early_slide"]+=1
                        mark("early_slide",distance(),(plan,i,state()))
                    if a!=BRAKE or abs(read("forwardVel"))<300:continue
                    counts["reached_brake"]+=1
                    # Only group identical observed inputs to the passive
                    # braking movement. Replays below use a real checkpoint.
                    key=state()+(read("input"),g.read("gCameraMovementFlags"),read("area.camera.yaw"))
                    if key in seen: continue
                    seen.add(key)
                    counts["with_z" if z else "without_z"]+=1
                    while i<3750 and read("action")==BRAKE and abs(read("forwardVel"))>=300:
                        site=state()
                        d=distance()
                        counts["b_sites"]+=1
                        mark("braking",d,(plan,i,site))
                        if d<=600: counts["braking_near"]+=1
                        prev=g.save_state()
                        move((B,0,0))
                        acts=dispatch()
                        if SLIDE in acts:
                            counts["fresh"]+=1
                            land[site[0]]+=1
                            if abs(read("forwardVel"))>=300:
                                counts["fast"]+=1
                                mark("fresh",d,(plan,i+1,site,state(),list(map(hex,acts))))
                                if read("action")==AIR:counts["fast_air"]+=1
                                if site[0] in range(1507,1512):counts["target"]+=1
                        g.load_state(prev)
                        move(N)
                        i+=1
                    ends[hex(read("action"))]+=1
                    mark("duration",start-i,(plan,i,state()))
            g.load_state(cp)
            move(pads.get(start,N))
    print("totals",counts,"ends",ends,"slide floors",land,flush=True)
    for k,p in best.items():print(k,p)
    # Independent baseline check of the actual dispatch sequence.
    g.load_state(root)
    for p in _driver()["S"]["paths"]()["fast44"][:41]:move(p)
    for i,p in enumerate([(Z|UP,-35,-104),N,(B,-120,0),N],3626):
        move(p)
        print(i,*state(),list(map(hex,dispatch())),math.hypot(read("slideVelX"),read("slideVelZ")))
        if i==3628:
            assert dispatch()==(BRAKE,0x00800457,SLIDE)
            assert read("forwardVel")< -345

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("movie",type=Path)
    main(ap.parse_args().movie)

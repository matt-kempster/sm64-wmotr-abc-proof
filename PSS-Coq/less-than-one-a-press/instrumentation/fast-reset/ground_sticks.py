"""Exhaust the next raw stick at a controller-reached JP 1510 slide.

The controller history is continuous from PSS entry. All checkpoints were
created by this run. A is held throughout, no other buttons on the test poll.
"""
import argparse
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ground_arch_tune import start, branch, tick, check_a, TARGET, GROUND
from relaunch_local import same_query


def sweep(g,s,expected_floor,peak):
    state=g.save_state()
    count=Counter()
    best={}
    def record(key,score,row):
        if key not in best or score>best[key][0]:
            best[key]=(score,row)
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(state)
            tick(g,(0,x,y),True)
            check_a(g,True)
            move=g.read("gMarioState.action")
            v=g.read("gMarioState.forwardVel")
            cause=s.get(g.read("gMarioState.floor"))
            xyz=g.read("gMarioState.pos")
            vx=g.read("gMarioState.vel[0]")
            face=g.read("gMarioState.faceAngle[1]")
            q,pairs=same_query(g,s)
            row=(x,y,hex(move),v,face,vx,cause,*xyz,q,pairs)
            count[hex(move),cause]+=1
            if "903/1034" in pairs:
                count["T11"]+=1
                record("T11",abs(v),row)
            if move==0x0300088e:
                count["air"]+=1
                record("air",abs(v),row)
            record("magnitude",abs(v),row)
            record("west",-vx,row)
            record("minX",-xyz[0],row)
    assert count==Counter({(hex(GROUND),expected_floor):65536}),count
    assert best["magnitude"][0]==peak
    print("counts",count)
    for k,v in best.items():
        print(k,v)


def right(movie):
    from ground_arch_tune import TUNED
    g,s,_=start(movie)
    for x,y in TUNED:
        p=branch(g,s,(0,x,y),True)
        check_a(g,True)
    assert p["floor"]==1510 and p["act"]==GROUND
    print("right 2175",*[p[k] for k in ("x","y","z","action","speed","yaw","vx","vz")],
          g.read("gMarioState.slideYaw"),flush=True)
    assert p["x"]==TARGET[0] and abs(p["z"]-TARGET[1])==1/1024
    return g,s


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("movie",type=Path)
    ap.add_argument("--road",action="store_true")
    args=ap.parse_args()
    if args.road:
        from ground_1040 import road
        g,s=road(args.movie)
    else:
        g,s=right(args.movie)
    sweep(g,s,1503 if args.road else 1511,119.02117156982422 if args.road else 66.91205596923828)

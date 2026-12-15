"""Local two-variable JP check from the 30480 controller position.

At a fixed yaw, also enumerate every binary32 speed magnitude in a
quarter-unit interval. Keep the previous camera and controller history.
"""
import argparse
from collections import Counter
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE/"arrivals.py"))
S,E,ENTRY,N = (V[k] for k in ("S","E","ENTRY","N"))


def run(movie,full):
    g,floors = S["start"](movie,True)
    read = lambda k:g.read("gMarioState."+k)
    pads = V["pads_for"](30480)
    for n in range(3585,3696):
        S["tick"](g,pads[n-3585] if n-3585<len(pads) else N)
    assert read("forwardVel")==-293.6604919433594 and read("faceAngle[1]")==-11479
    cp = g.save_state()
    with (HERE/"sticks.csv").open() as f:
        sticks = [(0,int(r["x"]),int(r["y"])) for r in csv.DictReader(f) if r["id"]=="30480"]
    assert len(sticks)==58
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")

    def launch(mag,yaw):
        g.load_state(cp)
        g.write("gMarioState.forwardVel",-mag)
        g.write("gMarioState.faceAngle[1]",yaw)
        for j in range(5):
            S["tick"](g)
        if not ENTRY["pair"](g) or read("action")!=E["AIR"]:
            return 0
        for p in sticks[:2]:
            S["tick"](g,p)
        if read("action")!=E["LAND"] or floors[read("floor")]!=1033:
            return 1
        return 2

    def pickup():
        for j in range(3,174):
            S["tick"](g,sticks[j-1] if j<=58 else (0x2000,0,0) if j==59 else N)
            if j==61:
                assert g.read(box+".oAction")==3
            if j==70:
                child, = [g.address(p) for p in pool if g.read(p+".behavior")==star
                          and g.read(p+".parentObj")==g.address(box)]
        assert read("usedObj")==child and read("action")==0x1904

    coarse = []
    counts = Counter()
    for yaw in range(-7570,-7439):
        for i in range(313*32,317*32):
            k = launch(i/32,yaw)
            counts[k]+=1
            if k==2:
                pickup()
                coarse.append((yaw,i/32))
    print("Grid",counts,coarse,flush=True)
    assert coarse==[(-7505,i/32) for i in range(10071,10075)]
    counts.clear()
    intervals = []
    wins = 0
    for i in range(314*32768+20480,314*32768+28673):
        k = launch(i/32768,-7505)
        counts[k]+=1
        if k!=2:
            continue
        if not intervals or i>intervals[-1][1]+1:
            intervals.append([i,i])
        intervals[-1][1] = i
        if full:
            pickup()
            wins += 1
    print("Fixed yaw",counts,len(intervals),intervals[:10],flush=True)
    assert counts=={0:3641,2:4552}
    assert intervals==[[10311964,10316515]]
    if full:
        assert wins==4552
        print("All pickups",wins,flush=True)
    for lo,hi in intervals:
        for i in {lo,hi}:
            assert launch(i/32768,-7505)==2
            pickup()
            print("Pickup",i,i/32768,flush=True)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--all",action="store_true",help="Check pickup for every landing speed")
    args = ap.parse_args()
    run(args.movie,args.all)

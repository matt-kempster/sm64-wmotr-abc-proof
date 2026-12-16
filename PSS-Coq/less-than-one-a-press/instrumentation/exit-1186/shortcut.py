"""JP replay of controller approaches to 1044 and separate assisted pickups.

Use --scan for every late join from shortcut.cpp. Only the assisted runs
supply motion, changing speed and/or yaw once. Keep the original camera,
position and action. Generate the steering with inherited A and then use
the same raw sticks with A up throughout.
"""
import argparse
from collections import Counter
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
B = runpy.run_path(str(HERE/"band.py"))
S, E, N, ENTRY = (B[k] for k in ("S","E","N","ENTRY"))
REGIONS = runpy.run_path(str(HERE/"prior1630.py"))["REGIONS"]
SPEED, YAW = 323.6961669921875, -19971
# Start ID, path, sample, raw stick, C-up stick, observation sample.
CONTROLLER = [
    (25563, "quick",   3607,  -24,-115,  -24,-115, 3665),
    (2151,  "via1136", 3603,  -12,-127,   62, -78, 3681),
    (11278, "east",    3603, -109,  92,  -31, -76, 3735),
]
JOINS = [
    (244,   "via1136", 3603,   69,  89,   62, -78, 3686),
    (1630,  "via1136", 3603,   65,  82,  118,   6, 3686),
    (10326, "east",    3602,  112, -99,  -31, -76, 3707),
    (25663, "quick",   3602,  -63,  75, -119,  44, 3691),
    (34653, "fork",    3602, -124,  89,   13, -47, 3692),
]


def candidates(starts, scan):
    rows = starts.read_text().splitlines()
    assert len(rows)==40854
    results = []
    for line in scan.read_text().splitlines():
        if not line.startswith("chain ") or line.startswith("chain unchanged"):
            continue
        i,n,k = map(int,line.split()[1:4])
        cols = rows[i-1].split()
        assert k==3 and int(cols[0])==i
        results.append((i,cols[1],*map(int,cols[2:7]),n))
    assert len(results)==33 and all(r in results for r in JOINS)
    return results


def verify(movie, joins, held, sticks):
    g, floors = S["start"](movie,held)
    checkpoint = g.save_state()
    finish = B["box_check"](g)
    paths = S["paths"]()
    counts = Counter()
    directions = []

    def read(k):
        return g.read("gMarioState."+k)

    def tick(pad=N):
        S["tick"](g,pad,held)

    def plan(i,n):
        # Reuse the intended world directions on 244 despite differing
        # camera yaw. Adjust stick length and the third direction where
        # necessary to leave the rail in the high-speed airborne action.
        scale = 100
        if i in (7575,7657,7692,7772,8175,8606,8654,8862,26473,26725,27052):
            scale = 104
        if i==27351:
            scale = 97
        offset = 28000 if n in (3706,3707) else 1792 if i==34653 else 0
        seq = []
        for j,(x,y) in enumerate(B["R"]["LATE"]):
            if i!=244:
                target = directions[j] + (offset if j==2 else 0)
                theta = math.tau*(target-read("area.camera.yaw"))/65536
                x,y = (round(scale*t+math.copysign(6,t))
                       for t in (math.sin(theta),-math.cos(theta)))
            seq.append((x,y))
            tick((0,x,y))
            if i==244:
                directions.append(read("intendedYaw"))
        return seq

    for row in CONTROLLER+joins:
        i,name,k,x,y,u,v,n = row
        g.load_state(checkpoint)
        pads = paths[name].copy()
        pads[k-3585] = (pads[k-3585][0],x,y)
        assert pads[-2][0]==8
        pads[-2] = (8,u,v)
        for t in range(3585,n+1):
            tick(pads[t-3585] if t-3585<len(pads) else N)
        assert read("action")==E["DECEL"]
        pos = read("pos")
        s,a = read("forwardVel"), read("faceAngle[1]")
        print(held,i,n,*pos,s,a,floors[read("floor")])
        if row in CONTROLLER:
            assert (s,a)=={
                25563:(-325.7839660644531,-2582),
                2151:(309.2137145996094,-4196),
                11278:(251.07220458984375,-17079),
            }[i]
            for j in range(1,15):
                tick()
                assert not ENTRY["pair"](g)
            continue
        region, = [r for r,((lo,hi,z,Z),*_) in enumerate(REGIONS)
                   if lo<=pos[0]<=hi and z<=pos[2]<=Z]
        counts[region] += 1
        assert abs(s)<SPEED and a!=YAW
        point = g.save_state()
        for mask in range(4):
            g.load_state(point)
            if mask&1:
                g.write("gMarioState.forwardVel",SPEED)
            if mask&2:
                g.write("gMarioState.faceAngle[1]",YAW)
            for j in range(1,15):
                tick()
                if mask==3 and j in (1,4,7,10):
                    wall = ENTRY["pushes"](g)[-1]["surface"]+683
                    assert wall in {1:(1044,1049),4:(1186,),7:(1041,),10:(1189,)}[j]
                assert ENTRY["pair"](g)==(mask==3 and j==14)
        if held:
            pair = g.save_state()
            sticks[i] = plan(i,n)
            g.load_state(pair)
        events = finish(floors,sticks[i],held)
        assert events==(("land","break","child","pickup") if held else ("land",))
        print("assisted",n+187,events)
    print("inherited A",held,"cases per region",counts)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--scan",nargs=2,type=Path,metavar=("STARTS","OUTPUT"))
    args = ap.parse_args()
    joins = candidates(*args.scan) if args.scan else JOINS
    sticks = {}
    for held in (True,False):
        verify(args.movie,joins,held,sticks)

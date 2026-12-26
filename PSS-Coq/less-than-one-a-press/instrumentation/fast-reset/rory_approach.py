"""JP controller checks for the first drop on the way back to Rory's rail.

The castle approach and Kieran's recorded opening are shared with the 982
studies. No in-stage intervention. See rory_approach.md for the limits.
"""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from air_landing import air_sticks
from controller_starts import B, Z, UP, CENTER, _driver
from controller_transitions import alternatives
from drop_checks import fields, plan
from movement1512 import advance
from rory_access import cases

# Template, prefix length, raw pad edits, final C-up stick, first freefall
# sample, expected X Y Z speed yaw lower floor. Comments identify survey row.
PICKS = [
('via1136', 26, {3610: (0, -66, 24)}, (-22, -128), 3686, (1446.3917236, -1942.5056152, -2715.4619141, 304.31130981, -4196.0, 1653.0)), # 18 27136
('near44', 41, {3603: (0, -50, 82)}, (-53, -124), 3736, (1455.7592773, -1942.2062988, -2760.0, 245.13970947, -13622.0, 1653.0)), # 1629 19204
('positive', 41, {3603: (0, 6, -109)}, (-50, -124), 3749, (1420.501709, -1942.6053467, -2760.0, 239.63867188, -15410.0, 1653.0)), # 2096 19972
('batch2-1181', 41, {3603: (0, -104, 120)}, (-56, -124), 3737, (1451.1157227, -1923.2491455, -2573.5578613, -249.97595215, 19688.0, 1653.0)), # 3250 18436
('fast44', 41, {}, (-38, -124), 3705, (2303.0688477, -1858.3953857, -1881.2999268, -283.8838501, -27181.0, 1652.0)), # 1669 23044
('fast44', 41, {3624: (0, 37, 102), 3625: (0, -104, -80)}, (-79, -124), 3711, (2325.8244629, -1940.0112305, -2760.4909668, 277.8838501, 24401.0, 1653.0)), # 1672 12548
('close', 41, {3602: (0, -26, 76)}, (-53, -128), 3716, (2284.0820312, -1879.7471924, -2105.1696777, -258.21014404, -26010.0, 1652.0)), # 2285 19200
('batch2-1181', 41, {3602: (0, -104, -77)}, (-53, -119), 3714, (2281.5031738, -1862.4862061, -1931.0354004, -273.6159668, -25665.0, 1652.0)), # 3346 19209
('positive', 42, {3624: (0, -31, -93), 3625: (0, -11, 11), 3626: (0, 2, 27)}, (-49, -125), 3704, (2276.0390625, -1934.6234131, -2638.1286621, 284.56048584, 2540.0, 1653.0)), # 2164 20227
]


def rows():
    for name, length, changes, final, t, expected in PICKS:
        walk, pads = plan(dict(template=name, length=length, changes=changes, final=final))
        yield name+str(t), walk, pads, t, expected
    _, walk, pads, _ = next(row for row in cases() if row[0]=="25077")
    yield "quick3688", walk, pads, 3688, (2303.5042, -1942.6053, -2731.6311, 302.784, 7978, 1653)


def dist(p):
    return hypot(p["x"]-1480, p["z"]+2786.16)


def compact(p):
    return (p["action"], *(round(v, 6) for v in fields(p)), p["vx"], p["vz"], p["pushes"])


def survey(file):
    counts = Counter()
    bounds = {}
    def minimum(name, value, b, k):
        if name not in bounds or value < bounds[name][0]:
            bounds[name] = value, b, k

    with file.open() as lines:
        for line in lines:
            b,k,t,x,y,z,s,yaw,f,prev,last,vx,vz = map(float, line.split())
            b,k = int(b),int(k)
            counts["all"] += 1
            if y >= -2024:
                counts["box"] += 1
                separation = max(-vx if x<1456 else 0,
                                 vx if x>1520 else 0,
                                 vz if z>-2750 else 0)/abs(s)
                minimum("separating fraction", separation,b,k)
                assert separation>.398 and abs(s)>239 and y<-556
            if y < -2020.605347:
                continue
            counts["relaxed"] += 1
            d = hypot(x-1480, z+2786.16)
            speed = abs(s)
            outward = ((x-1480)*vx+(z+2786.16)*vz)/d
            minimum("distance", d,b,k)
            minimum("outward", outward,b,k)
            minimum("fraction", outward/speed,b,k)
            minimum("magnitude", speed,b,k)
            minimum("negative height", -y,b,k)
            counts["negative Z"] += vz < 0
            counts["southwest"] += vz < 0 and vx < 0
            assert d>35.5 and speed>239 and y<-556 and outward/speed>.408
            if y < -1942.605347:
                continue
            counts["high"] += 1
            minimum("high negative magnitude", -speed,b,k)
            if speed>=300:
                counts["fast yaw", int(yaw)] += 1
    print("projection", counts, bounds)


def all_sticks(g, held, start, checkpoint):
    # The saved game is just after the first drop. No buttons besides inherited A.
    tick = _driver()["S"]["tick"]
    best = 1e9
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(checkpoint)
            tick(g, (0,x,y), held)
            px,py,pz = g.read("gMarioState.pos")
            assert g.read("gMarioState.action")==0x0100088c
            d = hypot(px-1480, pz+2786.16)-dist(start)
            if d < best:
                best = d
                record = (x,y,px,py,pz,g.read("gMarioState.forwardVel"))
    print("minimum distance increase",best,record,flush=True)
    assert best>0


def run(movie, held, quick, every):
    g, s = _driver()["S"]["start"](movie, held)
    root = g.save_state()
    first = Counter()
    menu = Counter()
    records = []
    for name, walk, pads, t, expected in rows():
        g.load_state(root)
        checkpoints = {}
        turns = []
        for n in range(3585, t+3):
            if n in (walk, walk+1, t-2, t-1, t, t+1, t+2):
                checkpoints[n] = g.save_state()
            old = g.read("gMarioState.forwardVel")
            p = advance(g, s, pads.get(n, CENTER), held)
            if n>walk and p["speed"]*old<0:
                turns.append((n, p["wall"]))
            if n==t:
                print(name, held, "drop", compact(p), turns[-4:], flush=True)
                assert p["action"]=="freefall" and p["request"] and p["first"]
                assert all(abs(a-b)<.001 for a,b in zip(fields(p), expected))
                records.append(fields(p))
                start = p
            if n==t+1:
                assert not p["first"] and not p["request"]
        if every and held and t in (3686,3711):
            all_sticks(g, held, start, checkpoints[t+1])
        best = {}
        def track(tag, cost, info):
            if tag not in best or cost<best[tag][0]:
                best[tag] = cost, info
        for button in (0, B, Z, B|UP, Z|UP, UP):
            for _, x, y in ([CENTER] if quick else air_sticks()):
                g.load_state(checkpoints[t+1])
                p = advance(g, s, (button, x, y), held)
                first["tested"] += 1
                first[button,p["action"]] += 1
                first["pushes"] += bool(p["pushes"])
                first["toward"] += dist(p)<dist(start)
                first["southwest"] += p["vx"]<0 and p["vz"]<0
                first["clear"] += not p["first"] and not p["request"]
                if p["action"]=="freefall":
                    track("freefall", dist(p)-dist(start), ((button,x,y),compact(p)))
                if (x,y)==(0,0) and button in (B,Z):
                    print("first", name, button, compact(p))
                if p["pushes"] or dist(p)<dist(start) or (p["vx"]<0 and p["vz"]<0):
                    track("other",dist(p)-dist(start),((button,x,y),compact(p)))
        if not quick:
            for k,cp in checkpoints.items():
                for family, kind, seq in alternatives(pads.get(k,CENTER)):
                    g.load_state(cp)
                    tags = set()
                    for n in range(k,t+21):
                        pad = seq[n-k] if n-k<len(seq) else pads.get(n,CENTER)
                        p = advance(g, s, pad, held)
                        if not p:break
                        if "box" in p["events"] or "pickup" in p["events"]:
                            tags.add("box or pickup")
                        if n<=t:continue
                        if p["action"]=="freefall land" and p["floor"]==1541:
                            tags.add("land 1541")
                            track("landing", dist(p), ((k,family,kind,n),compact(p)))
                        if p["y"]>=-1943 and p["vx"]<0 and p["vz"]<0 and dist(p)<1400:
                            tags.add("both negative at height")
                            track("heading", -hypot(p["vx"],p["vz"]), ((k,family,kind,n),compact(p)))
                        if k>=t-2:
                            if dist(p)<dist(start):tags.add("closer late")
                            if p["pushes"]:tags.add("late walls")
                            if p["action"]=="ground pound land":
                                tags.add("late pound land")
                                track("pound",dist(p),((k,family,kind,n),compact(p)))
                    menu["tested"]+=1
                    menu.update(tags)
        for key,info in best.items():print("best",name,key,info,flush=True)
    print("first summary",held,first,flush=True)
    print("menu summary",held,menu,flush=True)
    return records


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--quick",action="store_true")
    ap.add_argument("--all-sticks",action="store_true")
    ap.add_argument("--survey",type=Path)
    opts=ap.parse_args()
    if opts.survey:
        survey(opts.survey)
    held=run(opts.movie,True,opts.quick,opts.all_sticks)
    up=run(opts.movie,False,opts.quick,opts.all_sticks)
    assert held==up

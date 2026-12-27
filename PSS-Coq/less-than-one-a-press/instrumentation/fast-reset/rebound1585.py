"""JP stick replays of flight plans for the immediate upper-arch relaunches."""
import argparse
from collections import Counter, defaultdict
import csv
from pathlib import Path
import math
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from arch_edge import (B, observe, aim, archpad, charged, check_a, screen, step, steer,
                       tick, alternatives, FIELDS, GOAL)

BUILD = Path(__file__).resolve().parents[2] / "build"


def guide(g, plan, j):
    first, through, limit, goal = plan
    if j <= through:
        return aim(g, first)
    d = (goal - g.read("gMarioState.faceAngle[1]") + 32768) % 65536 - 32768
    if d >= 512*math.sin(limit*math.pi/32768):
        return aim(g, limit)
    return aim(g, round(math.asin(max(-1, d/512))*32768/math.pi))


def opening(g, s, row, shift=0):
    n, x, y, a, t, b, r, age, rail = row[:9]
    controls = [(B,x,y)]
    for i in range(age+1):
        if i:
            controls.append(aim(g, a if i <= t else b))
        p = step(g,s,controls[-1],True)
        assert not GOAL.intersection(p["events"])
    assert p["action"] == "butt slide" and p["floor"] == rail
    controls.append(steer(g.read("gMarioState.slideYaw")+r+shift,p["cam"]))
    off = step(g,s,controls[-1],True)
    if not shift:
        assert tuple(off[k] for k in ("x","y","z","speed","yaw","floor")) == row[9:]
        assert off["action"] == "butt slide air" and off["timer"] == off["state"] == off["vy"] == 0
    return controls, off


def read_starts(path):
    rows = [tuple([*map(int,r[:9]),*map(float,r[9:])])
            for r in map(str.split,path.read_text().splitlines())]
    assert len(rows) == len(set(r[9:] for r in rows)) == 186
    return rows


def flight(g,s,plan,air):
    bounce = None
    for j in range(1,56):
        tick(g,guide(g,plan,j),True)
        check_a(g,True)
        if g.read("gMarioState.action") != air:
            break
        if not bounce and g.read("gMarioState.actionState"):
            bounce = (s.get(g.read("gMarioState.floor")),j,g.read("gMarioState.pos[1]"),
                      g.read("gMarioState.pos[2]"),g.read("gMarioState.vel[1]"))
    p = observe(g,s)
    return (*plan,*(bounce or (-1,0,0,0,0)),j,p["floor"],p["x"],p["z"],p["speed"],
            p["action"].replace(" ","_"))


def replay(movie,rows,source,dest):
    plans = defaultdict(set)
    for line in source.read_text().splitlines():
        v = line.split()
        plans[int(v[0])].add(tuple(map(int,v[3:7])))
    now = rows[0][0]
    g,s = charged(movie,True,now)
    hist = Counter()
    with dest.open("w") as out:
        for ix,row in enumerate(rows):
            while now < row[0]:
                tick(g,archpad(now),True)
                check_a(g,True)
                now += 1
            cp = g.save_state()
            _,off = opening(g,s,row)
            launch = g.save_state()
            for plan in sorted(plans[ix]):
                g.load_state(launch)
                result = flight(g,s,plan,off["act"])
                print(ix,*result,file=out)
                hist[result[4],result[5],result[-1]] += 1
            g.load_state(cp)
    print(sum(hist.values()),hist)


def refine(movie, rows):
    choices = [7,41,43,59,138,158]
    now = rows[choices[0]][0]
    g,s = charged(movie,True,now)
    counts = Counter()
    with (BUILD/"fine1585.txt").open("w") as out, (BUILD/"extra1585.txt").open("w") as extra:
        for ix in choices:
            row = rows[ix]
            while now < row[0]:
                tick(g,archpad(now),True)
                check_a(g,True)
                now += 1
            cp = g.save_state()
            for shift in range(-2048,16385,1024 if ix==7 else 2048):
                g.load_state(cp)
                _,off = opening(g,s,row,shift)
                if off["action"]!="butt slide air" or off["speed"]<=200:
                    continue
                assert off["timer"] == off["state"] == off["vy"] == 0
                print(*row[:6],row[6]+shift,*row[7:9],
                      *(off[k] for k in ("x","y","z","speed","yaw","floor")),file=extra)
                launch = g.save_state()
                if ix==7:
                    first = range(8704,11521,256)
                    times = range(7,14)
                    limits = range(4096,7681,512)
                else:
                    first = range(9216,12801,1024)
                    times = range(8,15,2)
                    limits = range(4096,8193,1024)
                for a in first:
                    for t in times:
                        for b in limits:
                            g.load_state(launch)
                            result = flight(g,s,(a,t,b,0),off["act"])
                            print(ix,shift,*result,file=out)
                            counts[result[5],result[-1]] += 1
            g.load_state(cp)
            print(ix,sum(counts.values()),counts,flush=True)


def align(movie,rows):
    # Re-steer the strongest floor 985 entries toward the width of the stairs.
    results = [r for r in map(str.split,(BUILD/"fine1585.txt").read_text().splitlines())
               if r[0]=="7" and r[-1]=="butt_slide"]
    # At most four plans per takeoff input.
    best = Counter()
    g,s = charged(movie,True,rows[7][0])
    cp = g.save_state()
    with (BUILD/"stairs1585.txt").open("w") as out:
        for r in sorted(results,key=lambda r:-float(r[14])):
            shift,a,t,b = map(int,r[1:5])
            if best[shift]>=4:
                continue
            best[shift] += 1
            g.load_state(cp)
            _,off = opening(g,s,rows[7],shift)
            launch = g.save_state()
            for h in range(640,1281,16):
                g.load_state(launch)
                result = flight(g,s,(a,t,b,h),off["act"])
                print(7,shift,*result,file=out)
    print("targeted stair runs",sum(best.values())*41)


LINES = {
    # Launch index, relative offset on the ground, steering plan, bounce age
    "far": (7,6144,(9728,12,4608,0),15),
    "stairs": (7,5120,(9984,11,5120,1264),15),
    "late": (59,6144,(10240,12,5120,0),16),
    "high": (56,0,(16384,6,4096,0),14),
}


def compare(g,s,checkpoints,controls):
    ends, goals = Counter(),Counter()
    first, resets = [],[]
    for i,(cp,prev) in checkpoints.items():
        for family,label,seq in alternatives(controls[i]):
            g.load_state(cp)
            old = prev
            for k in range(16):
                p = step(g,s,seq[k] if k<len(seq) else controls[i+k],True)
                goals.update(GOAL.intersection(p["events"]))
                if old["action"]=="butt slide air" and p["action"]=="butt slide":
                    first.append((p["z"],p["speed"],i,family,label))
                if old["action"]!="butt slide air" and p["action"]=="butt slide air":
                    resets.append((p["speed"],p["z"],i,family,label))
                old = p
            ends[old["action"]] += 1
    print("alternatives",sum(ends.values()),ends,goals)
    print("furthest touchdown",max(first,default=None),"fastest reset",max(resets,default=None))
    assert not goals


def verify(movie,rows,writer):
    for name,(ix,shift,plan,age) in LINES.items():
        row = rows[ix]
        n = row[0]
        launch = row[7]+1
        for history in ("held","release","up"):
            g,s = charged(movie,history!="up",n)
            if history=="held":
                start = g.save_state()
                controls,_ = opening(g,s,row,shift)
                g.load_state(start)
            states, checkpoints = [],{}
            for i in range(launch+73):
                j = i-launch
                if history=="held" and j>0:
                    if name=="stairs" and j in (1,8,9,13,14,15,16,29,30,31,37,38,39,40,41,42,43,45,47,49,51,53,54,55,56,57):
                        checkpoints[i] = g.save_state(),states[-1]
                    controls.append(guide(g,plan,j) if j<=40 or (name=="late" and j<=42)
                                    else aim(g,0))
                held = history=="held" or (history=="release" and j<=age)
                p = step(g,s,controls[i],held)
                assert GOAL.isdisjoint(p["events"])
                states.append(p)
                writer.writerow([name,history,n+i,j,*controls[i],int(held),*(p[k] for k in FIELDS)])
            path = states[launch:]
            bounce = path[age]
            assert bounce["floor"]==1585 and bounce["state"]==1 and bounce["vy"]==2*age
            land = next(j for j,p in enumerate(path) if p["action"]!="butt slide air")
            p = path[land]
            print(name,history,"bounce",n+launch+age,round(bounce["z"],3),
                  "next vy",path[age+1]["vy"],"end",n+launch+land,p["floor"],
                  *(round(p[k],3) for k in ("x","z","speed")))
            if checkpoints:
                assert abs(path[40]["z"]-4495.735)<.001 and path[40]["floor"]==1783
                assert path[42]["speed"]==98 and path[48]["floor"]==1803
                assert path[58]["action"]=="butt slide air" and path[58]["timer"]==0
                compare(g,s,checkpoints,controls)


def report(build):
    def stair(r):
        return math.hypot(max(-6588-float(r[13]),float(r[13])+6178,0),5117-float(r[14]))
    for key in ("jp","fine","stairs"):
        results = [r for r in map(str.split,(build/(key+"1585.txt")).read_text().splitlines())
                   if r[-1]=="butt_slide"]
        if key=="jp":
            for r in results:
                r.insert(1,"0")
        print(key,len(results),"landings",Counter(int(r[7]) for r in results))
        assert all(r[6]=="1585" and float(r[14])<5117 for r in results)
        print("furthest", *max(results,key=lambda r:float(r[14])))
        print("nearest stairs", *min(results,key=stair))
        aligned = [r for r in results if -6588<=float(r[13])<=-6178]
        if aligned:
            print("aligned",len(aligned),*max(aligned,key=lambda r:float(r[14])))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--export",action="store_true")
    parser.add_argument("--verify-only",action="store_true")
    opt = parser.parse_args()
    path = BUILD/"starts1585.txt"
    if opt.export:
        with path.open("w") as out:
            for row in screen(opt.movie,BUILD/"edge-final.txt"):
                print(*row,file=out)
        return
    rows = read_starts(path)
    if not opt.verify_only:
        replay(opt.movie,rows,BUILD/"bounces1585.txt",BUILD/"jp1585.txt")
        refine(opt.movie,rows)
        align(opt.movie,rows)
        report(BUILD)
    with (BUILD/"trace1585.csv").open("w",newline="") as out:
        writer = csv.writer(out)
        writer.writerow(["line","history","poll","age","buttons","stickX","stickY","held",*FIELDS])
        verify(opt.movie,rows,writer)


if __name__ == "__main__":
    main()

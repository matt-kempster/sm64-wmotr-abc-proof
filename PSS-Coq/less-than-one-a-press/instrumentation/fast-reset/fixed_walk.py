"""Which exact last-walk angles can Fixed R add without moving the starting point?"""
import argparse
from collections import defaultdict

from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import CENTER, UP, tick
from fixed_r import R, start
from heading_replays import late_choices, remaining_choices
from movement1512 import advance

walk = runpy.run_path(str(HERE.parent/"rear-walk/walk.py"))
wrap = walk["wrap"]


def turn(h, cam, stick):
    return wrap(h + min(2048,max(-2048,wrap(cam+stick-h))))


def physical(g):
    return tuple(g.read("gMarioState."+k) for k in (
        "action","faceAngle[1]","forwardVel","floor","actionState","actionArg",
        "pos[0]","pos[1]","pos[2]","vel[0]","vel[1]","vel[2]","slideVelX","slideVelZ"))


OUT = Path("build/pss-tyler/fixed-r")


def branch(g, held, pads, seeds, first, end, last):
    g.load_state(seeds[first])
    for n in range(first,last):
        b,x,y = pads[n]
        tick(g,(b|R if n<=end else b,x,y),held)


def departures(g, s, held, ref, pads, seeds, last, best, base, name, starts, records):
    """Generate the road calculator input from actual JP departures only."""
    by_window = defaultdict(list)
    for goal,(t,end,xy,_,_) in best.items():
        by_window[t,end].append((goal,xy))
    accepted = new = 0
    for (t,end),values in by_window.items():
        branch(g,held,pads,seeds,t,end,last)
        assert physical(g)==ref
        cp = g.save_state()
        for goal,xy in values:
            g.load_state(cp)
            tick(g,(UP,*xy),held)
            assert g.read("gMarioState.faceAngle[1]")==goal
            tick(g,pads[last+1],held)
            if g.read("gMarioState.action")!=0x0400044a:
                continue
            speed = g.read("gMarioState.forwardVel")
            if speed > -300:
                continue
            accepted += 1
            new += goal not in base
            pos = g.read("gMarioState.pos")
            h = g.read("gMarioState.faceAngle[1]")
            k = s[g.read("gMarioState.floor")]
            index = len(records)+1
            print(11,index,last+1,*pos,speed,h,k,file=starts)
            records.append((index,name,t,end,*xy,goal,int(goal not in base)))
    print("decelerating",name,held,accepted,new,flush=True)


def run(movie,held,starts,records):
    g,s = start(movie,held)
    root = g.save_state()
    sticks = walk["sticks"](g)
    for name,pads in list(late_choices()) + [(n,p) for n,p,_,_ in remaining_choices()]:
        if name == "batch10-6917":
            continue  # same prefix as 6916 until the walk we vary
        last = max(pads)-1
        assert pads[last][0] == UP
        g.load_state(root)
        seeds = {}
        for t in range(3585,last):
            if t >= last-22:
                seeds[t] = g.save_state()
            tick(g,pads[t],held)
        seeds[last] = g.save_state()
        reference = physical(g)
        assert reference[0] == walk["WALK"] or name == "batch0-4828"
        h = reference[1]
        ref_cam = g.read("gMarioState.area.camera.yaw")
        base = {turn(h,ref_cam,a) for a in sticks}
        seen = set()
        best = {}
        modes = [(last,last)] + [(t,end) for t in seeds for end in range(t,last)]
        for t,end in modes:
            branch(g,held,pads,seeds,t,end,last)
            if physical(g)!=reference:
                continue
            cam = g.read("gMarioState.area.camera.yaw")
            if cam in seen:
                continue
            seen.add(cam)
            for a,xy in sticks.items():
                out = turn(h,cam,a)
                if out not in best:
                    best[out] = (t,end,xy,turn(h,ref_cam,a),cam)
        departures(g,s,held,reference,pads,seeds,last,best,base,name,starts,records)
        picks = [wrap(h-390),wrap(h+390),-5463,-5853,-5073,-5464,-5720,-5841,-5664,-5673]
        print("coverage",name,held,last,h,ref_cam,len(base),len(seen),len(best),
              "keys",[(k,best[k]) for k in picks if k in best and k not in base],flush=True)
        extras = []
        for goal in picks:
            if goal not in best or goal in base:
                continue
            t,end,xy,old,cam = best[goal]
            branch(g,held,pads,seeds,t,end,last)
            assert physical(g)==reference
            prev = None
            turns = []
            for n in range(last,3731):
                pad = (UP,*xy) if n == last else pads.get(n,CENTER)
                p = advance(g,s,pad,held)
                if p is None:
                    break
                if n==last:
                    assert p["action"] == "walking" and p["yaw"] == goal
                    first = p["speed"],p["wall"]
                if prev and prev["speed"]*p["speed"]<0 and p["wall"]:
                    turns.append((p["wall"],n,p["yaw"],round(p["speed"],4)))
                if set(p["events"])-{"air"}:
                    print("event",name,held,n,p["events"])
                prev = p
            extras.append((goal,first,turns[:4],[v for v in turns if v[0]==1189]))
        print("examples",name,held,extras,flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    args = parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    for held, label in ((True,"held"),(False,"up")):
        records=[]
        with (OUT/(label+".starts")).open("w") as starts:
            run(args.movie,held,starts,records)
        with (OUT/(label+".pads")).open("w") as f:
            for entry in records:
                print(*entry,file=f)

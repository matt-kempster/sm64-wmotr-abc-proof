"""JP controller-only floor 982 drops. No position or velocity changes."""
import argparse
from itertools import product
from math import hypot
from pathlib import Path
import runpy

S = runpy.run_path(str(Path(__file__).resolve().parents[1]/"air-1044/starts.py"))
E, N = S["E"], S["N"]
# One-based air-1044 row, controller prefix, walking change and C-up stick,
# last floor before the leaving quarter, freefall sample, speed, facing.
CASES = (
    (13010,"inner",3603,-22,17,-38,-87,1481,3680,306.863556,-27713),
    (2151,"via1136",3603,-12,-127,62,-78,1541,3687,303.213715,-4196),
    (32418,"close",3621,-85,34,-38,-87,1502,3700,-279.951355,-9205),
    (38498,"late",3602,111,28,-120,-120,1220,3692,-295.329620,24790),
)
STICKS = [(0,x,y) for x,y in product((-120,0,120),repeat=2)]


def replay(movie,held):
    g,floors = S["start"](movie,held)
    base = g.save_state()
    r = lambda k:g.read("gMarioState."+k)
    pushes = lambda:[p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]
    bits = lambda:(bool(g.read("gCameraMovementFlags")&0x2000), bool(r("input")&16))
    records = []
    def tick(pad=N):
        S["tick"](g,pad,held)
        walls = pushes()
        assert not any(a==903 and b in (1034,1038) for a,b in zip(walls,walls[1:]))
        return walls

    for row,name,t,x,y,u,v,last,k,speed,yaw in CASES:
        g.load_state(base)
        path = S["paths"]()[name][:]
        path[t-3585] = (path[t-3585][0],x,y)
        path[-2] = (8,u,v)
        turns = []
        for n in range(3585,k+1):
            prev = r("forwardVel")
            walls = tick(path[n-3585] if n-3585<len(path) else N)
            if n >= 3584+len(path):
                assert r("action") == (E["AIR"] if n==k else E["DECEL"])
                if prev*r("forwardVel")<0 and walls:
                    turns.append((n,walls[-1]))
        assert bits()==(True,True) and r("faceAngle[1]")==yaw
        assert abs(r("forwardVel")-speed)<1e-6 and floors[r("floor")]==1653
        print(row, held, turns, k, r("pos"), r("forwardVel"), walls, flush=True)
        records.append((row,turns,k,r("pos"),r("forwardVel"),walls))
        start = g.save_state()
        # Nine choices for three updates then nine for the rest of freefall.
        best = None
        box = None
        first = []
        near_wall = 0
        for a,b in product(STICKS,repeat=2):
            g.load_state(start)
            hit = False
            for i in range(1,47 if last==1220 else 21):
                walls = tick(a if i<=3 else b)
                if i==1:
                    assert bits()==(False,False)
                    first.append((r("forwardVel"), *r("vel")))
                X,Y,Z = r("pos")
                point = (hypot(X-919,Z+5600.55),k+i,X,Y,Z,a,b)
                point2 = (hypot(X+6385,Z-5770),k+i,X,Y,Z,a,b)
                best = min(best,point) if best else point
                box = min(box,point2) if box else point2
                if 756 in walls or 763 in walls:
                    hit = True
                if r("action")!=E["AIR"]:
                    break
            near_wall += hit
        spans = [(min(c),max(c)) for c in zip(*first)]
        records.append((row,best,box,spans,near_wall))
        print("first velocity ranges",spans,"nearest T11",best,"nearest box",box,"east wall",near_wall,flush=True)

        if last in (1481,1502):
            g.load_state(start)
            tick((0x2000,0,0))
            for i in range(2,17):
                tick()
            rail = floors[r("floor")]
            assert rail==(1169 if last==1481 else 1176)
            assert r("action")==0x0080023C and r("forwardVel")==0
            print("Z landing",k+16,rail,r("pos"))
            records.append((row,rail,r("pos")))
        if last==1502:
            g.load_state(start)
            walls = tick((0x4000,0,0))
            assert walls==[974,975] and r("action")==0x010208B0
            assert r("vel[0]")<0 and r("vel[2]")>0
            print("B",k+1,r("pos"),r("forwardVel"),r("vel"))
            records.append((row,r("pos"),r("forwardVel"),r("vel")))
            tick()
            assert r("forwardVel")==-16
        if last==1541:
            # Pick the largest speed on a finite grid at each air poll.
            # Restore the same input prefix while comparing candidate sticks.
            g.load_state(start)
            for i in range(1,21):
                before = g.save_state()
                best_speed = -1e9
                for dx,dy in product(range(-120,121,40),repeat=2):
                    if dx*dx+dy*dy < 72**2:
                        continue
                    g.load_state(before)
                    tick((0,dx,dy))
                    if r("forwardVel")>best_speed:
                        best_speed = r("forwardVel")
                        stick = (0,dx,dy)
                g.load_state(before)
                tick(stick)
                assert r("forwardVel")==best_speed and r("action")==E["AIR"]
                assert (best_speed>=306)==(i>=19)
                if i in (15,19,20):
                    print("gain",k+i,r("pos"),best_speed)
                    records.append((row,i,r("pos"),best_speed))
    return records


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    movie = ap.parse_args().movie
    inherited = replay(movie,True)
    released = replay(movie,False)
    assert inherited==released
    print("Matched both A histories.")

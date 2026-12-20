"""Conditional first butt-slide ground movement after 1055, batch2-1181.

Run with Wafel Python and Kieran's fast44 opening. The JP baseline uses only
controller inputs. The separate static calculation asks if a first slide
could leave the road in time to retain its high velocity. It never changes
a field in the game. See mario_step.c 258-345 and slide_phase.py.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from slide_phase import (CENTER, SINES, _driver, advance, angle, f, late_choices,
                         predict, snapshot, stick, wrap)
from wall_geometry import read_mesh


MESH = read_mesh()
GRID = defaultdict(list)
for key, (nx, ny, nz, off, v) in MESH.items():
    # Static PSS has no type 0x72, shell ride or moving platform on this road.
    # Match surface_load.c cell overlap and sorting by first vertex height.
    kind = 1 if ny > .01 else -1 if ny < -.01 else 0
    cells = [range((min(p[a] for p in v)-50)//1024,
                   (max(p[a] for p in v)+49)//1024+1) for a in (0, 2)]
    for x,z in product(*cells):
        GRID[kind,x,z].append(key)
for (kind,x,z), ids in GRID.items():
    ids.sort(key=lambda k: -kind*MESH[k][4][0][1])


def cell(x, z):
    assert -8192 < int(x) < 8192 and -8192 < int(z) < 8192
    return int(x)//1024, int(z)//1024


@lru_cache(None)
def surface(x, y, z, kind):
    for k in GRID[(kind,*cell(x,z))]:
        nx, ny, nz, off, v = MESH[k]
        for (u,_,w),(p,_,q) in zip(v,v[1:]+v[:1]):
            if kind*((w-z)*(p-u)-(u-x)*(q-w)) < 0:
                break
        else:
            h = f(-f(f(f(x*nx)+f(z*nz))+off)/ny)
            if kind*(y-f(h-kind*78)) >= 0:
                return k,h
    return None,20000.


def floor(x,y,z):
    return surface(int(x),int(y),int(z),1)


def push(x,y,z,r,log):
    # surface_collision.c fixes both query coordinates for the entire pass.
    ox,oz = x,z
    hits = []
    for k in GRID[(0,*cell(x,z))]:
        nx,ny,nz,off,v = MESH[k]
        a,b,c = v[0][1],v[1][1],v[2][1]
        if y<min(a,b,c)-5 or y>max(a,b,c)+5:
            continue
        d = f(f(f(f(nx*x)+f(ny*y))+f(nz*z))+off)
        if abs(d)>r:
            continue
        proj = abs(nx)>.707
        pos = (nx if proj else nz)>0
        pt = -z if proj else x
        for start,end in zip(v,v[1:]+v[:1]):
            u,w = (-start[2],-end[2]) if proj else (start[0],end[0])
            a = f(f(start[1]-y)*(w-u))
            b = f(f(u-pt)*(end[1]-start[1]))
            if (a>b if pos else a<b):
                break
        else:
            hits.append(k)
            ox,oz = f(ox+f(nx*f(r-d))),f(oz+f(nz*f(r-d)))
    log.extend(hits)
    return ox,oz,hits[:4][-1] if hits else None


def setup(p):
    # mario.c update_mario_geometry_inputs. These pushes precede the action.
    log = []
    x,y,z = p["x"],p["y"],p["z"]
    x,z,_ = push(x,f(y+60),z,50,log)
    x,z,_ = push(x,f(y+30),z,24,log)
    fid,h = floor(x,y,z)
    assert fid and y <= f(h+100)
    return (x,y,z,fid),log


def movement(start,yaw,vx,vz):
    x,y,z,fid = start
    drops,log = [],[]
    for _ in range(4):
        ny = MESH[fid][1]
        u,w = f(x+f(ny*f(vx/4))),f(z+f(ny*f(vz/4)))
        u,w,_ = push(u,f(y+30),w,24,log)
        u,w,wall = push(u,f(y+60),w,50,log)
        k,h = floor(u,y,w)
        if not k:
            return "missing",log,wall,drops,(x,y,z,fid)
        drops.append(f(y-h))
        _,ceil = surface(int(u),int(f(h+80)),int(w),-1)
        air = y > f(h+100)
        if f((y if air else h)+160) >= ceil:
            return "ceiling",log,wall,drops,(x,y,z,fid)
        if air:
            return "air",log,wall,drops,(u,y,w,k)
        x,y,z,fid = u,h,w,k
    result = "ground"
    if wall:
        nx,_,nz,_,_ = MESH[wall]
        if not 10922 <= abs(wrap(angle(nx,nz)-yaw)) <= 21845:
            result = "wall"
    return result,log,wall,drops,(x,y,z,fid)


def baseline(movie,held):
    g, floors = _driver()["S"]["start"](movie,held)
    pads = dict(late_choices())["batch2-1181"]
    windows = {}
    for t in range(3585,3675):
        if t>=3666:
            start,pre = setup(p)
            before = snapshot(g)
            h,old,_,_,_,_,nx,nz = before
            # A change of floor at setup would need fresh slide parameters.
            assert start[3]==p["floor"] and (nx,nz)==(MESH[start[3]][0],MESH[start[3]][2])
            assert h==-13005 and old==-5463
            assert abs(wrap(angle(nx,nz)-h))<16384  # BEGIN_SLIDING selects butt slide
            j = (h & 65535)>>4
            speed = f(p["speed"]+1)
            expected = movement(start,h,f(speed*SINES[j]),f(speed*SINES[(j+1024)&4095]))
            windows[t] = start,before
        p = advance(g,floors,pads.get(t,CENTER),held)
        if t>=3666:
            result,log,wall,drops,end = expected
            action, = [e for e in g.frame_log() if e["type"]=="FLT_EXECUTE_ACTION"]
            assert tuple(action["pos"])==start[:3]
            assert p["action"]=="decelerating" and p["input"] & 0x18==0x18
            assert end==(p["x"],p["y"],p["z"],p["floor"])
            assert p["pushes"]==log and p["wall"]==wall
            assert (result=="wall")==(p["speed"]>0)
            print("JP",held,t,"setup",pre,"move",log,"floor",end[3],result)
    return windows


def study(windows):
    # Group equivalent raw sticks. Keep their multiplicities in every count.
    pads = Counter(stick(x,y) for x,y in product(range(-128,128),repeat=2))
    counts, peaks = defaultdict(Counter), {}
    floors = defaultdict(set)
    for t,(start,before) in windows.items():
        for pad,n in pads.items():
            delta,vector,s,vx,vz = predict(before,pad)
            result,log,wall,drops,end = movement(start,wrap(before[0]+delta),vx,vz)
            for label in (["all","exact"] if delta==390 else ["all"]):
                for key in ((label,t),(label,0)):
                    c = counts[key]
                    c["total"]+=n
                    c[result]+=n
                    if log:
                        c["push"]+=n
                    for k in set(log):
                        c[k]+=n
                    if drops:
                        peaks[key] = max(peaks.get(key,(-1e9,)),(max(drops),t,vx,vz))
                    floors[key].add(end[3])
        for label in ("all","exact"):
            key = label,t
            print(key,counts[key],"max signed drop",peaks[key],"floors",sorted(floors[key]),flush=True)
    for label,total in (("all",589824),("exact",2996)):
        key = label,0
        c = counts[key]
        expected_hits = 65536 if label=="all" else 304
        assert c["total"]==total and c["ground"]==total-expected_hits
        assert c["wall"]==c["push"]==c[1014]==expected_hits
        assert peaks[key][0]<0
        print(key,counts[key],"max signed drop",peaks[key],"floors",sorted(floors[key]))


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    args = parser.parse_args()
    windows = baseline(args.movie,True)
    assert windows==baseline(args.movie,False)
    study(windows)

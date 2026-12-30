"""Reproduce JP checkpoints from controller input for the cast comparison.
Use the existing PSS Wafel JP pilot runtime. No state changes inside PSS.
"""
import csv
import sys
from pathlib import Path
from itertools import groupby

sys.path.insert(0, str(Path(__file__).resolve().parent))
from arch_edge import charged, archpad, tick, aim, B, check_a, observe, step
from rory_arch import E

P = Path(__file__).resolve().parents[2]
BASE = P.parents[2] / "build/pss-tyler"
OUT = P / "build/cast_routes"


def row(g, s):
    p = observe(g, s)
    return [p[k] for k in ("floor", "x", "y", "z", "speed", "yaw", "floorHeight")] + [
        g.read("gMarioState." + k) for k in ("slideYaw", "slideVelX", "slideVelZ")] + [p["cam"]]


def records():
    source = (P/"build/edge-final.txt").read_text().splitlines()
    data = [r.split() for r in source]
    def top(lines,n):
        return sorted(lines, key=lambda r: float(r[14]), reverse=True)[:n]
    selected = top(data,160) + top([r for r in data if r[0]=="2103"],25) + [r for r in data if r[10]!="1427"]
    plans = sorted(set(tuple(map(int, r[:7])) for r in selected))
    assert len(plans)==222
    movie = BASE / "into1044/fast44.m64"
    now = plans[0][0]
    g, s = charged(movie, True, now)
    success=0
    for n, group in groupby(plans, lambda r:r[0]):
        while now<n:
            tick(g,archpad(now),True)
            check_a(g,True)
            now+=1
        saved=g.save_state()
        for plan in group:
            _,x,y,first,through,second,rel=plan
            g.load_state(saved)
            off=step(g,s,(B,x,y),True)
            assert off["action"]=="butt slide air", (plan,off)
            for i in range(1,39):
                tick(g,aim(g, first if i<=through else second),True)
                check_a(g,True)
                if g.read("gMarioState.action")!=off["act"]:
                    break
            p=observe(g,s)
            if p["action"]=="butt slide":
                assert not p["request"] and not p["first"]
                success+=1
                yield (*plan,n+i,*row(g,s))
        g.load_state(saved)
    print("grounded",success)


def easy():
    # Start counting movements on the first forward input, after the idle warp.
    with (OUT/"walk").open("w") as out:
        for held in (True,False):
            g=E["STAGE"]["enter_slide"](held)
            surfaces={g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
                      for i in range(1126)}
            for n in range(1,121):
                tick(g,(0,0,80),held)
                check_a(g,held)
                p=observe(g,surfaces)
                if p["floor"] in (787,788):
                    print(int(held),n,p["act"],p["floor"],p["x"],p["y"],p["z"],p["floorHeight"],p["speed"],p["yaw"],file=out)


def export():
    OUT.mkdir(exist_ok=True)
    easy()
    with (OUT/"landings").open("w") as f:
        for rec in records():
            print(*rec,file=f)


if __name__=="__main__":
    export()

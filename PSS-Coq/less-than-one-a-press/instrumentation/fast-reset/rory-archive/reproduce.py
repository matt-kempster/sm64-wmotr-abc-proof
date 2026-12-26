"""Reproduce the exploratory JP checks that preceded the fixed arch replays.

The lower-corner experiment supplies the starting pose. The arch experiments
use only controls after the ordinary PSS warp. Use the JP Wafel Python.
"""
import argparse
from bisect import bisect
from collections import Counter
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
from air_landing import air_sticks
from rory_arch import charged, archpad, tick, B, UP, advance, enter
from rory_pin import S, initial, compact, BRAKE


def supplied(movie):
    g, floors = S["start"](movie, True)
    cp = g.save_state()
    for speed in (46.900001525878906, 71.40007019042969, 71.4, 93, 125, 160, 221, 281.9):
        initial(g, cp, floors, (1479.9991455078125, -1942.6053466796875,
                                 -2786.16455078125, speed, -24544))
        peak = 0
        for i in range(1,2500):
            p = advance(g, floors, (UP,0,0), True)
            if not p:
                break
            if speed < 47 and i in (1,2,3,100,800,1800,1867,1868):
                print(i, compact(p))
            if p["act"] != BRAKE or p["floor"] not in (1220,1541) or p["speed"] > 315:
                break
            peak = p["speed"]
        print(speed, i, peak, compact(p) if p else "left level")


def find_walk(movie):
    w = runpy.run_path(str(HERE.parent / "rear-walk" / "walk.py"))
    g, floors = enter(movie, True)
    cp = g.save_state()
    sticks = w["sticks"](g)
    angles = sorted(sticks)
    wrap = w["wrap"]

    def aim(a):
        h = wrap(a - g.read("gMarioState.area.camera.yaw"))
        i = bisect(angles,h)
        k = min(angles[i-1], angles[i % len(angles)], key=lambda t:abs(wrap(t-h)))
        return 0, *sticks[k]

    for x in (27,28,26,29,25,24):
        g.load_state(cp)
        for n in range(462,502):
            pad = (0,x,127) if n < 480 else (B if n == 480 else 0,0,127)
            tick(g,pad,True)
        road = g.save_state()
        for plane in range(31650,32801,20):
            g.load_state(road)
            pads = []
            for n in range(502,515):
                pad = aim(plane if n < 510 else -24569)
                tick(g,pad,True)
                pads.append(pad)
            yaw = g.read("gMarioState.faceAngle[1]")
            if not -24576 <= yaw <= -24561:
                continue
            X,_,Z = g.read("gMarioState.pos")
            if abs(X-Z-3124) > 16 or Z < -965.99:
                continue
            for n in range(515,542):
                p = advance(g,floors,(UP,0,0),True)
                if p["action"] != "braking":
                    break
            if p["action"] == "braking" and p["floor"] == 1220 and abs(p["z"]+1644) < 30:
                print(x,plane,X,Z,pads,compact(p))
                return
    raise RuntimeError("No arch contact")


def launches(movie, output):
    g, floors = charged(movie, True, 535)
    result = Counter()
    rows = 0
    with output.open("x") as out:
        for n in range(535,2104):
            if n >= 2070 or n % 8 == 0 or 1014 <= n <= 1028:
                root = g.save_state()
                seen = set()
                for _,x,y in air_sticks():
                    g.load_state(root)
                    p = advance(g, floors, (B,x,y), True)
                    result[p["action"]] += 1
                    if p["action"] != "butt slide air":
                        continue
                    key = tuple(p[k] for k in ("x","y","z","speed","yaw","floor","vy"))
                    if key not in seen:
                        seen.add(key)
                        print(n,x,y,*key,file=out)
                        rows += 1
                g.load_state(root)
            tick(g,archpad(n),True)
    print(rows, result)
    assert rows == 996 and result == {"butt slide":14537, "butt slide air":998}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--supplied", action="store_true")
    group.add_argument("--walk", action="store_true")
    group.add_argument("--launches", type=Path)
    opt = parser.parse_args()
    if opt.supplied:
        supplied(opt.movie)
    elif opt.walk:
        find_walk(opt.movie)
    else:
        launches(opt.movie, opt.launches)

"""Greedy JP forward acceleration on high exits after 1187 and 1188.
Compare the same 40 full-stick candidates per poll as target-falls.py.
"""
import argparse
from itertools import product
import json
import sys
from math import hypot
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from drop_checks import CASES, plan
from turn_before_drop import CENTER, EVENTS, _driver, advance, tick

GRID = [(0,x,y) for x,y in product(range(-120,121,40),repeat=2)
        if x*x+y*y >= 72**2]


def gain(movie,held):
    cases = json.loads(CASES.read_text())
    g,s = _driver()["S"]["start"](movie,held)
    root = g.save_state()
    rows = []
    for name in ("via1188","via1187"):
        g.load_state(root)
        case = cases[name]
        _,pads = plan(case)
        t = case["predicted"]["t"]
        for i in range(3585,t+1):
            p = advance(g,s,pads.get(i,CENTER),held)
            assert not EVENTS.intersection(p["events"])
        assert abs(p["speed"]-case["predicted"]["speed"])<.00001
        print(name,held,flush=True)
        for k in range(t,t+21):
            stick = CENTER
            if k>t:
                start = g.save_state()
                def speed(pad):
                    g.load_state(start)
                    tick(g,pad,held)
                    return g.read("gMarioState.forwardVel")
                stick = max(GRID,key=speed)
                g.load_state(start)
                p = advance(g,s,stick,held)
            assert p["action"]=="freefall" and not EVENTS.intersection(p["events"])
            d = hypot(p["x"]-919,p["z"]+5600)
            row = (k,stick,p["speed"],p["x"],p["y"],p["z"],d)
            rows.append(row)
            print(*row)
    return rows


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    movie = ap.parse_args().movie
    a = gain(movie,True)
    b = gain(movie,False)
    assert a==b
    print("Both histories matched.")

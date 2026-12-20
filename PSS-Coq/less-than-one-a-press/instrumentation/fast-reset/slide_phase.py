"""JP controller replays and a separate conditional first-slide calculation.

Run with the Wafel pilot Python and the fast44 opening. Kieran made the
recordings and nim identified T11. Only controller inputs are changed.
The calculation uses the observed angles and velocities, never editing
the game. It models just the slide update before a new ground step.
"""
import argparse
from collections import Counter
from ctypes import c_float
from itertools import product
from math import sqrt, hypot
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
DOCS = HERE.parents[1] / "docs"
sys.path[:0] = [str(HERE), str(DOCS)]
from controller_starts import _driver, CENTER, Z, UP
from heading_replays import late_choices
from movement1512 import advance
from wall_geometry import read_sines, _shared_words, MATH

model = runpy.run_path(str(DOCS / "yaw-costs.py"))
wrap, slide = model["wrap"], model["slide"]
SINES = read_sines()
ATAN = _shared_words(MATH, "math_util", "gArctanTable", 1025,
                     r"Init_int16 \(Int\.repr \(?(-?\d+)\)?\)")


def f(x):
    return c_float(x).value


def length(x, z):
    return f(sqrt(f(f(x*x)+f(z*z))))


def angle(x, z):
    a, b = abs(x), abs(z)
    if not a and not b:
        return 0
    h = ATAN[int(f(f(min(a,b)/max(a,b))*1024+0.5))]
    if a > b:
        h = 16384 - h
    if z < 0:
        h = 32768 - h
    return wrap(-h if x < 0 else h)


def stick(raw_x, raw_y):
    def axis(u):
        return u-6 if u >= 8 else u+6 if u <= -8 else 0
    x, z = axis(raw_x), -axis(raw_y)
    mag = length(x, z)
    if mag > 64:
        x, z, mag = f(x*f(64/mag)), f(z*f(64/mag)), 64
    return angle(x,z), f((mag/64)**2)


def snapshot(g):
    r = lambda field: g.read("gMarioState."+field)
    assert r("forwardVel") < 0 and r("floor.type") in (0,121)
    return (r("faceAngle[1]"), r("slideYaw"), r("area.camera.yaw"),
            r("slideVelX"), r("slideVelZ"), r("floor.type"),
            r("floor.normal.x"), r("floor.normal.z"))


def predict(before, pad):
    # mario_actions_moving.c 159-273. Negative speed, ordinary slide terrain
    # or SURFACE_NO_CAM_COL_SLIPPERY. The stick axes use the old slideYaw.
    h, old, cam, x, z, kind, nx, nz = before
    rel, mag = pad
    j = ((rel+cam-old) >> 4) & 4095
    side, forward = SINES[j], SINES[(j+1024)&4095]
    accel, base = (8,0.96) if kind == 121 else (10,0.98)
    loss = f(f(f(mag*forward)*f(0.02))+f(base))
    speed = length(x,z)
    x = f(x+f(f(f(z*mag)*side)*f(0.05)))
    z = f(z-f(f(f(x*mag)*side)*f(0.05)))
    changed = length(x,z)
    assert speed and changed
    x, z = f(f(x*speed)/changed), f(f(z*speed)/changed)
    slope = f(accel*length(nx,nz))
    k = (angle(nx,nz)>>4) & 4095
    x = f(f(x+f(slope*SINES[k]))*loss)
    z = f(f(z+f(slope*SINES[(k+1024)&4095]))*loss)
    direction = angle(x,z)
    yaw, negative = slide(h, direction)
    return wrap(yaw-h), direction, -length(x,z) if negative else length(x,z), x, z


def sweep(t, state, sticks, goal):
    counts = Counter()
    best = None
    for x,y,pad in sticks:
        delta, vector, speed, vx, vz = predict(state, pad)
        counts[delta] += 1
        if delta == goal and speed < 0 and (best is None or speed < best[0]):
            best = speed,x,y,vector,vx,vz
    assert sum(counts.values()) == 65536
    print("conditional",t,"range",min(counts),max(counts),"distinct",len(counts),
          "goal",goal,"count",counts[goal],"best",best,flush=True)
    return best


def verify_flat(g, floors, pads, held):
    """Replay both signs on 1790. Compare one Z press with and without C-up."""
    for t in range(3585,3625):
        advance(g,floors,pads[t],held)
    cp = g.save_state()
    for turn, last, xy, entry, stop in (
            (-390, pads[3625], (-123,-70), -6144, 3631),
            (390, (0,-71,-128), (40,-68), -6084, 3632)):
        g.load_state(cp)
        start = advance(g,floors,last,held)
        assert start["action"] == "walking" and start["floor"] == 1790
        assert start["yaw"] == entry and start["speed"] < -360
        delta, h, speed, vx, vz = predict(snapshot(g),stick(*xy))
        assert delta == turn
        seed = g.save_state()
        for buttons in (Z, Z|UP):
            g.load_state(seed)
            p = advance(g,floors,(buttons,*xy),held)
            assert p["action"] == "crouch slide" and p["yaw"] == entry+turn
            assert (g.read("gMarioState.slideYaw"),p["speed"],p["vx"],p["vz"]) == (h,speed,vx,vz)
            old = start
            for t in range(3626,stop+1):
                if t > 3626:
                    p = advance(g,floors,CENTER,held)
                travel = hypot(p["x"]-old["x"],p["z"]-old["z"])
                if t <= 3628 or t == stop:
                    print("JP",held,turn,buttons,t,p["action"],p["yaw"],p["speed"],
                          "travel",round(travel,6),"wall",p["wall"])
                if t == 3627 and buttons == Z:
                    assert abs(p["speed"]) < 97
                    break
                if 3627 <= t < stop:
                    assert p["action"] == "braking" and p["yaw"] == entry+turn
                if t == stop:
                    assert (p["action"],p["speed"],p["wall"]) == ("braking stop",0,770)
                old = p


def replay(movie, held, sticks, witnesses):
    g, floors = _driver()["S"]["start"](movie, held)
    root = g.save_state()
    verify_flat(g,floors,dict(late_choices())["batch2-1181"],held)
    for name, pads in late_choices():
        g.load_state(root)
        last = max(pads)+75
        flags = Counter()
        for t in range(3585,last+1):
            if name == "batch2-1181" and 3666 <= t <= 3674:
                before = snapshot(g)
                checkpoint = g.save_state()
            p = advance(g,floors,pads.get(t,CENTER),held)
            assert p
            if t == last-58:
                assert p["wall"] == 770 and p["speed"] > 0
            if t > last-58:
                flags[p["input"] & 0x18, p["action"]] += 1
            if name == "batch2-1181" and 3666 <= t <= 3674:
                assert before[:2] == (-13005,-5463)
                assert angle(*before[-2:]) == g.read("gMarioState.floorAngle")
                if held:
                    witnesses[t] = before, sweep(t,before,sticks,390)
                expected, best = witnesses[t]
                assert before == expected and best and best[3] == 20153
                # Try the actual pad on the actual decelerating branch.
                g.load_state(checkpoint)
                actual = advance(g,floors,(0,best[1],best[2]),held)
                fields = ("action","yaw","speed","x","y","z","vx","vz","pushes")
                assert all(actual[k] == p[k] for k in fields)
                assert actual["input"] & 0x18 == 0x18
                # Resume from the original controller history for the next comparison.
                g.load_state(checkpoint)
                advance(g,floors,CENTER,held)
        assert flags == {(0x18,"decelerating"):58}
        assert p["wall"] == (1190 if name == "batch10-6917" else 1189)
        print(name,held,last,flags,flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    args = parser.parse_args()
    all_sticks = [(x,y,stick(x,y)) for x,y in product(range(-128,128),repeat=2)]
    witnesses = {}
    for held_a in (True,False):
        replay(args.movie,held_a,all_sticks,witnesses)
    assert len(witnesses) == 9
    print("Checked conditional slide candidates against",2*len(witnesses),"JP deceleration polls.")

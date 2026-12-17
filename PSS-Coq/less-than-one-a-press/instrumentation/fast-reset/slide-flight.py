"""JP replay and prepared facing changes on the last braking poll at 1136."""
import argparse
from collections import Counter
from math import hypot, sin, cos, pi
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("east-brake.py")))
S, N = R["S"], R["N"]
B, AIR, KB, SLIDE = 0x4000, 0x0300088E, 0x010208B0, 0x00840452


def test(movie, held, sweep):
    g, ids = S["start"](movie, held)
    r = lambda k: g.read("gMarioState."+k)
    tick = lambda p=N: S["tick"](g, p, held)
    walls = lambda: tuple(e["surface"]+683 for e in S["ENTRY"]["pushes"](g))
    speed = lambda: hypot(r("vel[0]"), r("vel[2]"))
    path = S["paths"]()["fast44"][:25]+[(0,*xy) for xy in R["R"]["EAST"][:20]]
    path += [(0,*xy) for xy in R["TURN"]]+[(0x2008,21,-120)]+[N]*24
    for p in path:
        tick(p)
    assert 3584+len(path)==3660 and r("action")==R["BRAKE"]
    assert r("faceAngle[1]")==1507 and ids[r("floor")]==1416
    assert r("forwardVel")==-322.186767578125
    cp = g.save_state()

    def show(n):
        print(held, n, hex(r("action")), *r("pos"), *r("vel"), speed(),
              r("forwardVel"), r("faceAngle[1]"), ids[r("floor")], walls(), flush=True)

    # Same B input with and without a supplied facing.
    tick((B,94,-58))
    show(3661)
    assert r("action")==SLIDE
    tick()
    show(3662)
    assert speed()<100
    g.load_state(cp)
    g.write("gMarioState.faceAngle[1]",8832)
    tick((B,94,-58))
    show(3661)
    assert r("action")==AIR and r("forwardVel")==-319.6544189453125
    assert ids[r("floor")]==1653
    drop = g.save_state()
    tick()
    show(3662)
    assert r("action")==KB and walls()==(942,943) and 317.304<speed()<317.305
    tick()
    show(3663)
    assert r("forwardVel")==-16 and abs(speed()-16)<0.001
    if not sweep:
        return
    tests = air = 0
    best = (0,)
    first = None
    for a in range(1504,14200,16):
        for j in range(16):
            g.load_state(cp)
            g.write("gMarioState.faceAngle[1]", a)
            t = (a-r("area.camera.yaw"))*2*pi/65536+j*pi/8
            pad = B, round(110*sin(t)), round(-110*cos(t))
            tick(pad)
            tests += 1
            if r("action")!=AIR:
                continue
            air += 1
            if first is None:
                first = (a,pad)
            tick()
            assert r("action")==KB
            best = max(best, (speed(),a,pad))
            tick()
            assert r("forwardVel")==-16
    print(held, tests, air, first, best, flush=True)
    assert (tests,air)==(12704,938)
    counts = Counter()
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(drop)
            tick((0,x,y))
            assert r("action")==KB
            counts[walls()] += 1
            tick()
            assert r("action")==KB and r("forwardVel")==-16
    print(held,counts,flush=True)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--sweep",action="store_true")
    args = parser.parse_args()
    for held in (True,False):
        test(args.movie,held,args.sweep)

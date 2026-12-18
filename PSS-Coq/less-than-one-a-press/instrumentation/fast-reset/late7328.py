"""JP movement and action checks on the two-heading fast route. See late7328.md.

Start with Kieran's opening, normal PSS entry, the 982 charge and row 13292.
The first heading is supplied on 3618. nim identified T11. Every later input
on the main branch is a controller poll. The finish comparisons supply
a second heading. Separate repeat-turn diagnostics supply the documented
position, heading, floor or speed changes.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from controls import MASKS, movement
from fast1001 import controls, ROUTES, TURNS, _driver, _suffix, tick, CENTER, observe


def verify(movie, held, sweep):
    g, surfaces = _driver()["S"]["start"](movie, held)
    pads = controls(13292)
    def advance(pad=CENTER, keep=held):
        tick(g, pad, keep)
        assert g.read("gPlayer1Controller.buttonPressed") & 0x8000 == 0

    def state():
        pushes = tuple(e["surface"]+683 for e in g.frame_log() if e["type"] == "FLT_WALL_PUSH")
        return movement(g, surfaces), pushes

    # The fastest freefall in the finite grid began with bend-inputs row 21674.
    root = g.save_state()
    air_pads = [(0,-21,-117)] * 14 + [(0,-21,-126), (0,0,-117), (0,0,-117),
        (0,14,-60), (0,-28,-117), (0,-6,-5), (0,-7,-3), (0,-4,-6), (8,8,-128), (0,0,-120)]
    for t in range(3585,3619):
        advance(air_pads[t-3585] if t-3585 < len(air_pads) else CENTER)
    p = observe(g,surfaces)
    assert p["speed"] == -372.22637939453125 and p["yaw"] == 0
    g.write("gMarioState.faceAngle[1]", -5679)
    for t in range(3619,3686):
        advance()
        p = observe(g,surfaces)
        if t==3671:
            assert (p["wall"],p["yaw"])==(1191,-28815)
        if t==3684:
            assert p["speed"]==-306.22637939453125 and p["action"]=="freefall"
        if t in (3671,3684,3685):
            print("fastest",held,t,p["x"],p["z"],p["speed"],p["yaw"],p["wall"],p["action"])
    assert p["action"]=="freefall" and not p["first"] and not p["request"]
    g.load_state(root)
    for t in range(3585, 3619):
        advance(pads[t-3585] if t-3585 < len(pads) else CENTER)
    p = observe(g, surfaces)
    x,z,v,first,_ = ROUTES[13292]
    assert (p["x"],p["z"],p["speed"],p["yaw"]) == (x,z,v,0)
    g.write("gMarioState.faceAngle[1]", first)
    before, trace, turns = {}, {}, []
    for t in range(3619, 3685):
        if t >= 3663:
            before[t] = g.save_state()
        advance()
        p = observe(g, surfaces)
        if p["speed"]*v < 0:
            turns.append((t,p["wall"]))
        v = p["speed"]
        if t >= 3663:
            trace[t] = state()
        if t >= 3671:
            assert (p["yaw"],p["speed"]) == (-28809, -318.6427001953125 + (t-3671))
            assert p["request"] and p["first"] and p["mode"] == 9
            assert p["action"] == ("freefall" if t==3684 else "decelerating")
            if 3672 <= t <= 3676:
                assert not p["pushes"]
            print(held, t, p["x"],p["z"],v,p["yaw"],p["floor"],p["action"],p["pushes"])
    assert turns == TURNS
    assert set(w for t in range(3677,3684) for w in trace[t][1]) == {1186,1185,1183,890}
    air = g.save_state()
    for b, x, y in ((0,0,0),(0,-120,0),(0,120,0),(0x4000,0,0),(0x2000,0,0),(0x6000,0,0)):
        g.load_state(air)
        advance((b,x,y))
        p = observe(g,surfaces)
        assert not p["first"] and not p["request"]
        assert p["action"]==("dive" if b&0x4000 else "ground pound" if b else "freefall")
        print("3685",held,b,x,p["action"],p["x"],p["z"],p["yaw"],p["speed"],
              p["vx"],p["vz"],p["first"],p["request"])
    # Sample 3673 is two movements after leaving 1191. Compare every yaw
    # in the successful movement interval and its immediate neighbors.
    suffix = _suffix("fast-5057")
    for a in range(-7329, -7312):
        g.load_state(before[3674])
        g.write("gMarioState.faceAngle[1]", a)
        events = {}
        for t in range(3674,3852):
            advance(suffix[t+2-3585] if 3679 <= t <= 3737 else CENTER)
            if g.read("gCurrLevelNum")!=27 or g.read("gCurrentArea").is_null():
                break
            p = observe(g,surfaces)
            if t == 3674:
                assert p["wall"] == 1189 and p["yaw"] == -21650-a
            if t == 3680 and -7328 <= a <= -7314:
                assert p["floor"] == 1033
            for tag in ("pair","box","child","pickup"):
                if tag in p["events"]:
                    events.setdefault(tag,t)
        print("finish",held,a,events)
        expected = {"pair":3678} if -7328 <= a <= -7314 else {}
        if expected and held:
            expected.update(box=3739,child=3748,pickup=3851)
        assert events == expected
    # Compare heading-only at the measured 3671 position, reversed speed
    # and heading at 3670, then a separate nearby 3670 start in the model.
    cases = [("reversal",3670),("heading",3671),("offset",3670)]
    for case, t0 in cases + [(str(x),3671) for x in range(9)]:
        g.load_state(before[t0+1])
        if case=="offset":
            for i,u in enumerate([1641.5,-2279.444091796875,-6230.]):
                g.write(f"gMarioState.pos[{i}]",u)
            g.write("gMarioState.floorHeight",-2279.444091796875)
            g.write("gMarioState.floor",g.address("sSurfacePool[819]"))
        if case.isdigit():
            dx = 23496*8+int(case)
            g.write("gMarioState.pos[0]",1620.32958984375+dx/8192)
        if t0==3670:
            g.write("gMarioState.forwardVel",-319.6427001953125)
        g.write("gMarioState.faceAngle[1]",-4832)
        speed=g.read("gMarioState.forwardVel")
        contacts=[]
        for k in range(1,16):
            advance()
            p=observe(g,surfaces)
            assert "pair" not in p["events"]
            if p["speed"]*speed<0:
                turns_by_quarter=[[] for _ in range(5)]
                q=0
                for e in g.frame_log():
                    if e["type"]=="FLT_BEGIN_MOVEMENT_STEP":
                        q+=1
                    if e["type"]=="FLT_WALL_PUSH":
                        turns_by_quarter[q].append(e["surface"]+683)
                assert q==4 and turns_by_quarter[4][-1]==p["wall"]
                contacts.append((k,p["wall"],p["yaw"]))
                print(case,held,t0+k,p["x"],p["z"],p["speed"],p["yaw"],p["wall"],turns_by_quarter)
            speed=p["speed"]
            if case=="offset":
                if k==1:
                    assert (p["x"],p["z"],speed)==(1610.9853515625,-6254.9169921875,318.6427001953125)
                if k==10:
                    assert (p["x"],p["z"],speed)==(1050.522216796875,-5623.23583984375,-309.6427001953125)
        if case=="offset":
            assert contacts==[(1,1191,-7438),(4,1037,-10770),(7,1190,-10880),
                              (10,1037,-7328),(13,1191,-4942)]
        elif case=="heading":
            assert contacts[3]==(10,1038,456)
        elif case=="reversal":
            assert contacts[1]==(4,1034,-2986)
        elif int(case)>=7:
            assert contacts[3:]==[(10,1037,-7328),(13,1191,-4942)]
        else:
            assert contacts[3]==(10,1038,456)
    if sweep:
        for keep in ([True,False] if held else [False]):
            total = polls = 0
            def branch(t0, pads):
                nonlocal total, polls
                g.load_state(before[t0])
                for t,pad in enumerate(pads,t0):
                    advance(pad,keep)
                    current = state()
                    assert current == trace[t],(held,keep,t0,pad,t,current,trace[t])
                    polls += 1
                total += 1
            sticks = [(0,0),(8,0),(7,0),(-128,127),(127,-128)]
            for t0 in [3663,3670,3671,3672,3673,3674,3676,3677,3681,3683]:
                for b in MASKS:
                    for k, other in enumerate([b, 0, b ^ 0x603f]):
                        branch(t0, [(b if i%2==0 else other, *sticks[(i+2*k)%5])
                                    for i in range(3685-t0)])
            # Independent B/Z/L/R/C-up/C-down choices on the critical polls.
            subset = [b for b in MASKS if b & 3 == 0]
            assert len(subset) == 64
            for a,b in product(subset,repeat=2):
                branch(3673, [(a,127,127),(b,-128,-128)])
            print("sequences",held,keep,total,polls,flush=True)
        for t0 in [3671,3672,3673,3674]:
            g.load_state(before[t0])
            advance((0x1000,0,0))
            assert state()==trace[t0] and g.read("sCurrPlayMode")==2
            for i in range(17):
                advance((0x1000 if i==15 else 0,0,0))
                assert movement(g,surfaces)==trace[t0][0]
            assert g.read("sCurrPlayMode")==0
            for t in range(t0+1,3685):
                advance()
                assert state()==trace[t]
        print("pause and resume",held,4)
    return trace


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--sweep",action="store_true")
    args=parser.parse_args()
    held = verify(args.movie, True, args.sweep)
    up = verify(args.movie, False, args.sweep)
    assert held == up

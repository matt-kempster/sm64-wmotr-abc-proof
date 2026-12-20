"""JP controller tests for the C-up request on batch2-1181.

Keep A fixed before the normal window warp. Never edit the in-level state.
Movie samples use Kieran's opening. nim found T11.
"""
import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import CENTER, MOVE, UP, B, Z, _driver, tick
from heading_replays import late_choices
from movement1512 import advance

MOTION = ("x","y","z","vx","vy","vz","speed","yaw","floor","wall","pushes","act")
DECEL = 0x0400044a
# C buttons, R, L, B and Z, no new A. Start and the D-pad are separate.
BUTTONS = [(i & 63) | ((i & 192) << 7) for i in range(256)]


def show(label,t,p):
    print(label,t,p["action"],p["floor"],p["wall"],p["yaw"],round(p["speed"],6),
          "req",int(p["request"]),"bits",hex(p["input"]),"mode",p["mode"])


def equal(p,q):
    return all(p[k] == q[k] for k in MOTION)


def pause_test(g,s,held,seeds,pads,frames):
    from fixed_r import MENU
    total=0
    for t in range(3627,3675):
        g.load_state(seeds[t])
        b,x,y=pads.get(t,CENTER)
        p=advance(g,s,(b|0x1000,x,y),held)
        assert equal(p,frames[t]) and p["request"]
        for pad in MENU[1:]:
            tick(g,pad,held)
            assert g.read("gCameraMovementFlags") & 0x2000
        assert not (g.read("gCameraMovementFlags") & 0x8000)
        assert g.read("sSelectionFlags")==4
        for n in range(t+1,3703):
            p=advance(g,s,(0,71,-13) if n==3667 else CENTER,held)
            assert equal(p,frames[n]) and p["first"] and p["request"]
            assert (p["mode"],p["cam"])==(frames[n]["mode"],frames[n]["cam"])
            total+=1
    print("pause comparisons",held,48,total,flush=True)


def late_drop(g,s,root,held):
    # Batch 0, row 22973. A matched case where leaving the road really
    # does clear the request, on a detour through 1007 rather than 1014.
    g.load_state(root)
    pads=dict(enumerate(_driver()["S"]["paths"]()["fast44"],3585))
    pads[3626]=(UP,-28,-98)
    turns=[]
    for t in range(3585,3705):
        p=advance(g,s,pads.get(t,CENTER),held)
        if t>=3628 and p["wall"] and p["speed"]*prev["speed"]<0:
            turns.append(p["wall"])
        if t>=3702 or t==3627:
            show("detour",t,p)
        if t==3703:
            assert p["action"]=="freefall" and p["request"] and p["first"]
            assert abs(p["speed"]+285.88385)<.001
        prev=p
    print("detour order",turns)
    assert turns==[770,779,770,1128,1209,1055,1007,1201,1193,1188]
    assert not p["request"] and not p["first"]


def fast_drops(g,s,root,held):
    # Two alternate routes chosen from the archived starts by slide_gate.cpp.
    for when,order,yaw,speed in (
        (3670,[770,779,770,1130,1140],13004,318.88385),  # 0/23124
        (3680,[770,779,770,779,1212,1054,1019],-27644,308.88385),  # 10/304
    ):
        g.load_state(root)
        pads=dict(enumerate(_driver()["S"]["paths"]()["fast44"][:41],3585))
        if when==3670:
            pads[3624]=(0,-67,103)
            pads[3626]=(UP,-28,-90)
        else:
            pads[3604]=(0,*pads[3604][1:])
            pads.update(enumerate([(0,-59,-121),(0,-110,-123),(0,-126,-117),
                                   (UP,-88,-116)],3623))
        pads[3627]=MOVE
        turns=[]
        for t in range(3585,when+1):
            p=advance(g,s,pads.get(t,CENTER),held)
            if t>=3628 and p["wall"] and p["speed"]*prev["speed"]<0:
                turns.append(p["wall"])
            prev=p
        show("fast drop",when,p)
        assert order==turns and p["first"] and p["request"]
        assert p["action"]=="freefall" and p["floor"]==1653
        assert p["yaw"]==yaw and abs(p["speed"]-speed)<.001
        cp=g.save_state()
        for pad in (CENTER,(0,71,-13),(B,71,-13),(Z,71,-13)):
            g.load_state(cp)
            p=advance(g,s,pad,held)
            show(str(pad),when+1,p)
            print("position and velocity",p["x"],p["y"],p["z"],p["vx"],p["vz"])
            assert not p["first"] and not p["request"]
            if pad[0]==B:
                assert p["action"]=="dive" and p["speed"]<50
            elif pad[0]==Z:
                assert p["action"]=="ground pound" and p["speed"]==0
            else:
                assert p["action"]=="freefall" and p["yaw"]==yaw and p["speed"]>306
                if pad==CENTER:
                    neutral=p
                else:
                    assert p["vx"]!=neutral["vx"] and p["vz"]!=neutral["vz"]
                if when==3670:
                    assert p["vz"]>100
                else:
                    assert p["vx"]<0 and p["vz"]<0


def trace(movie,held):
    g,s = _driver()["S"]["start"](movie,held)
    root = g.save_state()
    pads = dict(late_choices())["batch2-1181"]
    for t in range(3585,3625):
        tick(g,pads[t],held)
    frames, seeds = {}, {}
    print("A held",held)
    for t in range(3625,3901):
        if 3626 <= t <= 3674:
            seeds[t] = g.save_state()
        p = advance(g,s,pads.get(t,CENTER),held)
        if not p:
            break
        frames[t] = p
        if t in (3625,3626,3627,3628,3644,3665,3666,3667,3674,3702):
            show("base",t,p)
        if t>=3627 and (p["act"]!=DECEL or not p["first"] or not p["request"]):
            show("first change",t,p)
            for n in range(t+1,t+3):
                p=advance(g,s,CENTER,held)
                if p: show("later",n,p)
            break
    assert not frames[3625]["request"] and not frames[3626]["first"] and frames[3626]["request"]
    assert all(frames[t]["act"] == DECEL and frames[t]["first"] and frames[t]["request"]
               for t in range(3627,3703))
    assert all(frames[t]["input"] & 8 for t in range(3628,3703))
    assert frames[3665]["wall"]==1055 and frames[3674]["wall"]==1014
    print("through 3702",Counter((p["mode"],p["first"],bool(p["input"]&8))
                                 for t,p in frames.items() if 3627<=t<=3702))

    # In this pair center 3627 so walking can enter deceleration through
    # neutral input too. Change only the 3626 C-up tap between branches.
    paired = {}
    for tap in (False,True):
        g.load_state(seeds[3626])
        for t in range(3626,3630):
            pad = {3626:(UP if tap else 0,*pads[3626][1:]), 3628:(0,71,-13)}.get(t,CENTER)
            p=advance(g,s,pad,held)
            show("paired "+str(tap),t,p)
            paired[tap,t] = p
            print("xyz",p["x"],p["y"],p["z"],"camera yaw",p["cam"])
    for t in (3626,3627):
        a,b = paired[False,t],paired[True,t]
        assert equal(a,b) and equal(b,frames[t]) and a["cam"]==b["cam"]
        assert b["request"] and not a["request"]
    assert paired[False,3627]["act"]==DECEL
    assert paired[False,3628]["input"] ^ paired[True,3628]["input"] == 0x10
    assert paired[False,3628]["action"]=="butt slide"
    assert abs(paired[False,3629]["speed"]+97.1726)<.001
    assert all(equal(paired[True,t],frames[t]) for t in (3628,3629))

    # All examples share the last walking stick. Change only C-up timing.
    for name,press in (("omit",()),("delay",(3627,)),("hold",range(3626,3675))):
        g.load_state(seeds[3626])
        for t in range(3626,3675):
            _,x,y=pads.get(t,CENTER)
            p=advance(g,s,(UP if t in press else 0,x,y),held)
            if not p:
                break
            if t in (3626,3627,3628,3629,3667):
                show(name,t,p)
            if t==3626 or name=="hold":
                assert equal(p,frames[t])

    # Compare single-poll presses and the following seven updates with the
    # centered baseline. Each restored checkpoint is a real controller prefix.
    for t in (3627,3628,3645,3666,3667,3674):
        same=0
        changes=Counter()
        for b in BUTTONS:
            g.load_state(seeds[t])
            pad=(b,71,-13) if t!=3627 else (b,0,-120)
            for n in range(t,t+8):
                p=advance(g,s,pad if n==t else CENTER,held)
                if not p or not equal(p,frames[n]) or not (p["first"] and p["request"]):
                    changes[n]+=1
                    break
            else:
                same+=1
        assert same == len(BUTTONS) == 256
        print("button mask test",t,same,dict(changes),flush=True)
    # A held does not require a fresh edge. Inspect attack, C-down and neutral
    # bits independently and distinguish game-facing angles from intended ones.
    for b,x,y in (CENTER,(0,71,-13),(B|Z,71,-13),(2|4|1,71,-13),(UP,71,-13)):
        g.load_state(seeds[3667])
        p=advance(g,s,(b,x,y),held)
        show("stick "+str((b,x,y)),3667,p)
        print("intended",g.read("gMarioState.intendedYaw"),g.read("gMarioState.intendedMag"),
              "slide yaw",g.read("gMarioState.slideYaw"),"stored speed fields",
              g.read("gMarioState.slideVelX"),g.read("gMarioState.slideVelZ"))
        assert equal(p,frames[3667]) and p["first"] and p["request"]
        if x==71:
            assert g.read("gMarioState.intendedYaw")==1887
            assert g.read("gMarioState.intendedMag")==32
    late_drop(g,s,root,held)
    fast_drops(g,s,root,held)
    pause_test(g,s,held,seeds,pads,frames)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    args=parser.parse_args()
    for held in (True,False):
        trace(args.movie,held)

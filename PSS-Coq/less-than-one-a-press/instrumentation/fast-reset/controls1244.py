"""JP Wafel controller replay for the floor 1244 approach.

Use the existing castle setup, slide window and Kieran opening, with
inherited A or A up. The sole changes inside PSS are controller inputs.
"""
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))

from controller_starts import _driver, CENTER, MOVE, UP, B, Z, tick
from controller_observe import observe
from controller_transitions import alternatives, MOTION

MOVIE = Path("build/pss-tyler/into1044/fast44.m64")

# drop-direction/paths row 2686 (batch10-5570), then packed stick 19201.
PADS = dict(enumerate((
    (0, -15, -120), (0, -15, -119), (0, -15, -119), (0, -15, -119),
    (0, -15, -119), (0, -15, -119), (0, -16, -120), (0, -16, -120),
    (0, -16, -120), (0, -16, -120), (0, -17, -127), (0, -17, -127),
    (0, -17, -127), (0, -17, -121), (0, -18, -128), (0, 0, -117),
    (0, 0, -117), (0, -17, -118), (0, -28, -117), (1, -6, -5),
    (0, -7, -3), (0, -4, -6), (0, -94, 32), (0, -76, 24),
    (0, -90, 38), (0, -94, 32), (0, -94, 32), (0, -93, 2),
    (0, -95, 6), (0, -99, 36), (0, -95, 32), (0, -127, 61),
    (0, -128, 54), (0, -128, 57), (0, -97, 37), (0, -54, -93),
    (0, -53, 47), (0, -18, 76), (0, -53, -128), (0, -101, -126),
    (0, -120, -124), (0, -126, -108),
    (UP, -53, -127), MOVE,
), 3585))
assert max(PADS) == 3628


def advance(g, held, pad):
    tick(g, pad, held)
    assert not g.read("gMarioState.input") & 2  # INPUT_A_PRESSED
    assert not g.read("gMarioState.controller.buttonPressed") & 0x8000
    assert bool(g.read("gMarioState.controller.buttonDown") & 0x8000) == held


def read(g, surfaces):
    p = observe(g, surfaces)
    for key in ("slideVelX", "slideVelZ", "slideYaw"):
        p[key] = g.read("gMarioState." + key)
    return p


def line(i,p):
    print(i,p["action"],p["floor"],*(p[k] for k in (
        "x","y","z","speed","yaw","slideYaw","slideVelX","slideVelZ",
        "first","request","cam","pushes")))


def replay(held):
    print("held",held)
    g, surfaces = _driver()["S"]["start"](MOVIE,held)
    base, marks = {}, {}
    for n in range(3585, 3719):
        if (3602<=n<=3607 or 3620<=n<=3629 or n in (3677,3683,3684,3685,3686,3718)
                or 3704<=n<=3712):
            marks[n] = g.save_state()
        advance(g,held,PADS.get(n,CENTER))
        p = base[n] = read(g,surfaces)
        if n in marks or p["pushes"] or n>=3713:
            line(n,p)
    p = base[3711]
    assert (p["action"], p["floor"], p["yaw"], p["slideYaw"], p["cam"]) == (
        "decelerating", 1244, 1310, -4492, -31471)
    assert (p["x"], p["y"], p["z"], p["speed"]) == (
        2132.71923828125, -1289.3748779296875, 680.6943969726562, 277.7838439941406)
    assert (p["slideVelX"], p["slideVelZ"]) == (34.426578521728516, 275.6423034667969)
    assert all(base[j]["first"] and base[j]["request"] for j in range(3628,3718))
    assert base[3717]["action"]=="freefall" and base[3717]["floor"]==1652
    assert not base[3718]["first"] and not base[3718]["request"]
    return g, surfaces, base, marks


def check_sticks(g,surfaces,marks,held):
    for dx,dy,d in ((46,71,36),(47,73,58),(48,75,88),(50,78,66)):
        g.load_state(marks[3712])
        advance(g,held,(0,dx,dy))
        p = read(g,surfaces)
        intended = g.read("gMarioState.intendedYaw")
        mag = g.read("gMarioState.intendedMag")
        assert intended-p["slideYaw"]==d and mag==32
        assert p["action"]=="decelerating" and p["speed"]==276.7838439941406
        print("stick",dx,dy,"intended",intended,mag,"d",intended-p["slideYaw"],
              p["action"],p["first"],p["speed"],p["yaw"])


def late(g,surfaces,base,marks,held):
    # Test before and after the last sign change and the flat road.
    keys = MOTION + ("act", "slideVelX", "slideVelZ", "slideYaw")
    def compare(n,pads,stop):
        g.load_state(marks[n])
        changes = set()
        for j in range(n,stop+1):
            advance(g,held,pads[j-n] if j-n<len(pads) else CENTER)
            p=read(g,surfaces)
            if any(p[k]!=base[j][k] for k in keys):
                changes.add("motion/action")
            if not p["first"] or not p["request"]:
                changes.add("unlocked")
            if p["cam"]!=base[j]["cam"]:
                changes.add("cam")
        return changes

    results=Counter()
    for n in (3628,3629,3677,3683,3684,3685,3686,*range(3704,3713)):
        for family,choice,pads in alternatives(PADS.get(n,CENTER)):
            flags = compare(n,pads,3712)
            results["schedules"]+=1
            results.update(flags)
            if "motion/action" in flags or "unlocked" in flags:
                print("late change",n,family,choice,flags)
    print("late menu",dict(results),flush=True)

    # All subsets of B, Z, L, R and the C buttons. Five analog choices.
    results=Counter()
    for n in (3684,3705,3710,3712):
        for mask in range(256):
            buttons=(mask&63)|((mask>>6)<<13)
            for x,y in ((0,0),(0,-120),(-34,-128),(46,71),(-120,0)):
                end=3688 if n==3684 else 3712
                flags=compare(n,[(buttons,x,y)]*(end-n+1),end)
                results["schedules"]+=1
                results.update(flags)
                if "motion/action" in flags or "unlocked" in flags:
                    print("late change",n,mask,x,y,flags)
    print("late subsets",dict(results),flush=True)


def early(g,surfaces,base,marks,held):
    # Prefix interventions finish before the route is judged.
    # Restore the original suffix once the changed window is complete.
    score=Counter()
    best=None
    level=g.read('gCurrLevelNum')
    for n in (*range(3602,3608),*range(3620,3628)):
        for family,choice,pads in alternatives(PADS[n]):
            g.load_state(marks[n])
            score["schedules"]+=1
            first=next_action=late_action=None
            changed=False
            reached=rate=slid=high=False
            for j in range(n,3719):
                advance(g,held,pads[j-n] if j<n+len(pads) else PADS.get(j,CENTER))
                p=read(g,surfaces)
                if any(p[k]!=base[j][k] for k in MOTION+("act",)):
                    changed=True
                if first is None and "slide" in p["action"]:
                    first=(j,p["action"],p["floor"],p["speed"],p["yaw"])
                if j==n:next_action=p["action"]
                if j==3629:late_action=p["action"]
                if p["floor"]==1244:
                    reached=True
                    if p["y"]>=-1301:
                        high=True
                        if abs(p["speed"])>base[3711]["speed"]:rate=True
                        if "slide" in p["action"]:slid=True
                        if best is None or p["speed"]>best[0]:
                            best=(p["speed"],n,family,choice,j,p["action"],p["yaw"])
                if p["y"]< -6000 or g.read("gCurrLevelNum")!=level:
                    break
            for kind,ok in (("changed",changed),("reached",reached),("high",high),
                            ("high and faster",rate),("high and sliding",slid),
                            ("reached and changed",reached and changed)):
                if ok: score[kind]+=1
            if n==3627 or reached:
                print("early",n,family,choice,next_action,late_action,first,reached,high,changed,j)
    print("early menu",dict(score),"best",best,flush=True)


def sticks(g,surfaces,base,marks,held):
    p = base[3712]
    expected = (p["act"],p["speed"],p["yaw"],(p["x"],p["y"],p["z"]),
                (p["vx"],p["vy"],p["vz"]),p["floor"],p["slideVelX"],p["slideVelZ"],p["slideYaw"])
    changes=unlocked=0
    intended=set()
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(marks[3712])
            advance(g,held,(0,x,y))
            f = lambda k:g.read("gMarioState."+k)
            intended.add((f("intendedYaw"),f("intendedMag")))
            q = (f("action"),f("forwardVel"),f("faceAngle[1]"),tuple(f("pos")),
                 tuple(f("vel")),surfaces.get(f("floor")),f("slideVelX"),f("slideVelZ"),f("slideYaw"))
            changes += q != expected
            unlocked += not (f("input") & 0x10 and g.read("gCameraMovementFlags") & 0x2000)
    print("all sticks",held,"trials",65536,"distinct intentions",len(intended),
          "changed motion/action",changes,"unlocked",unlocked,flush=True)


def fall(g,surfaces,marks,held):
    from rory_landing import steer
    counts=Counter()
    walls=set()
    fastest={}
    for d in [None,*range(0,65536,2048)]:
        for button,t in ((0,0),(B,3718),(B,3719),(Z,3718),(Z,3719)):
            g.load_state(marks[3718])
            for n in range(3718,3779):
                f=lambda k:g.read("gMarioState."+k)
                _,x,y=CENTER if d is None else steer(f("faceAngle[1]")+d,f("area.camera.yaw"))
                advance(g,held,(button if n==t else 0,x,y))
                p=read(g,surfaces)
                walls.update(p["pushes"])
                if p["floor"]==1244 or p["y"]< -2200 or not (p["act"] & 0x800):
                    break
            key=(p["floor"],p["action"],p["y"]< -2200)
            counts[key]+=1
            if key not in fastest or p["speed"]>fastest[key][0]:
                fastest[key]=(p["speed"],d,button,t,n,p["x"],p["y"],p["z"],p["yaw"])
    print("fall",held,"walls",sorted(walls),flush=True)
    for key,count in counts.items():
        print("outcome",key,count,fastest[key],flush=True)


if __name__ == "__main__":
    for held in (True,False):
        g,surfaces,base,marks = replay(held)
        check_sticks(g,surfaces,marks,held)
        if "--late" in sys.argv:late(g,surfaces,base,marks,held)
        if "--early" in sys.argv:early(g,surfaces,base,marks,held)
        if "--sticks" in sys.argv:sticks(g,surfaces,base,marks,held)
        if "--fall" in sys.argv:fall(g,surfaces,marks,held)

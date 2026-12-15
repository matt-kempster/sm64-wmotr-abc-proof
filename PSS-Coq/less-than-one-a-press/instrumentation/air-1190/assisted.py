"""Prepared one-turn 1190 finish on the JP corner history. No new A press.

Supply a different position on the same floor plus speed and facing once
at sample 3709. The 1190 turn and all following movement use inputs only.
This does not establish a controller approach to the prepared point.
"""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PREV = HERE.parent / "air-1044"
R = runpy.run_path(str(PREV / "return.py"))
S = runpy.run_path(str(PREV / "starts.py"))
E, ENTRY, N = S["E"], S["ENTRY"], S["N"]
START = (1624.939453125, -2277.3046875, -5622.4072265625)
SPEED, YAW = -363.94189453125, -8146
# Stick-only inputs on the 58 updates after the pair. Z is pressed
# on update 59 at the box, long after landing on 1033.
STICKS = [
    (-68,-58), (-103,-33), (91,-61), (97,-52), (101,-43), (105,-33),
    (108,-22), (-75,80), (-85,70), (-94,58), (-100,45), (-105,31),
    (-109,17), (-110,3), (-109,-12), (-107,-26), (-102,-40), (-96,-53),
    (-88,-66), (-79,-77), (-73,-82), (-73,-82), (-73,-82), (-73,-82),
    (-73,-82), (-73,-82), (-73,-82), (-73,-82), (-73,-82), (-73,-82),
    (-73,-83), (-77,-79), (-82,-74), (-86,-68), (-88,-65), (-90,-64),
    (-90,-64), (-54,96), (-54,96), (-55,95), (-57,94), (-59,93),
    (-61,92), (-63,90), (-66,88), (-68,87), (-69,86), (-69,85),
    (-70,85), (-71,84), (-78,-78), (-77,-79), (-76,-79), (-76,-80),
    (-77,-78), (-78,-77), (-79,-76), (-80,-76),
]


def replay(movie, held):
    g, floors = S["start"](movie, held)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")

    def read(k):
        return g.read("gMarioState."+k)

    def step(p=N):
        S["tick"](g, p, held)

    def walls():
        return [e["surface"]+683 for e in ENTRY["pushes"](g)]

    def log(n):
        print(n, *read("pos"), read("forwardVel"), read("faceAngle[1]"),
              floors.get(read("floor"),-1), hex(read("action")), walls())

    pads = ENTRY["controls"](HERE.parent/"into-1042/inputs.csv",3585)["fast42"]
    _,a,b,c,*_ = R["ROUTES"]["corner"]
    pads[17:19] = [(0,*a),(0,*b)]
    pads[41] = (8,*c)
    for n in range(3585,3710):
        step(pads[n-3585] if n-3585<len(pads) else N)
    print("Corner through 3709, held",held)
    log(3709)
    assert read("pos")==[1608.358642578125,-2291.73291015625,-5809.3515625]
    assert read("forwardVel")==-277.60260009765625 and read("faceAngle[1]")==-9534
    assert floors[read("floor")]==1508 and read("action")==E["DECEL"]

    # This is the only assisted change after normal stage entry.
    for i,v in enumerate(START):
        g.write(f"gMarioState.pos[{i}]",v)
    g.write("gMarioState.floorHeight",START[1])
    g.write("gMarioState.forwardVel",SPEED)
    g.write("gMarioState.faceAngle[1]",YAW)
    log("prepared")
    for j in range(1,5):
        step()
        log(3709+j)
        assert walls()=={1:[1190],4:[903,1034]}.get(j,[])
        assert read("forwardVel")==-SPEED-j and read("faceAngle[1]")==-13504
    assert ENTRY["pair"](g) and read("action")==E["AIR"] and read("floorHeight")==-8191
    assert sum(e["type"]=="FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log())==3
    assert len(STICKS)==58
    child, events = None, {}
    for j in range(1,174):
        step((0,*STICKS[j-1]) if j<=58 else (0x2000,0,0) if j==59 else N)
        if j in (1,2,37,58,61,70,173):
            log(3713+j)
        if j==1:
            assert read("action")==E["LAND"] and floors[read("floor")]==1033
            assert read("forwardVel")==358.30828857421875
        if g.read(box+".oAction")==3:
            events.setdefault("break",j)
        if "break" in events and child is None:
            kids=[g.address(p) for p in pool if g.read(p+".behavior")==star
                  and g.read(p+".parentObj")==g.address(box)]
            if kids:
                child,=kids
                events["spawn"]=j
        if child is not None and read("usedObj")==child and read("action")==0x1904:
            events.setdefault("pickup",j)
    print("Events",events)
    if held:
        assert events=={"break":61,"spawn":70,"pickup":173}
    else:
        assert events=={}
    return events


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    args=parser.parse_args()
    replay(args.movie,True)
    replay(args.movie,False)

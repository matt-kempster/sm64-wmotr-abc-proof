"""JP controller approaches and supplied comparisons for the 997, 1198, 1191 route.
Use the Wafel interpreter with -B and the local movie. See link1198.md.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_observe import observe
from controller_starts import begin, tick, _driver, _suffix, CENTER

# Rows 14755 and 14969 of side1198.py's delayed table. Apply these
# stick pairs at 3602, 3603, then 3623 through 3627, ending with C-up.
ROWS = {
    14755: [(-127,84),(44,85),(-115,19),(-65,-119),(-51,-128),(-64,-128),(-43,-99)],
    14969: [(-127,84),(44,85),(-115,19),(-64,-128),(-58,-126),(-65,-126),(-53,-125)],
}


def approach(side, key):
    route = side[:38]
    a = [(0,x,y) for x,y in ROWS[key]]
    route[17:19] = a[:2]
    return route + a[2:-1] + [(8,*a[-1][1:]), (0,0,-120)]


def run(movie, held):
    g,s,base = begin(movie,held,"charge-982")
    for t in range(3582,3585):
        tick(g,base(t),held)
    cp = g.save_state()
    side = _driver()["S"]["paths"]()["side"]
    pads = _suffix("fast-5057")
    for key in ROWS:
        g.load_state(cp)
        for pad in approach(side,key):
            tick(g,pad,held)
        for t in range(3629,3670):
            tick(g,CENTER,held)
        p = observe(g,s)
        print("controller",held,key,p["x"],p["z"],p["speed"],p["yaw"])
        assert p["speed"]==317.3896179199219 and p["floor"]==1456
        before = g.save_state()
        for fast,turn,tune in [(False,False,True),(False,True,True),(True,False,True),
                               (True,True,False),(True,True,True)]:
            g.load_state(before)
            if fast:
                g.write("gMarioState.forwardVel",336.625)
            events, walls = {}, []
            last = g.read("gMarioState.forwardVel")
            for t in range(3670,3869):
                if t==3691 and turn:
                    g.write("gMarioState.faceAngle[1]",-7408)
                pad = pads[t-15-3585] if 3696<=t<=3754 else CENTER
                if tune:
                    pad = {3698:(0,19,108),3703:(0,69,83)}.get(t,pad)
                tick(g,pad,held)
                if g.read("gCurrLevelNum")!=27 or g.read("gCurrentArea").is_null():
                    break
                p = observe(g,s)
                if t<=3691 and p["speed"]*last<0:
                    walls.append((t,p["wall"]))
                last=p["speed"]
                if t in (3688,3690,3691,3695) and fast and turn and tune:
                    print(t,p["x"],p["z"],p["floor"],p["speed"],p["yaw"])
                for tag in ("pair","box","child","pickup"):
                    if tag in p["events"]:
                        events.setdefault(tag,t)
                if t==3697 and fast and turn:
                    assert p["floor"]==1033
            print(key,held,fast,turn,tune,walls,events,flush=True)
            if fast:
                assert walls[:3]==[(3670,997),(3680,1198),(3688,1191)]
                if turn:
                    assert walls[-1]==(3691,1189)
            expected = {"pair":3695} if fast and turn else {}
            if fast and turn and held and tune:
                expected.update(box=3756,child=3765,pickup=3868)
            assert events==expected


if __name__=="__main__":
    for held in (True,False):
        run(Path(sys.argv[1]),held)

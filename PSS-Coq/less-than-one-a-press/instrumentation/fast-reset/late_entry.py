"""JP inherited-A controller prefixes for positive-speed floor 1507 arrivals."""
from pathlib import Path
from collections import Counter
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import MOVE, CENTER, tick, B, Z, _driver
from controller_transitions import alternatives
from rear_incoming import opening, run_suffix, check_a, BUTT, AIR

BASE = Path("build/pss-tyler")
ROWS = {"bend": {5087: 3689, 34561: 3690}, "fast": {}}


def approaches():
    """Completed samples. After the last specified input use CENTER."""
    # air1044/starts, row 6766 (line 6765 with zero-based indexing).
    other = _driver()["S"]["paths"]()["via1135"][:]
    other[3603-3585] = (other[3603-3585][0], -118, -47)
    other[-2] = (8,-64,115)
    yield "air1044-6766",dict(enumerate(other,3585)),3696
    for key, filename in (("bend", "bend-inputs"), ("fast", "fast1205")):
        if not ROWS[key]:
            continue
        with (BASE / filename / "starts.jsonl").open() as source:
            for number, row in enumerate(source):
                if number in ROWS[key]:
                    pads = list(map(tuple, json.loads(row))) + [MOVE]
                    yield f"{key}-{number}", dict(enumerate(pads, 3585)), ROWS[key][number] + 7


def exercise(movie, name, pads, last):
    target = last - 7
    g,s = opening(movie, True, "982")
    refs, states = {}, {}
    def read(key):
        return g.read("gMarioState."+key)
    def motion():
        return (read("action"),read("forwardVel"),read("faceAngle[1]"),
                *read("pos"),*read("vel"),read("floor"))
    for p in run_suffix(g,s,True,3585,[pads.get(i,CENTER) for i in range(3585,last+1)]):
        n=p["sample"]
        if n>=target-8:
            states[n] = g.save_state()
            refs[n] = motion()
        if n==target:
            assert p["floor"]==1507 and p["yaw"]==-5792 and p["speed"]>=300
            assert p["turn"]==1189
            print(name,n,p["floor"],p["action"],p["speed"],p["yaw"],read("pos"))
    def compare(n,pads):
        g.load_state(states[n-1])
        result=set()
        for j,pad in enumerate(pads):
            tick(g,pad,True)
            check_a(g,True)
            if motion()!=refs[n+j]:
                result.add("motion")
            if not (g.read("gCameraMovementFlags")&0x2000):
                result.add("request_lost")
            if not (read("input")&0x10):
                result.add("input_lost")
            if any(e["action"] in (BUTT,AIR) for e in g.frame_log()
                   if e["type"]=="FLT_EXECUTE_ACTION"):
                result.add("slide")
        return result|{"trials"}

    menus=Counter()
    for n in range(target-7,target+2):
        for _,_,seq in alternatives(CENTER):
            menus.update(compare(n,seq+[CENTER]*(last-n+1-len(seq))))
    controls=Counter()
    for n in (target,target+1):
        for camera in range(64):
            for buttons in (0,B,Z,B|Z):
                for x,y in ((0,0),(7,0),(8,0),(-128,0),(127,0),(0,-128),(0,127),(9,60)):
                    controls.update(compare(n, [(camera|buttons,x,y)]*3))
    print(name,"menus",menus,"held",controls,flush=True)


if __name__=="__main__":
    for name,pads,last in approaches():
        exercise(Path(sys.argv[1]),name,pads,last)

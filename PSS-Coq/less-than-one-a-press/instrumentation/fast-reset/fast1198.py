"""JP comparison for fast1198.cpp. Only facing is supplied at the two marked polls."""
from pathlib import Path
import sys
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parent))
from controller_starts import _driver, _suffix, CENTER, MOVE, tick
from controller_observe import observe

# fast1205/starts row IDs. Each inherits fast44 through 3600.
SETUPS = {
    48: ([(0,-56,-124),(0,-25,-108),(0,50,-28)], (8,-123,-126),3618,-5720,-7344),
    5766: ([(0,0,-117),(0,-4,-106),(0,-16,-48)], (8,8,-45),3614,-5472,-7168),
}


def controls(key, fast):
    changed, up, *_ = SETUPS[key]
    return fast[:16]+changed+fast[19:22]+[up,MOVE]


def button_check(g,s,held):
    def movement():
        p=observe(g,s)
        return tuple(p[k] for k in ("x","y","z","yaw","speed","vx","vy","vz",
                                     "floor","wall","pushes","act","request","first"))
    cp=g.save_state()
    tick(g,CENTER,held)
    expected=movement()
    assert expected[-1] and expected[-2]
    for b,c,x,y in product((0,0x2000,0x4000,0x6000),range(64),(-120,0,120),(-120,0,120)):
        g.load_state(cp)
        tick(g,(b|c,x,y),held)
        assert movement()==expected
    g.load_state(cp)


def check(movie,held):
    session=_driver()["S"]
    g,s=session["start"](movie,held)
    cp=g.save_state()
    pads=_suffix("fast-5057")
    for key,(_,_,early,h,late) in SETUPS.items():
        g.load_state(cp)
        for pad in controls(key,session["paths"]()["fast44"]):
            tick(g,pad,held)
        for t in range(3609,early+1):
            tick(g,CENTER,held)
        p=observe(g,s)
        print("before",key,held,early,p["x"],p["z"],p["yaw"],p["floor"],p["speed"],p["first"])
        assert p["yaw"]==0 and p["first"]
        button_check(g,s,held)
        root=g.save_state()
        launch=3678 if key==48 else 3677
        for first,second,extra in [(False,False,False),(True,False,False),
                                   (True,True,False)]+([(True,True,True)] if key==5766 else []):
            g.load_state(root)
            if first:
                g.write("gMarioState.faceAngle[1]",h)
            events, walls = {}, []
            last = p["speed"]
            for t in range(early+1,3852):
                if t==launch-4 and first and not second:
                    assert observe(g,s)["floor"]==1508
                    button_check(g,s,held)
                if t==launch-4 and second:
                    g.write("gMarioState.faceAngle[1]",late)
                k=t-launch
                pad=pads[3680+k-3585] if 1<=k<=59 else CENTER
                if extra:
                    pad={3:(0,71,-84),59:(0,-109,-11),60:(0x2000,0,0)}.get(k,pad)
                tick(g,pad,held)
                if g.read("gCurrLevelNum")!=27 or g.read("gCurrentArea").is_null():
                    break
                q=observe(g,s)
                if t<=launch and last*q["speed"]<0:
                    walls.append((t,q["wall"]))
                last=q["speed"]
                if second and held and t in (3670,3671,launch-5,launch-4,launch,launch+2):
                    print(t,q["x"],q["z"],q["floor"],q["yaw"],q["speed"],q["wall"])
                if second and t==launch+2:
                    assert q["floor"]==1033
                for event in ("pair","box","child","pickup"):
                    if event in q["events"]:
                        events.setdefault(event,t)
            print(key,held,first,second,extra,walls,events,flush=True)
            if first:
                order = [w for t,w in walls]
                assert order[5:8]==[997,1198,1191]
                if second:
                    assert order[8:]==[1189]
            expected={"pair":launch} if second else {}
            if second and held and (key==48 or extra):
                expected.update(box=3739,child=3748,pickup=3851)
            assert events==expected


if __name__=="__main__":
    for held in (True,False):
        check(Path(sys.argv[1]),held)

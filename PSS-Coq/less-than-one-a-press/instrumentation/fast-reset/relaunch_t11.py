"""JP replay of a conditional double relaunch through nim's T11.

Use the same prehistory in the unchanged comparison. Each prepared run
supplies one incoming state. No Mario field is written after that point.
"""
import runpy
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from relaunch_local import HERE, SIN, CENTER, prepare, advance, check_a, same_query
from controller_starts import tick

ref = runpy.run_path(str(HERE.parent / "contact-306/slide-components.py"))
target = ref["REF"]["CORNER"]


def start(held):
    g = ref["E"]["STAGE"]["enter_slide"](held)
    surfaces = {g.address(f"sSurfacePool[{i}]"):
                683+i+sum(i >= c for c in (968,970,972,974,1094)) for i in range(1126)}
    for pad in ref["LOW"]["slide_pads"]()[0][:654]:
        tick(g, pad, held)
        check_a(g, held)
    return g, surfaces, g.save_state()


def incoming(g, cp, spent):
    # Two full neutral air movements. Keep the stored slide components
    # and camera history explicit as they influence the ground update.
    speed, yaw = 307.640472412109375, -14224
    row = dict(x=target[0], y=target[1], z=target[2], speed=speed, yaw=yaw)
    prepare(g, cp, row, spent=spent)
    a = (yaw % 65536)//16
    dx, dz = SIN[a], SIN[(1024+a)%4096]
    travel = speed*2 + 1.35
    xyz = (target[0]-travel*dx+1/8192, target[1]+99, target[2]-travel*dz+1/2048)
    v = speed+2.7
    for i, w in enumerate(xyz):
        g.write(f"gMarioState.pos[{i}]", w)
        g.write(f"gMarioObject.header.gfx.pos[{i}]", w)
        g.write(f"gMarioState.vel[{i}]", (v*dx,-48,v*dz)[i])
    g.write("gMarioState.forwardVel", v)
    g.write("gMarioState.peakHeight", xyz[1])


def replay(g, s, cp, held, spent):
    g.load_state(cp)
    if spent is not None:
        incoming(g, cp, spent)
    print("A held", held, "spent", spent, "start", g.read("gMarioState.pos"),
          g.read("gMarioState.forwardVel"))
    tail = ref["LOW"]["TAILS"]["delayed"].copy()
    tail[:59] = [(0,x,y) for x,y in ref["STICKS"]]
    events = {}
    checks = {-1: ("butt slide",1510), 0: ("butt slide air",1653),
              2: ("butt slide",1033), 3: ("butt slide air",1653)}
    seen = set()
    for i, pad in enumerate([CENTER, CENTER, (0,9,60)] + list(tail), -2):
        p = advance(g, s, pad, held)
        if not p:
            break
        check_a(g, held)
        if i in checks and spent is not None:
            assert (p["action"], p["floor"]) == checks[i]
            assert g.read("gMarioState.actionTimer") == g.read("gMarioState.actionState") == 0
            assert p["speed"] > 300
            if i == 0:
                assert same_query(g, s) == (1,"1:903/1034")
            seen.add(i)
        if spent == 1 and (i <= 3 or i in (62,71,174)):
            print(i, *(p[k] for k in ("action","floor","x","y","z","speed","yaw","pushes")))
        for e in {"box","child","pickup"}.intersection(p["events"]):
            events.setdefault(e, i)
    assert spent is None or seen == set(checks)
    print("events", events)
    expect = {"box":62, "child":71, "pickup":174} if held and spent is not None else {}
    assert events == expect


if __name__ == "__main__":
    for held in (True, False):
        g, surfaces, cp = start(held)
        for spent in (None, 0, 1):
            replay(g, surfaces, cp, held, spent)

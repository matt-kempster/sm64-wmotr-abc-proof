"""Select Fixed R at idle PSS entry, then replay Kieran's opening through 982.

From the workspace use the Wafel Python and build/pss-tyler/into1044/fast44.m64.
Movie sample labels exclude the thirteen setup polls at the idle spawn.
After the normal window warp only controller inputs change.
"""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, CENTER, tick
from heading_replays import late_choices
from movement1512 import advance

R = 0x10
START = (0x1000, 0, 0)
DOWN = (0, 0, -100)
RIGHT = (0, 100, 0)
MENU = (START, CENTER, CENTER, CENTER, DOWN, CENTER, DOWN, CENTER, RIGHT,
        CENTER, CENTER, START, CENTER)


def start(movie, held, fixed=True):
    """Return the JP game and floor map after movie sample 3584."""
    s = _driver()["S"]
    if not fixed:
        return s["start"](Path(movie), held)
    e = s["E"]
    g = e["STAGE"]["enter_slide"](held)
    assert g.read("gMarioState.action") == 0x0C400201
    assert g.read("sSelectionFlags") & 4
    for i, pad in enumerate(MENU, 1):
        tick(g, pad, held)
        if i == 9:
            assert g.read("gMenuLineNum") == 3
            assert g.read("gDialogCameraAngleIndex") == 2
    assert not g.read("sSelectionFlags") & 4
    assert not g.read("gCameraMovementFlags") & 0x8000
    for t, pad in e["inputs"](e["pads"](Path(movie))[:3584], held):
        e["advance"](g, held, pad)
    assert t == 3584 and g.read("gMarioState.forwardVel") == e["PEAK"]
    floors = {g.address(f"sSurfacePool[{i}]"):
              683 + i + sum(i >= c for c in (968, 970, 972, 974, 1094))
              for i in range(1126)}
    return g, floors


def compare(movie, held):
    g, floors = start(movie, held)
    pads = dict(late_choices())["batch2-1181"]
    for t in range(3585, 3625):
        tick(g, pads[t], held)
    cp = g.save_state()
    keys = ("act", "yaw", "speed", "x", "y", "z", "vx", "vy", "vz",
            "floor", "wall", "pushes", "first", "request")
    trials = {}
    for name, press in (("no R", ()), ("early", (3625,)),
                        ("long", range(3630, 3671)), ("late", (3664, 3665))):
        g.load_state(cp)
        rows = trials[name] = {}
        for t in range(3625, 3703):
            b, x, y = pads.get(t, CENTER)
            pad = (b | (R if t in press else 0), x, y)
            rows[t] = advance(g, floors, pad, held)
            assert rows[t] is not None
            if t in (3625, 3626, 3627, 3665, 3702):
                p = rows[t]
                print("held" if held else "up", name, t, p["cam"], p["yaw"],
                      p["speed"], p["action"], p["wall"])

    baseline, early = trials["no R"], trials["early"]
    assert all(baseline[3625][k] == early[3625][k] for k in keys)
    assert (baseline[3625]["cam"], early[3625]["cam"]) == (-3490, 692)
    assert baseline[3626]["speed"] == early[3626]["speed"] == -359.0986022949219
    assert (baseline[3626]["yaw"], early[3626]["yaw"]) == (-5463, -4096)
    assert early[3626]["wall"] == 698 and early[3627]["yaw"] == -32768
    assert early[3665]["speed"] == 0
    assert baseline[3665]["wall"] == 1055 and baseline[3665]["yaw"] == -13005
    assert baseline[3702]["wall"] == 1189 and baseline[3702]["yaw"] == -13643
    assert baseline[3702]["speed"] == 283.0986022949219
    assert baseline[3665]["cam"] == -12357
    for name, camera in (("long", -4353), ("late", -19092)):
        rows = trials[name]
        assert rows[3665]["cam"] == camera
        assert all(rows[t][k] == p[k] for t, p in baseline.items() for k in keys)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    print("A history, R schedule, sample, camera yaw, facing, speed, action, wall")
    for value in (True, False):
        compare(parser.parse_args().movie, value)

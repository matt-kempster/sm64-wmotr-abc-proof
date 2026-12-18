"""JP comparisons for position1136.md. These tests supply the indicated
horizontal shifts or angles, unlike the controller screen in early1136.py.
"""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import begin, tick, CENTER
from controller_observe import observe

# Pads on 3610 through 3635 of the +1098 walk, after fast44 through 3609.
WALK = [(0,8,-49),
        (0,40,-63),
        (0,73,-67),
        (0,67,-35),
        (0,24,-11),
        (0,59,-16),
        (0,41,-14),
        (0,29,-17),
        (0,65,-62),
        (0,15,-13),
        (0,46,-55),
        (0,32,-27),
        (0,55,-37),
        (0,121,-64),
        (0,19,-11),
        (0,95,-84),
        (0,80,-59),
        (0,39,-25),
        (0,48,-25),
        (0,62,-25),
        (0,25,-11),
        (0,35,-55),
        (0,13,-21),
        (0,-8,-128),
        (8,-40,-112),
        (0,0,-120)]


def place(g, surfaces, x, y, z, floor):
    g.write("gMarioState.pos", [x, y, z])
    g.write("gMarioState.floorHeight", y)
    g.write("gMarioState.floor", next(a for a, i in surfaces.items() if i == floor))


def turns(g, surfaces, held, start, end):
    rows = {}
    previous = observe(g, surfaces)
    order = []
    for n in range(start + 1, end + 1):
        tick(g, CENTER, held)
        p = rows[n] = observe(g, surfaces)
        if p['speed'] * previous['speed'] < 0:
            order.append(p['wall'])
        previous = p
    return rows, order


def summary(p):
    return tuple(p[k] for k in ("x", "y", "z", "speed", "yaw", "floor"))


def test_pads(movie, held):
    """Two freely chosen consecutive pads, with A fixed by the history."""
    from itertools import product
    g, surfaces, base = begin(movie, held, "fast-5057")
    options = [(b | z | cu | cd, x, y)
               for b,z,cu,cd,x,y in product((0,0x4000), (0,0x2000), (0,8), (0,4),
                                             (-100,0,100), (-100,0,100))]
    fields = ("action","pos","vel","forwardVel","faceAngle[1]","floor","wall")

    def snapshot():
        return (tuple(g.read("gMarioState." + key) for key in fields),
                g.read("gMarioState.input") & 16, g.read("gCameraMovementFlags") & 0x2000,
                tuple(e["surface"] for e in g.frame_log() if e["type"] == "FLT_WALL_PUSH"))

    def test(label):
        root = g.save_state()
        tick(g, CENTER, held)
        one = snapshot()
        tick(g, CENTER, held)
        two = snapshot()
        for first in options:
            g.load_state(root)
            tick(g, first, held)
            assert snapshot() == one, (label, first)
            cp = g.save_state()
            for last in options:
                g.load_state(cp)
                tick(g, last, held)
                assert snapshot() == two, (label, first, last)
        print("matched", held, label, len(options)**2, flush=True)
        g.load_state(root)

    test("3629-30")
    tick(g, CENTER, held)
    early = g.save_state()
    for yaw in (1129,1130):
        g.load_state(early)
        g.write("gMarioState.faceAngle[1]", yaw)
        for n in range(3630, 3673):
            tick(g, CENTER, held)
        test(("3673-74",yaw))


def compare(movie, held):
    g, surfaces, base = begin(movie, held, "rear-aim")
    for n in range(3607, 3658):
        pad = base(n) if n < 3610 else WALK[n-3610] if n <= 3635 else CENTER
        tick(g, pad, held)
    p = observe(g, surfaces)
    assert (p["x"], p["yaw"], p["speed"]) == (-6560.96240234375, 1098, -331.08380126953125)
    place(g, surfaces, p["x"] + 586, -3777.10718, p["z"], 1413)
    rows, order = turns(g, surfaces, held, 3657, 3682)
    print("east by 586", held, order, summary(rows[3659]), summary(rows[3674]), summary(rows[3682]))
    assert order == [1135, 1009, 1200]
    assert rows[3674]['yaw'] == 2630 and rows[3674]['speed'] == -314.08380126953125

    g, surfaces, base = begin(movie, held, "fast-5057")
    tick(g, CENTER, held)
    assert g.read("gMarioState.faceAngle[1]") == 0
    checkpoint = g.save_state()
    for h in range(1120, 1131):
        g.load_state(checkpoint)
        g.write("gMarioState.faceAngle[1]", h)
        prefix, order = turns(g, surfaces, held, 3629, 3670)
        before_turn = g.save_state()
        post, more = turns(g, surfaces, held, 3670, 3684)
        assert order + more[:1] == [1135, 1009, 1205, 1014, 1201, 1191]
        assert post[3671]["yaw"] == h - 33174
        assert not any("pair" in p["events"] for p in post.values())
        print("first change", h, held, summary(post[3671]), more)
        if h >= 1129:
            g.load_state(before_turn)
            for n in range(3671, 3675):
                tick(g, CENTER, held)
            saved = g.save_state()
            for late in range(-7408, -7393):
                g.load_state(saved)
                g.write("gMarioState.faceAngle[1]", late)
                events = {}
                for n in range(3675, 3854):
                    tick(g, base(n), held)
                    p = observe(g, surfaces)
                    if n == 3682:
                        assert p["floor"] == 1033
                    for tag in ("pair", "box", "child", "pickup"):
                        if tag in p["events"]:
                            events.setdefault(tag, n)
                print("finish", held, h, late, events)
                assert events == (dict(pair=3680, box=3741, child=3750, pickup=3853)
                                  if held else dict(pair=3680))
    # Use the +1130 branch, move the predecessor and supply a heading
    # directly on departure. The negative signed speed is unchanged.
    for heading in (None, -14292):
        g.load_state(before_turn)
        p = observe(g, surfaces)
        place(g, surfaces, p["x"] + 24, -2331.403564453125, p["z"] + 16, 1502)
        tick(g, CENTER, held)
        departure = observe(g, surfaces)
        assert departure["wall"] == 1191 and departure["yaw"] == -32044
        if heading is not None:
            g.write("gMarioState.faceAngle[1]", heading)
        rows, order = turns(g, surfaces, held, 3671, 3690)
        print("late", heading, held, summary(departure), order, summary(rows[3684]))
        assert not any("pair" in p["events"] for p in rows.values())
        if heading is not None:
            assert order[:5] == [1190, 1037, 1190, 1037, 1190]
            assert rows[3684]['yaw'] == -14242 and rows[3684]['speed'] == 306.78070068359375


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--pads", action="store_true")
    args = parser.parse_args()
    for held in (True, False):
        compare(args.movie, held)
        if args.pads:
            test_pads(args.movie, held)

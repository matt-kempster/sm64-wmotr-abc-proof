"""Prepared, independent-component JP T11 pickups. See slide-components.md.

The butt-slide case uses only the existing controller approach through
sample 656. The stomach slide uses an earlier prepared deceleration state.
Both cases supply the final position and slide velocity before the launch.
Kieran developed the reference recordings. nim identified the overlap.
"""
import argparse
from pathlib import Path
import runpy
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "fast-reset"))
from controller_observe import observe

REF = runpy.run_path(str(HERE / "verify.py"))
LOW, E, ENTRY = (REF[k] for k in ("LOW", "E", "ENTRY"))
BUTT, STOMACH, AIR_BUTT = 0x00840452, 0x008C0453, 0x0300088E
NEUTRAL = (0, 0, 0)
# The first 59 sticks follow the butt-slide launch. The remaining
# buttons and sticks are identical to the delayed freefall suffix.
STICKS = [
    (-18, -101), (-27, -100), (-81, 83), (-53, 111), (-35, 117), (-26, 119),
    (-17, 120), (14, 121), (-23, 120), (9, 121), (-98, 75), (-117, 35),
    (-109, 58), (-117, 35), (-112, 51), (-114, 45), (-116, 38), (-110, 55),
    (-115, 42), (-116, 41), (-113, 49), (-115, 42), (-84, 90), (-78, 95),
    (-82, 93), (-82, 93), (-79, 95), (-82, 93), (-84, 90), (-85, 90),
    (-90, 84), (-92, 83), (-97, 77), (-94, 80), (-107, 61), (-105, 64),
    (-96, 77), (-95, 79), (-116, 40), (-50, -112), (-56, -109), (-53, -111),
    (-55, -110), (-53, -111), (-46, -114), (-92, -82), (-99, -73), (-99, -73),
    (-82, -92), (-86, -88), (-93, -81), (-94, -80), (-95, -79), (-92, -82),
    (-92, -83), (-93, -81), (-94, -80), (-95, -79), (-95, -78),
]


def f32(word):
    return struct.unpack(">f", struct.pack(">I", word))[0]


def bits(value):
    return struct.unpack(">I", struct.pack(">f", value))[0]


def prepare(g, step, held, movie):
    if movie is None:
        opening, _ = LOW["slide_pads"]()
        assert len(opening) == 656
        for pad in opening:
            step(pad)
        return

    # Camera and timer history from the +306.045898 comparison, tick 26.
    for _, pad in E["inputs"](E["pads"](movie)[:3584], held):
        E["advance"](g, held, pad)
    assert g.read("gMarioState.forwardVel") == E["PEAK"]
    rear = runpy.run_path(str(HERE.parent / "early-turn/verify.py"))["lines"]()["rear"]
    for pad in rear + [NEUTRAL] * (30 - len(rear)):
        step(pad)
    for i, value in enumerate((2225., -1936.918212890625, -2729.605712890625)):
        g.write(f"gMarioState.pos[{i}]", value)
    g.write("gMarioState.floor", g.address("sSurfacePool[858]"))
    g.write("gMarioState.floorHeight", g.read("gMarioState.pos[1]"))
    g.write("gMarioState.faceAngle[1]", -19498)
    g.write("gMarioState.forwardVel", 360.845001220703125)
    for _ in range(25):
        step()
    assert g.read("gMarioState.pos") == [1558.4228515625, -2292.6201171875, -5753.81591796875]
    g.write("gMarioState.pos[0]", REF["X"])
    g.write("gMarioState.pos[2]", REF["Z"])
    g.write("gMarioState.forwardVel", REF["SPEED"] + REF["STEP"] + 2)
    g.write("gMarioState.faceAngle[1]", -14480)
    step()
    assert g.read("gMarioState.action") == E["DECEL"]


def replay(held, movie, aimed=False, sweep=False):
    g = E["STAGE"]["enter_slide"](held)
    surfaces = {g.address(f"sSurfacePool[{i}]"): 683+i for i in range(968)}

    def step(pad=NEUTRAL):
        b, x, y = pad
        assert not b & E["A"]
        E["advance"](g, held, (b | (E["A"] if held else 0), x, y))
        assert not g.read("gPlayer1Controller.buttonPressed") & E["A"]

    prepare(g, step, held, movie)
    butt = movie is None
    p = observe(g, surfaces)
    print("before", held, p["action"], p["floor"], p["speed"], p["yaw"], p["x"], p["y"], p["z"])
    if butt:
        assert (p["act"], p["floor"], p["speed"], p["yaw"]) == (BUTT, 1511, 42.00053024291992, -14109)
    cp = g.save_state()

    def trial(xword, zword, speed=311.25, yaw=None, pad=NEUTRAL):
        g.load_state(cp)
        for i, value in enumerate(REF["CORNER"]):
            g.write(f"gMarioState.pos[{i}]", value)
        g.write("gMarioState.floorHeight", REF["CORNER"][1])
        g.write("gMarioState.floor", g.address("sSurfacePool[827]"))
        g.write("gMarioState.forwardVel", speed)
        if yaw is not None:
            g.write("gMarioState.faceAngle[1]", yaw)
            g.write("gMarioState.slideYaw", yaw)
        g.write("gMarioState.slideVelX", f32(xword))
        g.write("gMarioState.slideVelZ", f32(zword))
        if not butt:
            g.write("gMarioState.action", STOMACH)
            assert g.read("gMarioState.faceAngle[1]") == -14480
        step(pad)
        p = observe(g, surfaces)
        print("launch", p["pushes"], p["action"], p["speed"], p["yaw"],
              [bits(p[k]) for k in ("vx", "vz", "speed")], p["x"], p["z"])
        return p

    step()
    p = observe(g, surfaces)
    print("neutral", p["pushes"], p["action"], p["speed"])
    if butt:
        assert p["pushes"] == [1038]*4 and p["speed"] == 42.41360092163086
    if aimed:
        # Same products as mario_set_forward_vel at the supplied speed
        # and yaw. slideYaw is supplied separately. Use a non-neutral stick.
        assert butt
        yaw, speed = -14224, 307.640472412109375
        index = (yaw & 0xFFFF) >> 4
        xword, zword = [bits(speed * g.read(f"gSineTable[{i}]"))
                        for i in (index, index+1024)]
        p = trial(xword, zword, speed, yaw, (0, 15, 59))
    else:
        weak_x = trial(3281579547, 1114026082)
        assert weak_x["pushes"][0] == 1034 and "pair" not in weak_x["events"]
        weak_z = trial(3281579548, 1114026081)
        assert weak_z["pushes"] == [903, 1034] and weak_z["x"] == 918.99981689453125
        assert [bits(weak_z[k]) for k in ("vx", "vz", "speed")] == [3281419009, 1113386304, 1134100054]
        if sweep and held:
            weak = g.save_state()
            for x in range(-128, 128):
                for y in range(-128, 128):
                    g.load_state(weak)
                    step((0, x, y))
                    walls = [e["surface"] + 683 for e in g.frame_log() if e["type"] == "FLT_WALL_PUSH"]
                    assert walls == [903] and g.read("gMarioState.floorHeight") == -8191, (x, y, walls)
            print("Below 919 with inherited A, 903 alone over the death floor for 65536 sticks")
            g.load_state(weak)
        step(LOW["TAILS"]["delayed"][0])
        wrong_side = observe(g, surfaces)
        assert (wrong_side["pushes"], wrong_side["floorHeight"]) == ([903], -8191)
        p = trial(3281579548, 1114026082)
    assert p["pushes"] == [903, 1034] and "pair" in p["events"]
    assert p["yaw"] == -14490 and p["speed"] == 305.98699951171875
    assert sum(e["type"] == "FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log()) == 1
    assert (p["act"], p["floorHeight"]) == (AIR_BUTT if butt else E["AIR"], -8191)
    assert [bits(p[k]) for k in ("vx", "vz", "speed")] == [3281419009, 1113386312 if aimed else 1113386305, 1134100054]
    assert ENTRY["pushes"](g)[0]["from"] == [919., -2309.000244140625, -5600.419921875]
    assert (p["x"], p["z"]) == (919.00030517578125, -5597.5791015625)

    tail = LOW["TAILS"]["delayed"].copy()
    if butt:
        tail[:59] = [(0, x, y) for x, y in STICKS]
    else:
        tail[2] = (0, -98, -61)
    assert len(tail) == 174
    events = {}
    for j, pad in enumerate(tail, 1):
        step(pad)
        if g.read("gCurrLevelNum") != 27 or g.read("gCurrentArea").is_null():
            break
        p = observe(g, surfaces)
        if j == 2:
            print("land", p["floor"], p["action"])
            assert (p["floor"], p["act"]) == (1033, BUTT if butt else E["LAND"])
        for tag in ("box", "child", "pickup"):
            if tag in p["events"]:
                events.setdefault(tag, j)
    print("finish", held, events, hex(p["act"]))
    assert events == (dict(box=62, child=71, pickup=174) if held else {})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", nargs="?", type=Path, help="Also verify the prepared stomach slide")
    parser.add_argument("--sweep", action="store_true", help="Check every raw first stick below X 919 with inherited A")
    args = parser.parse_args()
    for which in ([None, args.movie] if args.movie else [None]):
        for held in (True, False):
            replay(held, which, sweep=args.sweep)
            if which is None:
                replay(held, which, aimed=True)

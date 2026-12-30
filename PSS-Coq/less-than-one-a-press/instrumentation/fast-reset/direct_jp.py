"""JP Wafel comparison from supplied 1597 ground positions with inherited A."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from pin_land_jp import S, OPEN, frame, compact, six
from pin_launch_jp import raw_table, aim
from rory_pin import initial

PADS = Path(__file__).with_name("direct_jp_inputs.txt")
BUTT_SLIDE = 0x00840452
AIR_SLIDE = 0x0300088e
STARTS = {330: (5245.66846, -242.481827, 5238.47168),
          350: (5299.62354, -239.706772, 5259.45947)}


def setup(g, surfaces, root, speed, facing):
    xyz = STARTS[speed]
    initial(g, root, surfaces, (*xyz, speed, facing))
    g.write("gCameraMovementFlags", 0)
    sn = lambda a: g.read(f"gSineTable[{(a % 65536) // 16}]")
    vx, vz = speed * sn(facing), speed * sn(facing+16384)
    for name, value in [
        ("action", BUTT_SLIDE), ("prevAction", AIR_SLIDE),
        ("floor", next(k for k, i in surfaces.items() if i == 1597)),
        ("slideVelX", vx), ("slideVelZ", vz), ("peakHeight", xyz[1]),
        ("vel[0]", vx), ("vel[1]", 0), ("vel[2]", vz),
    ]:
        g.write("gMarioState." + name, value)


def controls():
    # The next 34 rows record raw X, raw Y, requested relative yaw and
    # observed relative yaw. Only the raw stick pair drives the game.
    rows = iter(PADS.read_text(encoding="ascii").splitlines())
    seen = set()
    for line in rows:
        tag, speed, facing, kind = line.split()
        assert tag == "start" and kind in ("fall", "slide")
        case = int(speed), int(facing), kind
        assert case not in seen
        seen.add(case)
        pads = [tuple(map(int, next(rows).split())) for _ in range(34)]
        assert all(-128 <= x <= 127 and -128 <= y <= 127 for x, y, _, _ in pads)
        yield (*case, pads)


def run():
    g, s = S["start"](OPEN, True)
    root = g.save_state()
    table = raw_table(g)
    cases = list(controls())
    assert len(cases) == 12, len(cases)
    for speed, facing, kind, pads in cases:
        setup(g, s, root, speed, facing)
        print("start", speed, facing, kind)
        for t, (x, y, d, recorded) in enumerate(pads):
            base = g.read("gMarioState.faceAngle[1]")
            cam = g.read("gMarioState.area.camera.yaw")
            pad = 0, x, y
            # Check the original choice without adapting the saved inputs.
            assert aim(table, base, cam, d) == pad, (speed, facing, kind, t)
            p = frame(g, s, pad, True)
            assert p is not None
            mag = g.read("gMarioState.intendedMag")
            actual = (p["intend"] - base + 32768) % 65536 - 32768
            print("state", t, x, y, d, actual, mag, p["act"], *six(p),
                  p["vy"], g.read("gMarioState.actionTimer"), g.read("gMarioState.actionState"))
            assert (actual, mag) == (recorded, 32.0), (speed, facing, kind, t)
            assert p["action"] == ("freefall" if kind == "fall" and t == 33 else "butt slide air")
        print("end", t, compact(p), flush=True)


if __name__ == "__main__":
    run()

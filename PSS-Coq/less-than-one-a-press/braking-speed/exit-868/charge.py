"""JP Wafel, two prepared +35 braking poses near opposite ends of 868."""
import csv
import math
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
landing = runpy.run_path(str(HERE / "landings.py"))
R, BRAKE, FALL = (landing[k] for k in ("R", "BRAKE", "FALL"))

access = runpy.run_path(str(HERE.parent / "access-868/access.py"))
# X, Z, yaw, update leaving 868, speed on last grounded and departure updates.
CASES = (
    (-4054.15, 3263.5, 32176, 119, 612.2088623046875, 617.1004638671875),
    (-3930.05, 1060.1, -576, 117, 602.4256591796875, 607.3172607421875),
)


def verify(held):
    g = R["enter_slide"](held)

    def tick(b=0, x=0, y=0):
        assert not b & 0x8000
        R["advance"](g, b | (0x8000 if held else 0), x, y)
        assert not g.read("gPlayer1Controller.buttonPressed") & 0x8000

    def read(key):
        return g.read("gMarioState." + key)

    with (HERE.parent / "braking-inputs.csv").open() as stream:
        rows = [tuple(map(int, row)) for row in list(csv.reader(stream))[1:]]
    for pad in [r[1:] for r in rows for _ in range(r[0])][:160]:
        tick(*pad)
    assert read("action") == BRAKE and g.read("gCameraMovementFlags") & 0x2000
    key = "sSurfacePool[185]"
    face = g.address(key)
    vertices = tuple(tuple(g.read(key + f".vertex{i}")) for i in (1, 2, 3))
    assert vertices == access["TARGET"]
    normal = g.read(key + ".normal")
    plane = access["plane"](vertices, [normal[k] for k in "xyz"], g.read(key + ".originOffset"))
    seed = g.save_state()
    for x, z, yaw, leave, last, departure in CASES:
        g.load_state(seed)
        y = plane(int(x), int(z))
        assert y is not None and plane(x, z) is not None
        for i, v in enumerate((x, y, z)):
            g.write(f"gMarioState.pos[{i}]", v)
        g.write("gMarioState.floor", face)
        g.write("gMarioState.floorHeight", y)
        g.write("gMarioState.forwardVel", 35.)
        g.write("gMarioState.faceAngle[1]", yaw)
        print("prepared", held, read("pos"), yaw)
        angle = yaw*math.pi/32768
        for n in range(1, leave + 24):
            x0, _, z0 = read("pos")
            v0 = read("forwardVel")
            tick()
            action = read("action")
            speed = read("forwardVel")
            if n <= leave:
                assert 4.89 <= speed-v0 <= 4.89161
            if n < leave:
                dx = read("pos[0]")-x0
                dz = read("pos[2]")-z0
                assert dx*math.sin(angle)+dz*math.cos(angle) >= 0.0562*speed-0.01
                assert action == BRAKE and read("floor") == face
                assert read("pos[1]") == read("floorHeight")
            if n == leave - 1:
                assert speed == last and n <= 120
                assert plane(int(read('pos[0]')), int(read('pos[2]'))) is not None
            if n == leave:
                assert action == FALL and speed == departure <= 626.88481
                assert read("floorHeight") == -8191.
            if n >= leave:
                assert read("pos[1]") > read("floorHeight")
            if n in (61, leave-1, leave) or (n > leave and action != FALL):
                print(n, hex(action), speed, read("pos"))
            if n > leave and action != FALL:
                assert abs(read("pos[2]")) > 8000 and speed > 590
                tick()
                assert read("forwardVel") == -16
                break
        else:
            raise AssertionError("expected to lose speed near map limit")


if __name__ == "__main__":
    for held in (False, True):
        verify(held)

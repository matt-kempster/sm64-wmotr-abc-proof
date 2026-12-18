"""JP PSS entrance sign. Compare ordinary reads with supplied speed only.

Run with the local Wafel Python as for controller_starts.py. Polls are
one-based after enter_slide. Kieran's movie and nim's T11 are not required.
"""
import csv
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, tick, B

OUT = Path(__file__).resolve().parents[2] / "build/pss-tyler/sign-study"
IDLE, WALK, READ = 0x0C400201, 0x04000440, 0x1308


def experiment(held):
    g = _driver()["E"]["STAGE"]["enter_slide"](held)

    def read(k):
        return g.read("gMarioState." + k)

    def row(n, pad, setup):
        return [int(held), setup, n, *pad, hex(read("action")),
                read("marioObj.header.gfx.animInfo.animID"), *read("pos"),
                read("faceAngle[1]"), read("forwardVel"), g.read("gSurfacesAllocated")]

    walk = (0, -18, 127)
    for n in range(1, 78):
        tick(g, walk, held)
        yield row(n, walk, "controller")
    assert read("action") == WALK and read("forwardVel") == 6
    assert read("wall.object.oCollisionDistance") == 150
    base = g.save_state()
    for speed in (None, -350, 350):
        g.load_state(base)
        setup = "controller" if speed is None else f"supplied {speed:+d} before B"
        if speed is not None:
            g.write("gMarioState.forwardVel", float(speed))
        for n in range(78, 201):
            pad = (B if (n - 78) % 4 == 0 else 0, 0, 0)
            tick(g, pad, held)
            yield row(n, pad, setup)
            assert read("forwardVel") == (6 if speed is None else speed)
            if read("action") != READ:
                break
        assert n == 137 and read("action") == IDLE
        assert read("faceAngle[1]") == -16380
        end = g.save_state()
        sticks = [(0, 127, -13743)]
        if speed == -350:
            sticks += [(0, -127, 19025), (-127, 0, 2641), (127, 0, -30127), (0, 0, -16380)]
        for x, y, yaw in sticks:
            g.load_state(end)
            pad = (0, x, y)
            tick(g, pad, held)
            assert read("faceAngle[1]") == yaw
            assert read("action") == (WALK if x or y else IDLE)
            if speed == -350:
                assert read("forwardVel") == (-348.8999938964844 if x or y else 0)
            yield row(n + 1, pad, setup)


def arrivals():
    """Prepared synchronized JP starts near the sign, inherited A only.

    Hold the walking state fixed from poll 77, then supply X/Z, yaw and
    forward speed before a movement update. Keep the object's X/Z in sync
    because the 150-unit wall loading test uses them. Press B in every
    case, including the cases where Mario initially appears ineligible.
    This experiment does not establish reachability of these starts.
    """
    g = _driver()["E"]["STAGE"]["enter_slide"](True)
    for _ in range(77):
        tick(g, (0, -18, 127), True)
    base = g.save_state()
    headings = (-16384, -15872, -15360, -14848, -14336, -13824,
                -13312, -12288, -2000, -2500, -3000, -3500)
    starts = [(dx, dz) for dx in range(-141, 20, 5) for dz in range(-43, 145, 5)
              if dx*dx + dz*dz < 150*150 and (dx <= -62 or dz >= 94)]
    starts.append((-62, 0))
    for speed in (-305, -310, -315, -320, -325, -330, -345, -350, -380):
        front = reads = 0
        for yaw in headings:
            for dx, dz in starts:
                g.load_state(base)
                x, z = 3580.0 + dx, -5180.0 + dz
                g.write("gMarioState.pos[0]", x)
                g.write("gMarioState.pos[2]", z)
                g.write("gMarioState.marioObj.oPosX", x)
                g.write("gMarioState.marioObj.oPosZ", z)
                g.write("gMarioState.faceAngle[1]", yaw - 2048)
                g.write("gMarioState.forwardVel", float(speed))
                tick(g, (0, -127, 0), True)
                assert g.read("gMarioState.faceAngle[1]") == yaw
                if (g.read("gMarioState.marioObj.header.gfx.animInfo.animID") in (108, 127, 128)
                        and g.read("gMarioState.pos[0]") > 3580):
                    front += 1
                tick(g, (B, 0, 0), True)
                if g.read("gMarioState.action") == READ:
                    reads += 1
                    print("Read from", x, z, speed, yaw, g.read("gMarioState.forwardVel"))
        yield speed, len(headings)*len(starts), front, reads


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / "reads.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow("held,setup,poll,nonA,stickX,stickY,action,animation,X,Y,Z,yaw,speed,surfaces".split(","))
        for held in (True, False):
            for record in experiment(held):
                writer.writerow(record)
                if record[2] in (77, 78, 137, 138):
                    print(record)
    with (OUT / "arrivals.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["supplied_speed", "cases", "front_walk_animation", "reads"])
        for record in arrivals():
            writer.writerow(record)
            print(record, flush=True)

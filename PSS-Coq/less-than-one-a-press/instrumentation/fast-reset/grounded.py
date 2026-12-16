"""Compare grounded steering and C-up timing on the JP floor 982 return."""
import argparse
from itertools import product
from pathlib import Path
import runpy

WALK, DECEL, BRAKE = 0x04000440, 0x0400044A, 0x04000445
SLIDE, PUNCH = 0x00840452, 0x00800457
B, Z, UP = 0x4000, 0x2000, 8
N = (0, 0, 0)
MOVE = (0, 0, -120)
W = (0, -34, -128)
C = (UP, -34, -128)
SIDES = (-120, 120)


def verify(S, movie, held, sweep):
    g, floors = S["start"](movie, held)

    def read(k):
        return g.read("gMarioState." + k)

    def tick(pad=N):
        S["tick"](g, pad, held)
        # Only the part after the 3625 checkpoint is required to stay grounded.
        assert not read("action") & 0x800
        assert read("vel[1]") == 0 and read("pos[1]") == read("floorHeight")
        assert read("area.camera.mode") == 9

    def bits():
        return bool(g.read("gCameraMovementFlags") & 0x2000), bool(read("input") & 0x10)

    def motion():
        return (read("forwardVel"), read("faceAngle[1]"), read("slideYaw"),
                floors[read("floor")], *read("pos"), *read("vel"))

    def show(label, n):
        print(held, label, n, hex(read("action")), hex(read("input")), *bits(), *motion())

    for pad in S["paths"]()["fast44"][:41]:
        S["tick"](g, pad, held)
    assert read("action") == WALK and read("forwardVel") == -363.9838562011719
    assert bits() == (False, False)
    base = g.save_state()

    def prefix(pads):
        g.load_state(base)
        for pad in pads:
            tick(pad)
        return g.save_state()

    # The walking code has a second, independent braking request. One
    # raw stick unit distinguishes it here, even with inherited A.
    for x in (0, 7, 8):
        prefix([(0, x, 0)])
        show("dead zone " + str(x), 3626)
        quiet = x < 8
        assert bits() == (False, False)
        assert read("input") == (32 if quiet else 1) | (128 if held else 0)
        assert read("action") == (0x0C400209 if quiet else WALK)
        assert read("forwardVel") == (0.0 if quiet else -362.88385009765625)
        tick(W)
        assert read("input") == 1 | (128 if held else 0)
        assert read("action") == WALK
        assert read("forwardVel") == (6.0 if quiet else -361.7838439941406)

    for label, pads, action, mask in (
        ("early", [C, W], DECEL, 0),
        ("late", [W, C], WALK, 0),
        ("brake", [(Z | UP, -35, -104), N], BRAKE, 0),
        ("brake+B", [(Z | UP, -35, -104), N], BRAKE, B),
    ):
        state = prefix(pads)
        show(label, 3627)
        assert read("action") == action and floors[read("floor")] == 778
        assert bits() == (True, label != "late")
        outcomes = []
        slide = label in ("late", "brake+B")
        for x in SIDES:
            g.load_state(state)
            tick((mask, x, 0))
            show(label, 3628)
            assert bits() == (True, True)
            assert read("input") == 0x19 | (0x80 if held else 0) | (0x2000 if mask else 0)
            assert read("action") == (SLIDE if slide else action)
            assert read("forwardVel") < -345
            outcomes.append(motion())
            tick()
            show(label, 3629)
            assert bits() == ((False, False) if slide else (True, True))
            assert (abs(read("forwardVel")) < 98) == slide
        if slide:
            assert outcomes[0][1] != outcomes[1][1] and outcomes[0][4:] != outcomes[1][4:]
        else:
            assert outcomes[0] == outcomes[1]

    # With no A held, a simultaneous B and C-up enters a grounded punch.
    # Held A gives a jump kick instead and is outside this grounded test.
    if held:
        return
    punched = prefix([(B | UP, -34, -128)])
    show("punch", 3626)
    assert bits() == (True, False) and read("action") == PUNCH
    tick(MOVE)
    show("punch", 3627)
    assert bits() == (False, False) and read("action") == PUNCH
    assert read("forwardVel") == -347.9838562011719
    start = g.save_state()
    expected = motion()
    tick()
    show("punch", 3628)
    assert read("action") == SLIDE and read("forwardVel") == -340.24920654296875
    tick()
    show("punch", 3629)
    assert read("action") == SLIDE and read("forwardVel") == -97.2268295288086

    if sweep:
        grid = list(product(range(-120, 121, 40), repeat=2))
        for b, (x, y) in product((0, UP, B, Z, B | UP, Z | UP, B | Z, B | Z | UP), grid):
            g.load_state(punched)
            tick((b, x, y))
            assert bits() == (False, False) and read("action") == PUNCH and motion() == expected
        # Fix MOVE on 3627. Vary the next two stick pairs independently.
        best = 0
        for xy in grid:
            g.load_state(start)
            tick((0, *xy))
            assert read("action") == SLIDE and bits() == (False, False)
            cp = g.save_state()
            for uv in grid:
                g.load_state(cp)
                tick((0, *uv))
                assert read("action") == SLIDE and bits() == (False, False)
                best = max(best, abs(read("forwardVel")))
        print("punch", len(grid)*8, "one-poll alternatives,", len(grid)**2,
              "two-stick alternatives, largest magnitude at 3629", best)
        assert best == 99.23316192626953


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--sweep", action="store_true")
    args = ap.parse_args()
    driver = runpy.run_path(str(Path(__file__).resolve().parents[1] / "air-1044/starts.py"))
    for held in (False, True):
        verify(driver, args.movie, held, args.sweep)

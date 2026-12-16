"""Grounded first-person counterexamples on the normal JP PSS braking route."""
from pathlib import Path
import runpy

PSS = Path(__file__).resolve().parents[2]
rise = runpy.run_path(str(PSS / "braking-speed/access-868/rise.py"))
R = rise["R"]
B, UP, A = 0x4000, 8, 0x8000
BRAKE, SLIDE, KNOCK = 0x04000445, 0x00840452, 0x00020462


def verify(held):
    game = R["enter_slide"](held)

    def read(key):
        return game.read("gMarioState." + key)

    def tick(buttons, x, y):
        assert not buttons & A
        R["advance"](game, buttons | (A if held else 0), x, y)
        assert not game.read("gPlayer1Controller.buttonPressed") & A
        assert not read("action") & 0x800 and read("pos")[1] == read("floorHeight")

    def trial(start, buttons, x, following=0):
        game.load_state(start)
        rows = []
        for k in range(4):
            tick(buttons if k == 0 else following, x, 0)
            assert read("area.camera.mode") == 9
            rows.append((bool(game.read("gCameraMovementFlags") & 0x2000),
                         bool(read("input") & 0x10), read("action"),
                         read("faceAngle[1]"), read("forwardVel"),
                         tuple(read("pos")), tuple(read("vel"))))
        return rows

    def motion(rows):
        return [r[2:] for r in rows]

    on, off = (True, True), (False, False)
    for n, pad in enumerate(rise["braking"][:272], 1):
        tick(*pad)
        if n not in (247, 272):
            continue
        assert read("action") == BRAKE
        start = game.save_state()
        plain = trial(start, 0, 0)
        for x in (-100, 100):
            assert plain == trial(start, 0, x) == trial(start, UP, x, UP)
        if n == 247:
            assert all(r[:3] == (*on, BRAKE) for r in plain)
            left, right = (trial(start, B, x) for x in (-100, 100))
            for rows in (left, right):
                assert rows[0][:3] == (*on, SLIDE)
                assert all(r[:3] == (*off, SLIDE) for r in rows[1:])
            assert left[0][3:5] == (-10690, 117.22396850585938)
            assert right[0][3:5] == (-11599, 115.42584991455078)
            assert left[0][5] != right[0][5] and left[0][6] != right[0][6]
            again = trial(start, B, -100, UP)
            assert again[1][:2] == (True, False) and again[2][:2] == off
            assert motion(again) == motion(left)
            assert trial(start, B | UP, -100, UP) == left
            print(held, "248-249", [r[:5] for r in left[:2]], [r[:5] for r in right[:2]])
        else:
            assert plain[0][:3] == (*on, KNOCK)
            assert all(r[:3] == (*off, KNOCK) for r in plain[1:])
            assert plain[0][4] == -131.73605346679688 and plain[1][4] == -32.805938720703125
            print(held, "273-274", [r[:5] for r in plain[:2]])
        game.load_state(start)


if __name__ == "__main__":
    for held in (False, True):
        verify(held)

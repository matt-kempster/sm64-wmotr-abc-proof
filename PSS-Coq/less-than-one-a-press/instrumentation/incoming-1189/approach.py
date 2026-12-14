"""Position freedom before 1189, and a travel screen on the fast return."""
import csv
import math
from pathlib import Path
import runpy
import argparse

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE / "verify.py"))
EAST = V["EAST"]
FLOORS, WALLS = runpy.run_path(str(HERE.parents[1] / "hsg/upper-alternatives/mesh-survey.py"))["mesh"]()


def family(game):
    # These are prepared states on the road. Check only through freefall here.
    saved = game.save_state()

    def place(x, z):
        game.load_state(saved)
        for wall in (1508, 1507):
            n, poly = FLOORS[wall]
            if all((x-a)*(r-c) - (z-c)*(p-a) >= 0
                   for (a, _, c), (p, _, r) in zip(poly, poly[1:] + poly[:1])):
                break
        else:
            raise ValueError((x, z))
        a, b, c = poly[0]
        height = b - ((x-a)*n[0] + (z-c)*n[2]) / n[1]
        for key, value in (("pos[0]", x), ("pos[1]", height), ("pos[2]", z),
                           ("floor", game.address(f"sSurfacePool[{wall - 683}]")),
                           ("floorHeight", height), ("forwardVel", -314.2113), ("faceAngle[1]", -7554)):
            game.write("gMarioState." + key, value)

    def move():
        EAST["advance"](game, True, (V["A"], 0, 0))

    intervals = []
    for x in range(1686, 1941):
        initial = -5602.562 - (x - 1720) * 402 / 681
        z = initial
        for _ in range(5):
            place(x, z)
            move()
            err = game.read("gMarioState.pos[2]") + 5814.76513671875
            if abs(err) < .001:
                break
            z -= err / .742
        nx, _, nz = WALLS[1189][0]
        assert nx*(x-2085) + nz*(z+5586) >= 50
        assert abs(err) < .001 and game.read("gMarioState.faceAngle[1]") == -14096
        assert abs(game.read("gMarioState.forwardVel") - 313.2113) < .00001
        assert any(ev["surface"] + 683 == 1189 for ev in V["ENTRY"]["pushes"](game))
        for _ in range(4):
            move()
        assert V["ENTRY"]["pair"](game) and game.read("gMarioState.action") == V["AIR"]
        intervals.append((x, z, abs(z - initial)))
    print("Prepared approaches through T11", len(intervals), intervals[0], intervals[-1],
          "largest correction from nominal line", max(x[2] for x in intervals))


def check(movie):
    with (HERE / "observations.csv").open(newline="") as stream:
        upper = {int(row["step"]): row for row in csv.DictReader(stream) if row["trial"] == "prepared"}
    game = EAST["STAGE"]["enter_slide"](True)
    for n, q in EAST["inputs"](EAST["pads"](movie)[:3584], True):
        EAST["advance"](game, True, q)
    cp = game.save_state()
    rear = runpy.run_path(str(HERE.parent / "early-turn/verify.py"))["lines"]()["rear"]
    for q in rear + [V["NEUTRAL"]] * (30 - len(rear)):
        EAST["advance"](game, True, (q[0] | V["A"], *q[1:]))
    family(game)
    game.load_state(cp)
    targets = {12: 1185, 15: 1044, 18: 1186, 19: "1041-2", 20: "1041-1",
               21: 1041, 23: "incoming", 24: 1189}
    last = {}
    # From a completed poll, the next movement starts one unit slower.
    for n, q in enumerate(V["PADS"]["turn"] + [V["NEUTRAL"]] * 66, 3585):
        EAST["advance"](game, True, (q[0] | V["A"], *q[1:]))
        if n < 3614:
            continue
        assert game.read("gMarioState.action") == V["DECEL"]
        x, _, z = game.read("gMarioState.pos")
        f = abs(game.read("gMarioState.forwardVel"))
        for k, wall in targets.items():
            target = upper[k]
            steps = max(0, math.floor(f - abs(float(target["speed"]))))
            travel = steps * f - steps * (steps + 1) / 2
            chord = math.hypot(x - float(target["x"]), z - float(target["z"]))
            if travel >= chord:
                last[wall] = n
            if n in (3652, 3657, 3658, 3665) and 15 <= k <= 21:
                print(n, wall, "available minus chord", round(travel - chord, 2))
    print("Last completed turn samples still passing the direct-distance check", last)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    check(parser.parse_args().movie)

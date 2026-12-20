"""JP observations for wall ranges. Run from the workspace with Wafel Python.

The castle setup is outside PSS. Only pads are changed after the window warp.
Kieran supplied the opening movie and nim identified T11. Movie sample numbers
follow east-charge. The upper-* branches count polls since enter_slide instead.
Each route's first row is context. Buttons exclude A, which is fixed by held.
The opening branches at 895 for early-770 and 3584 for the other lower routes.
The numbered variants branch at that poll of fast44. Repeated prefixes are
shared histories. A logged wall push by itself does not establish a reflection.
"""
import argparse
import csv
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from bend_replay import paths
from controller_observe import observe
from controller_starts import CENTER, MOVE, UP, _driver, _suffix
from controller_transitions import alternatives
from heading3618 import approach, charge
import joint3603
from movement1512 import advance

FIELDS = "action x y z vx vz speed yaw floor wall".split()
OUT = Path("build/pss-tyler/wall-ranges/replays.csv")


def upper():
    with (HERE.parents[1] / "normal-entry/corner-inputs.csv").open(newline="") as f:
        pads = [(b, x, y) for n, b, x, y in (map(int, r) for r in list(csv.reader(f))[1:])
                for _ in range(n)]
    launch = pads[:494] + [(0, -36, 109)] * 27
    yield "upper-888", launch + [(0, 109, 45)] * 13 + [(0, 66, 98)] * 19
    yield "upper-889", launch + [(0, 111, 46)] * 31
    for x in (-120, 120):
        yield f"upper-turn{x}", pads[:504] + [(0, -68, 93)] * 19 + [(0, x, 0)]
    yield "upper-fall", pads[:498] + [(0, 36, 109)] * 25 + [(0, 0, 120)] * 31


def late_choices():
    """Literal pad changes from bend1200 batch 10 and angled-downhill batch 2.

    Row numbers are one-based. No generated search files are needed for replay.
    """
    routes = _driver()["S"]["paths"]()
    for index, camera, stick, aim in (
        (5570, 1, [(-53, -128), (-101, -126), (-120, -124), (-126, -108)], (-67, -128)),
        (6916, 2, [(-32, -107), (-79, -118), (-103, -127), (-95, -97)], (-49, -121)),
        (6917, 2, [(-32, -107), (-79, -118), (-103, -127), (-95, -97)], (-51, -127)),
    ):
        pads = dict(enumerate(routes["fast44"][:38], 3585))
        pads[3604] = (camera, *pads[3604][1:])
        pads.update(enumerate([(0, *xy) for xy in stick] + [(UP, *aim), MOVE], 3623))
        yield f"batch10-{index}", pads

    for index, camera, stick, aim in (
        (1181, 2, (61, -5), (-20, -79)),
        (2927, 0, (46, -72), (-33, -125)),
    ):
        pads = dict(enumerate(routes["east"][:41], 3585))
        pads[3602] = (0, *stick)
        pads[3604] = (camera, *pads[3604][1:])
        pads[3626], pads[3627] = (UP, *aim), MOVE
        yield f"batch2-{index}", pads


def remaining_choices():
    """One walk candidate and one ordinary survivor through 1027."""
    routes = _driver()["S"]["paths"]()
    pads = dict(enumerate(routes["fast44"][:41], 3585))
    pads[3604] = (1, *pads[3604][1:])
    pads[3626], pads[3627] = (UP, -27, -71), MOVE
    yield "batch1-243", pads, 3709, -12092
    pads = dict(enumerate(routes["via1135"], 3585))
    pads[3602] = (pads[3602][0], 31, 28)
    pads[3607] = (UP, -9, 79)
    yield "batch0-4828", pads, 3690, -5792


def replay(movie, held, out):
    east = _driver()["S"]["E"]
    g = east["STAGE"]["enter_slide"](held)
    floors = {g.address(f"sSurfacePool[{i}]"):
              683 + i + sum(i >= c for c in (968, 970, 972, 974, 1094))
              for i in range(1126)}
    tag = "-held" if held else "-up"
    seen = set()

    def row(name, t, p, pad):
        assert None not in p["pushes"] and not pad[0] & east["A"]
        out.writerow([name + tag, int(held), t, *(p[k] for k in FIELDS),
                      " ".join(map(str, p["pushes"])), *pad, " ".join(p["events"])])

    def run(name, root, pads, end, goal=None, checkpoints=()):
        assert name not in seen
        seen.add(name)
        state, first, prev, context = root
        g.load_state(state)
        row(name, first, prev, context)
        saved = {}
        turned = False
        for t in range(first + 1, end + 1):
            pad = pads.get(t, CENTER)
            p = advance(g, floors, pad, held)
            if p is None:
                break
            if name == "upper-888" and t == (553 if held else 548):
                assert p["action"] == "butt slide" and p["floor"] == (888 if held else 1583)
            if name == "kick-punch" and t == 3626:
                assert p["action"] == ("jump kick" if held else "move punching")
            if name == "early-770" and t == 3618:
                assert p["yaw"] == -5720 and p["speed"] == -357.7838439941406
            row(name, t, p, pad)
            if t in checkpoints:
                saved[t] = (g.save_state(), t, p, pad)
            if t == goal:
                turned = p["act"] == east["DECEL"] and p["speed"] * prev["speed"] < 0
            prev = p
        assert goal is None or turned, (name, goal)
        return saved

    entry = g.save_state(), 0, observe(g, floors), CENTER
    for name, seq in upper():
        run(name, entry, dict(enumerate(seq, 1)), len(seq))

    original = east["pads"](movie)[:3584]
    opening = {t: (b & ~east["A"], x, y)
               for t, (b, x, y) in east["inputs"](original, held)}
    aligned = entry[0], min(opening) - 1, entry[2], CENTER
    roots = run("opening", aligned, opening, 3584, checkpoints=(895, 3584))
    root = roots[3584]
    assert root[2]["speed"] == east["PEAK"]
    for name, pads, goal in paths():
        run(name, root, pads, 3730, goal)
    for name, pads in late_choices():
        # The second pass by 1189 takes neighboring wall 1190 on row 6917.
        t = max(pads) + 75
        turn = run(name, root, pads, 3740, t, (t,))[t][2]
        assert turn["wall"] == (1190 if name == "batch10-6917" else 1189)
        assert turn["yaw"] == {
            "batch10-5570": -13638, "batch10-6916": -13618, "batch10-6917": -13636,
            "batch2-1181": -13643, "batch2-2927": -13641,
        }[name]

    for name, pads, t, yaw in remaining_choices():
        turn = run(name, root, pads, 3740, t, (t,))[t][2]
        assert turn["wall"] == 1189 and turn["yaw"] == yaw

    # Only the unchanged trial of joint_finish.py, including its late inputs.
    tail = runpy.run_path(str(HERE.parent / "bypass-1192/road-west.py"))["TAIL"]
    joint = dict(enumerate(joint3603.approach(0, -62), 3585))
    joint.update(joint3603.pads(-113, 41, 22, -85))
    joint.update(enumerate(tail, 3695))
    turn = run("joint-3690", root, joint, max(joint), 3690, (3690,))[3690][2]
    assert turn["wall"] == 1189 and joint3603.fields(turn) == (
        1889.3065185546875, -2253.903564453125, -5819.15185546875,
        297.581298828125, -5792, 1507)

    early = dict(enumerate(charge(), 896))
    early.update(enumerate(approach(4949), 3572))
    run("early-770", roots[895], early, 3696)
    for name in ("neutral-3626", "kick-punch", "delayed-slide", "braking-b",
                 "lip-landing", "freefall-1136", "natural-1191", "fast-5057"):
        run(name, root, dict(enumerate(_suffix(name), 3585)), 3740)

    # Steering comparisons end before subsequent wall orders. The last air
    # stick and first slide stick jointly determine the resulting facing.
    from air_turn_390 import kick_cases
    from rollout20560 import schedule
    for name, pads in kick_cases():
        run(name, root, pads, 3631)
    for sign, air, slide in (("plus", (-113, 40), (-65, 101)),
                             ("minus", (94, 75), (60, 104))):
        pads = schedule() | {3603:(0,*air), 3604:(0,*slide)}
        run("roll-"+sign+"512", root, pads, 3606)
    for sign, walk, slide in (("plus", (-71,-128), (40,-68)),
                              ("minus", (-35,47), (-123,-70))):
        pads = dict(late_choices())["batch2-1181"]
        pads[3625], pads[3626], pads[3627] = (0,*walk), (0x2008,*slide), CENTER
        run("brake-"+sign+"390", root, pads, 3632)

    # Branch only from a controller history. Resume its inputs after the menu.
    fast = dict(enumerate(_suffix("rear-aim"), 3585))
    checks = (3603, 3607, 3626)
    starts = run("fast44", root, fast, 3730, checkpoints=[t-1 for t in checks])
    for t in checks:
        for family, label, seq in alternatives(fast.get(t, CENTER)):
            name = f"{t}-{family}-{label}".replace(" ", "_").lower()
            run(name, starts[t-1], fast | dict(enumerate(seq, t)), t + 23)

    # Fixed Camera is selected in the pause menu before the opening. The
    # 13 setup polls are omitted from the movie-aligned sample numbers.
    from fixed_r import MENU, R
    g.load_state(entry[0])
    for pad in MENU:
        advance(g, floors, pad, held)
    assert not g.read("sSelectionFlags") & 4
    for t in sorted(opening):
        p = advance(g, floors, opening[t], held)
    assert p["speed"] == east["PEAK"]
    fixed = (g.save_state(), 3584, p, opening[3584])
    for sign, first, xy in (("plus",3608,(-124,-15)),("minus",3616,(-125,-79))):
        pads = dict(late_choices())["batch2-1181"]
        for t in range(first,3626):
            b,x,y = pads[t]
            pads[t] = (b|R,x,y)
        pads[3626] = (UP,*xy)
        turn = run("fixed-"+sign+"390",fixed,pads,3650,checkpoints=(3626,))[3626][2]
        assert turn["yaw"] == (-5754 if sign=="plus" else -6534)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with OUT.open("w", newline="") as f:
        out = csv.writer(f)
        out.writerow(["route", "held", "t", *FIELDS, "pushes", "buttons", "sx", "sy", "events"])
        for held in (True, False):
            replay(args.movie, held, out)
    print(OUT)

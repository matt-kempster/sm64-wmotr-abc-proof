"""JP controller checkpoints for local input searches.

The castle approach is prepared outside PSS. From the ordinary window warp
onward every controller start uses only pads. The separate prepared T11
control changes Mario's facing twice in PSS. Samples count completed updates.
The local movie supplies Kieran's opening. nim found the T11 spot.
"""
from functools import lru_cache
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
B, Z, UP = 0x4000, 0x2000, 8
CENTER = (0, 0, 0)
MOVE = (0, 0, -120)


def _start(title, sample, description, kind="controller"):
    return dict(title=title, kind=kind, sample=sample, description=description)


STARTS = {
    "charge-982": _start("Floor 982 charge", 3581,
        "Vary the last return against wall 768 and the release. The baseline leaves at −401.121 on 3584."),
    "rear-aim": _start("Rear walk heading", 3606,
        "Choose the first walking stick after landing. The baseline follows fast44."),
    "neutral-3626": _start("Neutral threshold", 3625,
        "Compare (7, 0) and (8, 0) without buttons. The first stops Mario and the second keeps him walking."),
    "kick-punch": _start("Jump kick or moving punch", 3625,
        "Try B + C-up at (−34, −128). Inherited A gives a jump kick and A up gives a moving punch."),
    "delayed-slide": _start("Delayed C-up slide", 3627,
        "C-up was delayed until 3627. Compare (−120, 0) and (120, 0) on the first slide update."),
    "braking-b": _start("Steer from braking", 3627,
        "After Z + C-up and one centered poll, try B with (±120, 0) and compare with no B."),
    "lip-landing": _start("Walk from the flat lip", 3637,
        "With inherited A the jump kick landed on 1790. Aim a new walk with C-up and (13, −21). "
        "The A-up control takes a different action."),
    "freefall-1136": _start("Freefall near wall 1136", 3662,
        "The turn on 783 leads to freefall at −326.084. Try a stick, B or Z on the first airborne poll."),
    "approach-1191": _start("Aim toward 1191", 3625,
        "C-up at (−60, −128) starts the return via 997, 1195, 1014 and 1201 to 1191."),
    "natural-1191": _start("After the 1191 turn", 3699,
        "The controller route via 997 reaches −287.837 at yaw −32413. Check which inputs still matter."),
    "fast-5057": _start("Row 5057 after the reset", 3628,
        "Use the original controller prefix. Centering on 3629 keeps yaw zero. No headings are supplied."),
    "early-770": _start("Aim at 770 with the earlier charge", 3588,
        "Leave 982 on 3571 and take the west walk. The baseline reaches yaw −5720 on 3618 "
        "and follows all eight turns to 1191 without any supplied state."),
    "prepared-t11": _start("Prepared T11 drop", 3679,
        "Row 5057 with supplied yaw +1130 after 3629 and −7408 after 3674. "
        "The baseline reaches the box star on 3853 with inherited A. A up misses the box.",
        kind="prepared"),
}


@lru_cache(maxsize=1)
def _driver():
    # Let the UI read STARTS without importing Wafel.
    return runpy.run_path(str(HERE / "skip1041.py"))


def tick(g, pad, held):
    """Advance one poll using (non-A buttons, raw X, raw Y)."""
    if pad[0] & 0x8000:
        raise ValueError("A is fixed by the selected history")
    _driver()["S"]["tick"](g, pad, held)


def _suffix(key):
    """Controller pads from 3585. Unspecified later polls are centered."""
    paths = _driver()["S"]["paths"]()
    fast = paths["fast44"]
    if key in ("charge-982", "rear-aim"):
        return fast
    # grounded.py
    if key == "neutral-3626":
        return fast[:41] + [(0, 8, 0), (0, -34, -128)]
    if key == "kick-punch":
        return fast[:41] + [(B | UP, -34, -128), MOVE]
    if key == "delayed-slide":
        return fast[:41] + [(0, -34, -128), (UP, -34, -128), (0, -120, 0)]
    if key == "braking-b":
        return fast[:41] + [(Z | UP, -35, -104), CENTER, (B, -120, 0)]
    if key == "lip-landing":
        lip = runpy.run_path(str(HERE / "lip-timing.py"))
        walk = [(0, *xy) for xy in lip["WALK_PADS"]]
        kick = [(B | UP if i == 0 else 0, *xy) for i, xy in enumerate(lip["KICK_PADS"])]
        return fast[:22] + walk + kick + [CENTER] * 3 + [(UP, *lip["AIM"]), MOVE]
    if key == "freefall-1136":
        west = runpy.run_path(str(HERE / "west-gap.py"))
        return west["inputs"](west["SHORT"])
    # search-checkpoints.py, natural-997
    if key in ("approach-1191", "natural-1191"):
        short = paths["short"][:41] + [(UP, -60, -128), MOVE]
        short[3603 - 3585] = (0, 84, -79)
        short[3604 - 3585] = (0, *short[3604 - 3585][1:])
        return short
    # reset-bypass.py, row 5057. Both variants use the same future pads.
    if key in ("fast-5057", "prepared-t11"):
        pads = fast[:22] + [(UP, 11, -47), MOVE]
        pads[3602 - 3585] = (0, -25, -121)
        pads += [CENTER] * (3680 - 3608)
        pads += [(0, *xy) for xy in _driver()["TURN"]]
        assert len(pads) == 3738 - 3584
        return pads + [(Z, 0, 0)]
    raise KeyError(key)


def begin(movie: Path, held: bool, key: str):
    """Return the JP game, surface-address map and base(absolute_sample) pads."""
    start = STARTS[key]
    last = start["sample"]
    driver = _driver()
    if key == "early-770":
        from heading3618 import start as earlier_charge, approach
        g, surfaces = earlier_charge(movie, held)
        pads = dict(enumerate(approach(4949), 3572))
        for sample in range(3572, last + 1):
            tick(g, pads[sample], held)
        return g, surfaces, lambda sample: pads.get(sample, CENTER)
    suffix = _suffix(key)
    pads = dict(enumerate(suffix, 3585))
    if last < 3584:
        # air-1044/starts.start normally runs through the release. Stop early
        # here, preserving the remaining charge sticks for the baseline.
        east = driver["E"]
        g = east["STAGE"]["enter_slide"](held)
        for sample, pad in east["inputs"](east["pads"](movie)[:3584], held):
            if sample <= last:
                east["advance"](g, held, pad)
            else:
                pads[sample] = pad[0] & ~east["A"], *pad[1:]
        surfaces = {g.address(f"sSurfacePool[{i}]"):
                    683 + i + sum(i >= c for c in (968, 970, 972, 974, 1094))
                    for i in range(1126)}
    else:
        g, surfaces = driver["S"]["start"](movie, held)

    def base(sample):
        return pads.get(sample, CENTER)

    changes = {3629: 1130, 3674: -7408} if key == "prepared-t11" else {}
    assert bool(changes) == (start["kind"] == "prepared")
    for sample in range(3585, last + 1):
        tick(g, base(sample), held)
        if sample in changes:
            g.write("gMarioState.faceAngle[1]", changes[sample])
    return g, surfaces, base

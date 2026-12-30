"""JP first visit from Kieran's opening through the normal window entry.

The castle approach uses the existing external setup. There are no state
edits in PSS. The compressed pad rows reuse near_pound.py through 3959,
then slow before the stairs, dive uphill, slide back, and press B again.
The final walk and dive test departure with the exposed star still active.
Samples count controller polls, including the star appearance cutscene.
"""
import argparse
import csv
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, tick
from controller_observe import _objects, observe
from near_pound import hitboxes, separation

PADS = Path(__file__).with_suffix(".csv")
TRACE = PADS.with_name("first_visit_trace.csv")
KEYS = ("action", "x", "y", "z", "speed", "vy", "yaw", "floor", "boxAction")
SAMPLES = (3714, 3730, 3959, 4016, 4076, 4130, 4179, 4221, 4237, 4238, 4242,
           4243, 4244, 4245, 4252, 4254, 4360, 4374, 4375, 4410, 4435, 4470)


def inputs():
    pads = {}
    with PADS.open(newline="") as f:
        for row in csv.DictReader(f):
            a, b, buttons, x, y = map(int, row.values())
            assert a == 3585 + len(pads) and b >= a
            assert 0 <= buttons < 0x8000 and -128 <= x <= 127 and -128 <= y <= 127
            pads.update(dict.fromkeys(range(a, b + 1), (buttons, x, y)))
    assert max(pads) == 4500
    return pads


def replay(movie, held):
    g, surfaces = _driver()["S"]["start"](movie, held)
    objects = hitboxes(g)
    rows, first = {}, {}
    for n, pad in inputs().items():
        tick(g, pad, held)
        p = observe(g, surfaces)
        for event in p["events"]:
            first.setdefault(event, n)
        star = (None,) * 4
        if "child" in p["events"]:
            child = _objects(g).child_hint
            star = tuple(g.read(child + "." + field)
                         for field in ("oPosX", "oPosY", "oPosZ", "oIntangibleTimer"))
            if star[-1] == 0:
                first.setdefault("live", n)
        rows[n] = (n, *pad, *(p[k] for k in KEYS), *star, " ".join(p["events"]))
        if n == 4243:
            distance, radius, _, _, gap = separation(g, *objects)
            assert p["action"] == "backward rollout" and p["vy"] == 6
            assert distance < radius == 117 and gap == -6, (distance, radius, gap)
        if n == 4470:
            assert p["floor"] == 1585 and p["action"] == "dive slide"
            assert star == (-6385, -4165, 5770, 0)
    assert first["box"] == 4245 and first["child"] == 4254 and "pickup" not in first
    nearest = min(range(4470, 4501), key=lambda i: rows[i][7])
    print("A held" if held else "A released", first, "minimum Z", rows[nearest])
    return [rows[i] for i in sorted(set(SAMPLES) | {first["live"], nearest, 4500})]


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--record", action="store_true", help="replace the selected sample trace")
    args = ap.parse_args()
    kept = replay(args.movie, True)
    released = replay(args.movie, False)
    assert kept == released
    table = [("sample", "buttonsWithoutA", "stickX", "stickY", *KEYS, "starX", "starY",
              "starZ", "starIntangibleTimer", "events"), *kept]
    if args.record:
        with TRACE.open("w", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows(table)
    with TRACE.open(newline="") as f:
        assert list(csv.reader(f)) == [["" if x is None else str(x) for x in row] for row in table]
    print("Both histories match the selected trace.")

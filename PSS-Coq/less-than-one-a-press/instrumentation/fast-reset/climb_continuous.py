"""Continuous JP climb from the PSS window warp. No mid-course state loads.

Reconstruct from Kieran's local opening and the repository's raw input tables,
or read the exact same controller stream from an earlier --export. Sample
numbers use the existing PSS movie convention, not an elapsed frame count.
"""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import runpy
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_observe import observe

STAGE = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))
FIRST, LAST = 34, 6733
A = 0x8000
DIGEST = "bc1d7ba439eaf0cd0a82f20981dbc030498a89d200178ed5e59019262d8b33ea"
CREST = -3940.995849609375


def rebuild(movie):
    from glance1067 import pads
    east = runpy.run_path(str(HERE.parent / "east-charge/verify.py"))
    stream = dict(east["inputs"](east["pads"](movie)[:3584], True))
    assert list(stream) == list(range(FIRST, 3585))
    tail = pads()
    assert list(tail) == list(range(3585, LAST + 1))
    stream.update({n: (b | A, x, y) for n, (b, x, y) in tail.items()})
    return stream


def read_csv(file):
    stream = {}
    with file.open(newline="") as f:
        for n, row in enumerate(csv.DictReader(f), FIRST):
            assert n == int(row["sample"])
            stream[n] = tuple(int(row[k]) for k in ("buttons", "x", "y"))
    return stream


def verify_stream(stream):
    assert list(stream) == list(range(FIRST, LAST + 1))
    assert all(b & A for b, x, y in stream.values())
    data = b"".join(struct.pack(">Hbb", *pad) for pad in stream.values())
    assert sha256(data).hexdigest() == DIGEST


def start():
    # enter_slide triggers the ordinary window in the castle with A held.
    # Wait through spawn and 15 idle polls, also with A held.
    g = STAGE["enter_slide"](True)
    assert g.read("gMarioState.pos") == [5632., 6144., -5631.]
    surfaces = {g.address(f"sSurfacePool[{i}]"):
                683 + i + sum(i >= cut for cut in (968, 970, 972, 974, 1094))
                for i in range(1126)}
    return g, surfaces


def tick(g, pad):
    STAGE["advance"](g, *pad)
    assert g.read("gCurrLevelNum") == 27
    assert g.read("gPlayer1Controller.buttonDown") & A
    assert not g.read("gPlayer1Controller.buttonPressed") & A


def compare(g, n, row):
    assert int(row["tick"]) == n + 8
    for k, v in zip(("x", "y", "z", "speed"),
                    (*g.read("gMarioState.pos"), g.read("gMarioState.forwardVel"))):
        assert struct.pack(">f", float(row[k])) == struct.pack(">f", v), (n, k)
    assert int(row["face_yaw"]) == g.read("gMarioState.faceAngle[1]"), n
    assert int(row["action"], 16) == g.read("gMarioState.action"), n


def replay(stream, archive=None):
    verify_stream(stream)
    if archive:
        with archive.open(newline="") as f:
            reference = {int(row["tick"]): row for row in csv.DictReader(f)}
    g, surfaces = start()
    heights, first = {}, {}
    for n, pad in stream.items():
        tick(g, pad)
        if archive:
            compare(g, n, reference[n + 8])
        if n < 3585:
            continue
        p = observe(g, surfaces)
        for tag in p["events"]:
            first.setdefault(tag, n)
        if n >= 4254:
            assert "child" in p["events"] and "pickup" not in p["events"], n
        if n >= 4245:
            heights[n] = p["y"]
        if 4458 <= n <= 6704:
            assert p["y"] >= heights[n - 1] and p["action"] == "butt slide", n
        if n == 6704:
            assert (p["x"], p["y"], p["z"], p["floor"]) == (
                -5875.86083984375, CREST, -2620.158203125, 1412)
    assert (first["box"], first["child"]) == (4245, 4254)
    assert "pickup" not in first
    assert (heights[4245], heights[4457]) == (-4368., -4581.4560546875)
    assert max(heights.values()) == CREST
    assert [n for n, h in heights.items() if h == CREST] == [6704]
    print(len(stream), "pads with inherited A and zero new A presses")
    if archive:
        print(len(stream), "matches for X/Y/Z, speed, facing and action")
    print("Box", first["box"], "child", first["child"], "peak", 6704, CREST)
    print("Rise from box hit", CREST - heights[4245],
          "from slide landing", CREST - heights[4457])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization to check the replay")
    ap = argparse.ArgumentParser(description=__doc__)
    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument("--movie", type=Path, help="local movie with Kieran's opening")
    src.add_argument("--pads", type=Path, help="previously exported CSV")
    ap.add_argument("--archive", type=Path, help="optional JP seam2/states.csv")
    ap.add_argument("--export", type=Path, help="write local stand-alone pads after validation")
    args = ap.parse_args()
    controls = rebuild(args.movie) if args.movie else read_csv(args.pads)
    replay(controls, args.archive)
    if args.export:
        with args.export.open("x", newline="") as f:
            out = csv.writer(f)
            out.writerow(("sample", "buttons", "x", "y"))
            out.writerows((n, *q) for n, q in controls.items())

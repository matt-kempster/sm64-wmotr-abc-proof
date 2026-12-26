"""JP boundary checks. Only the baseline uses controller inputs throughout."""
import argparse
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from launch1184 import CENTER, _driver, advance, paths

# First input speed word of each constant band in threshold1191.cpp.
# Quarter zero means no freefall.
BANDS = [(1065353217, 0), (1133182493, 2), (1135166579, 0), (1137768105, 3),
         (1137768106, 0), (1137768133, 3), (1138649213, 2), (1139015269, 1)]
MINIMUM = BANDS[1][0]


def speed(word):
    return struct.unpack(">f", struct.pack(">I", word))[0]


def quarter(game, row):
    if row["action"] != "freefall":
        assert row["action"] == "decelerating"
        return 0
    assert row["floor"] == 1653 and row["floorHeight"] == -8191
    return sum(e["type"] == "FLT_BEGIN_MOVEMENT_STEP" for e in game.frame_log())


def verify(movie, held):
    g, surfaces = _driver()["S"]["start"](movie, held)
    pads = next(r[1] for r in paths() if r[0] == "via1201")
    for t in range(3585, 3699):
        p = advance(g, surfaces, pads.get(t, CENTER), held)
    assert (p["x"], p["y"], p["z"], p["speed"], p["floor"], p["yaw"]) == (
        1575.1424560546875, -2287.62353515625, -6266.39892578125, 289.17120361328125,
        1502, 19402)
    base = g.save_state()
    actual = advance(g, surfaces, CENTER, held)
    assert quarter(g, actual) == 2 and actual["speed"] == 288.17120361328125
    print("inherited A", held, "controller", actual["speed"], actual["x"], actual["z"])

    def prepared(value):
        g.load_state(base)
        # One isolated intervention before 3699. All remaining fields
        # come from the controller run, including the floor and camera.
        g.write("gMarioState.forwardVel", value)
        return advance(g, surfaces, CENTER, held)

    for v in (0, 1):
        assert prepared(v)["action"] == "stomach slide"
    words = {1140981760, BANDS[0][0]}
    for word, _ in BANDS[1:]:
        words.update((word-1, word))
    words.update(range(MINIMUM-256, MINIMUM+257))
    for word in sorted(words):
        p = prepared(speed(word))
        expected = next(q for first, q in reversed(BANDS) if first <= word)
        assert quarter(g, p) == expected, (word, expected, p)
    print("matched boundary samples", len(words))

    p = prepared(speed(MINIMUM-1))
    assert p["floor"] == 1507 and p["wall"] == 1190
    pushes = [e for e in g.frame_log() if e["type"] == "FLT_WALL_PUSH"]
    assert pushes[2]["from"][0] == 1683.0
    p = prepared(speed(MINIMUM))
    assert (p["x"], p["z"], p["speed"], p["pushes"]) == (
        1683.00048828125, -6270.16064453125, 276.985260009765625, [1191, 1191])
    assert p["first"] and p["request"]
    for t in range(3699, 3726):
        if t > 3699:
            p = advance(g, surfaces, CENTER, held)
        assert p is not None and "pair" not in p["events"] and "pickup" not in p["events"]
        if t in (3699,3700,3724,3725):
            print("prepared", t, *(p[key] for key in ("action","speed","x","z","vx","pushes")))
        if t == 3700:
            assert not p["request"] and not p["first"]
            assert p["pushes"] == [974, 975] and p["vx"] > 260
        if t == 3725:
            assert p["action"] == "backward air kb" and p["speed"] == -16


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    for held in (True, False):
        verify(args.movie, held)

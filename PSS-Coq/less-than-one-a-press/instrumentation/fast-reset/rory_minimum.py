"""Supplied JP braking approach to Rory Coughlan's guardrail pin.

Test the 73 consecutive speeds in the calculator's first successful band,
including one failing Float32 on either side. See docs/pin-entry.md.
"""
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_pin import S, BRAKE, initial, read_inputs, advance
from rory_arch import check_a
from rory_release import tail


def single(bits):
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def run(state, movie, opening):
    _, pads = read_inputs(state, movie)
    g, surfaces = S["start"](opening, True)
    root = g.save_state()
    successes = 0
    trials = []
    for delta in range(-1, 74):
        speed = single(0x438CC0ED + delta)
        initial(g, root, surfaces, (1652, -1925.444091796875, -2614, speed, -24544))
        for j in range(1, 268):
            p = advance(g, surfaces, (8, 0, 0), True)
            check_a(g, True)
            if p["act"] != BRAKE:
                print("lost", speed, j, p["action"], p["floor"], p["speed"])
                assert (delta, j) in [(-1, 9), (73, 2)]
                break
            if delta == 0:
                if j <= 10 or j == 267:
                    print(j, p["speed"], p["floor"], p["x"], p["z"], p["pushes"])
                count = 1 if j == 1 else 2 if j == 2 else 3 if j <= 8 else 4
                assert p["pushes"] == [894, 1050] * count
                if j in (1, 9, 267):
                    assert p["speed"] == {1: 281.6334228515625, 9: 282.6429443359375,
                                          267: 315.20001220703125}[j]
                if 308 <= p["speed"] <= 317:
                    # Keep exactly Rory's B stick and remaining inputs.
                    cp = g.save_state()
                    row = tail(g, surfaces, pads)
                    trials.append((j, p["speed"], row))
                    g.load_state(cp)
        else:
            assert 0 <= delta <= 72 and p["speed"] >= 315.1 and p["floor"] == 1541
            successes += 1
    assert successes == 73
    print("held to +315.1", successes)
    print("unchanged tail", len(trials), "box breaks", sum(bool(r[6]) for _, _, r in trials),
          "pickups", sum(bool(r[8]) for _, _, r in trials))


if __name__ == "__main__":
    run(*map(Path, sys.argv[1:]))

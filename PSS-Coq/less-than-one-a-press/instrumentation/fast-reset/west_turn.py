"""Verify the attempted turn away from the west wall after the box break."""
import argparse
import csv
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from uphill import HERE, start, tick, row


def replay(movie):
    game, surfaces = start(movie, True)
    last = 4410
    for name, end in (("west_climb.csv", 4445), ("west_turn.csv", 4488)):
        with (HERE / name).open(newline="") as source:
            for record in csv.DictReader(source):
                sample = int(record["sample"])
                if sample > end:
                    break
                assert sample == last + 1
                pad = tuple(int(record[key]) for key in ("buttonsWithoutA", "stickX", "stickY"))
                assert pad[0] == (0x4000 if sample == 4475 else 0)
                assert all(-128 <= v <= 127 for v in pad[1:])
                tick(game, pad, True)
                if sample >= 4446:
                    actual = row(game, surfaces, sample)
                    assert "child" in actual["events"] and "pickup" not in actual["events"]
                    for key in record:
                        if key not in ("buttonsWithoutA", "stickX", "stickY"):
                            assert str(actual[key]) == record[key], (sample, key, actual[key])
                    if sample == 4485:
                        assert actual["floor"] == 778 and actual["yaw"] == 16108
                        print("Landing distance east of the contact line", actual["x"] + 6819)
                last = sample
        assert last == end
    print("Matched the recorded turn through", last)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    replay(parser.parse_args().movie)

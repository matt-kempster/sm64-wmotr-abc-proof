"""Verify the conditional finish data from replay.sh or the archived CSVs."""
import argparse
import csv
from pathlib import Path


def check(directory, name, dx, y, buttons, success):
    with (directory / f"{name}.csv").open(newline="") as handle:
        rows = list(csv.DictReader(handle))
    by_tick = {int(row["tick"]): row for row in rows}
    assert list(by_tick) == list(range(39, 191))
    assert [int(r["tick"]) for r in rows if int(r["buttons"])] == buttons
    assert all(int(r["buttons"]) in (0, 8192) for r in rows)
    initial = by_tick[40]
    assert initial["action"] == "0100088c"
    assert [float(initial[k]) for k in ("x", "y", "z", "vy")] == [-6385 + dx, y, 5770, -16]
    assert initial["box_action"] == "2" and initial["stars"] == "0"
    assert initial["box_behavior"] == "2250" and initial["star"] == "00000000"
    assert any(r["box_action"] == "3" for r in rows)
    child = next(r for r in rows if r["star_parent"] != "00000000")
    assert child["star"] != initial["box"] and child["star_behavior"] == "07f8"
    assert child["star_parent"] == initial["box"] and child["star_param"] == "00080000"
    tangible = next(r for r in rows if r["star_type"] == "00001000")
    assert tangible["star_y"] == "-4165" and tangible["time_stop"] == "0"
    if success:
        collected = next(r for r in rows if r["stars"] == "1")
        assert collected["used"] == child["star"]
        assert collected["action"] == "00001904"
        assert int(collected["tick"]) == success
    else:
        assert all(r["stars"] == "0" for r in rows)
    if name.startswith("side"):
        assert by_tick[41]["floor"] == "-4484"
        assert float(tangible["y"]) == (-4314 if success else -4365)
    else:
        assert by_tick[60]["platform"] == initial["box"] and by_tick[60]["y"] == "-4096"
    print(f"{name}: {'collected at tick ' + str(success) if success else 'missed through tick 190'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path, default=Path(__file__).with_name("evidence"))
    directory = parser.parse_args().directory
    check(directory, "side-pass", 85, -4424, [40], 157)
    check(directory, "side-miss", 85, -4425, [40], 0)
    check(directory, "top-neutral", 0, -3950, [40], 0)
    check(directory, "top-double", 0, -3950, [40, 62], 181)


if __name__ == "__main__":
    main()

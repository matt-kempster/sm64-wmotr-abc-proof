"""Cross-check the retained US observations against the independent JP replays."""
import csv
from pathlib import Path
import struct

HERE = Path(__file__).resolve().parent


def rows(file):
    with (HERE / file).open(newline="") as stream:
        return list(csv.DictReader(stream))


def single(value):
    return struct.pack("f", float(value))


def compare(case, reference):
    assert reference
    for jp in reference:
        i = int(jp["sample"])
        us = observations[case, i]
        for k, col in zip(("x", "y", "z", "speed", "vx", "vy", "vz"),
                          ("x", "y", "z", "forward", "vx", "vy", "vz")):
            if k in jp:
                assert single(jp[k]) == single(us[col]), (case, i, k, jp[k], us[col])
        assert jp["action"] == us["action"] and jp.get("yaw", jp.get("face_yaw")) == us["face_yaw"]
        if "box_action" in jp:
            assert jp["box_action"] == us["box_action"]
    print(case, len(reference), "JP observations matched")


stock = rows("stock-us.csv")
observations = {(r["case"], int(r["sample"])): r for r in stock}
assert len(stock) == len(observations)
for row in stock:
    held = row["case"] in ("equal", "upper", "carry", "chosen")
    assert int(row["down"]) & 0x8000 == int(held) * 0x8000 and not int(row["pressed"]) & 0x8000
    if row["case"] not in ("upper", "chosen"):
        assert row["box_action"] == "2" and row["child"] == "00000000"

compare("left", rows("left-jp.csv"))
compare("exact", [r for r in rows("rail-jp.csv") if r["carry_A"] == "0" and
                  r["branch"] == "controller" and int(r["sample"]) < 4690])
for flag, name in enumerate(("equal", "upper")):
    compare(name, [r for r in rows("rail-finish-jp.csv") if r["carry_A"] == "1" and
                   r["supplied_departure"] == str(flag)])
west = rows("west-jp.csv")
compare("triple", [r for r in west if r["route"] == "triple" and int(r["sample"]) <= 2167])
compare("carry", [r for r in west if r["route"] == "contact" and r["case"] in ("natural", "reached")])
compare("chosen", [r for r in west if r["route"] == "contact" and r["case"] == "both"])

for i, wall in enumerate(("1044", "1186", "1041", "1188")):
    assert observations["triple", 2140 + 4 * i]["quarter4_upper_wall_lines"].split()[-1] == wall
target = next(r for r in rows("../pre-1186/geometry-us.csv") if r["tick"] == "15")
for case, sample in (("exact", 4677), ("equal", 4678), ("upper", 4678)):
    hit = observations[case, sample]
    assert hit["stored_wall_line"] == "1044"
    assert all(single(hit[key]) == single(target[key]) for key in "xyz")
for case, origin in (("chosen", 2156), ("upper", 4678)):
    assert observations[case, origin]["stored_wall_line"] == "1044"
    for n, lines in enumerate(("1186", "1041", "1189", "903 1034"), 1):
        assert observations[case, origin + 3 * n]["quarter4_upper_wall_lines"] == lines
    assert observations[case, origin + 69]["box_action"] == "3"
    child = observations[case, origin + 78]["child"]
    final = observations[case, origin + 184]
    assert child != "00000000" and child == final["child"] == final["used"]
print("US wall order, position, controls and same-child pickups checked.")

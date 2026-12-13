"""Reproduce the left rail entrance, charge and downhill flight without pressing A."""
import argparse
from collections import Counter
import csv
import hashlib
import itertools
import math
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))
DIGEST = "164b8491cb68bb5f58e3b2127a2480120ff9011a664a854205e55efbf9cdfc63"
LAND = 0x04000471
AIR = 0x0100088C
MARKS = {514, 627, 663, 665, 666, 667, 867, 1867, 2867, 3867, 4538, 4539,
         4540, 4541, 4548, 4554, 4555, 4556, 4562}


def replay(movie, scan, all_sticks):
    prefix = movie.read_bytes()[1024:1024 + 4 * 513]
    assert hashlib.sha256(prefix).hexdigest() == DIGEST
    game = STAGE["enter_slide"]()

    def read(key):
        return game.read("gMarioState." + key)

    def step(pad):
        assert not pad[0] & 0x8000
        STAGE["advance"](game, *pad)
        assert game.read("gCurrLevelNum") == 27
        assert not game.read("gPlayer1Controller.buttonDown") & 0x8000
        assert not game.read("gPlayer1Controller.buttonPressed") & 0x8000

    def walls():
        return [e["surface"] + 683 for e in game.frame_log()
                if e["type"] == "FLT_WALL_PUSH" and e["surface"] < 968]

    for q in struct.iter_unpack(">Hbb", prefix[34 * 4:]):
        step(q)
    sites = {}
    log = []
    with (HERE / "left-inputs.csv").open(newline="") as stream:
        for i, row in enumerate(csv.DictReader(stream), 514):
            assert int(row["sample"]) == i
            step(tuple(int(row[k]) for k in ("buttons", "x", "y")))
            x, y, z = read("pos")
            speed = read("forwardVel")
            action = read("action")
            if 667 <= i <= 4540:
                assert y == -1940.01123046875 and z == -2760 and speed < 0, i
                if i % 2:
                    assert action == LAND and x == 1456
                    assert read("floor") == game.address("sSurfacePool[537]")
                else:
                    assert action == AIR and x < 1456 and read("floorHeight") == -8191
                    if scan and i > 1867 and -speed > 145 and round(-speed) not in sites:
                        sites[round(-speed)] = (i, game.save_state())
            if i == 4540:
                assert speed == -200.34036254882812
                departure = game.save_state()
            if i == 4541:
                assert 1050 in walls() and action == AIR
            if i == 4554:
                assert action == LAND and abs(speed + 188.425) < .001
            if i in MARKS:
                log.append([i, x, y, z, speed, read("faceAngle[1]"), *read("vel"), f"{action:08x}",
                            " ".join(map(str, walls()))])
    assert i == 4562
    print("Verified 1,936 returns at X = 1456, followed by the flight past 1044.")

    if all_sticks:
        count = Counter()
        for x, y in itertools.product(range(-128, 128), repeat=2):
            game.load_state(departure)
            step((0, x, y))
            count[read("action")] += 1
        print("Next actions", count)
        assert count[LAND] == 0 and sum(count.values()) == 65536
    if scan:
        assert len(sites) == 56
        first = Counter()
        closest = math.inf
        best = None
        for tag in sorted(sites, reverse=True):
            sample, seed = sites[tag]
            for delay, offset, drift, slow in itertools.product([0, 1], [.11, .43], [1.5, .94], [0, 4]):
                game.load_state(seed)
                for j in range(16):
                    delta = drift if j > delay else -offset if j == delay else 0
                    if delay < j < delay + slow:
                        delta = 2.5
                    angle = math.pi + delta - read("area.camera.yaw") * math.tau / 65536
                    step((0, round(114 * math.sin(angle)), round(-114 * math.cos(angle))))
                    pos = read("pos")
                    if pos[2] < -4000 and 1044 in walls():
                        first[read("action")] += 1
                        dist = math.dist(pos, [1480.072998046875, -2142.602294921875, -4360.9228515625])
                        if dist < closest:
                            closest = dist
                            best = sample, delay, offset, drift, slow, j + 1, pos, read("forwardVel")
                        break
                    if pos[2] < -4800:
                        break
        print("896 exits. First 1044 contact by action", first, "closest", closest, best)
        assert first == {0x008C0453: 243, AIR: 155, 0x0800034B: 3}
        assert abs(closest - 2.236300312518954) < .00001
    return log


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--all-sticks", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rows = replay(args.movie, args.scan, args.all_sticks)
    path = HERE / "left-jp.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            w = csv.writer(stream, lineterminator="\n")
            w.writerow("sample x y z speed yaw vx vy vz action first_block_wall_lines".split())
            w.writerows(rows)
    with path.open(newline="") as stream:
        assert list(csv.reader(stream))[1:] == [list(map(str, row)) for row in rows]

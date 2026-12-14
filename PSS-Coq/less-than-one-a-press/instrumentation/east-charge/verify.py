"""Controller replay from normal PSS entry to the lower east charge and back uphill."""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import math
import runpy
import struct

HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE.parents[1] / "normal-entry/replay.py"))
PREFIX = "ee44a54b8618b49a6682533dc66dd22364b1c3b7f1d614e2f3ce9fa7638c6f5e"
AIR, LAND, SLIDE, DECEL = 0x0100088C, 0x04000471, 0x008C0453, 0x0400044A
A, B, Z = 0x8000, 0x4000, 0x2000
PEAK = -401.1207275390625
CHECKS = {482, 514, 515, 533, 534, 571, 600, 650, 700, 750, 800, 850, 900,
          904, 905, 915, 916, 917, 918, 919, 3580, 3581, 3582, 3583, 3584,
          3585, 3603, 3606, 3607, 3608, 3629, 3630, 3636, 3637, 3672, 3673,
          3674, 3678, 3679, 3683, 3690}
HEADER = "history,sample,floor,action,x,y,z,vx,vy,vz,forward,face_yaw,slide_yaw,walls".split(",")


def pads(movie):
    with movie.open("rb") as stream:
        stream.seek(1024)
        prefix = stream.read(482 * 4)
    assert sha256(prefix).hexdigest() == PREFIX, "Expected Kieran's PSS high-speed opening"
    result = list(struct.iter_unpack(">Hbb", prefix))
    for name, last in (("entry", 917), ("charge", 3584), ("exit", 3690)):
        with (HERE / (name + ".csv")).open(newline="") as stream:
            for row in csv.DictReader(stream):
                assert int(row["first_sample"]) == len(result) + 1
                if name == "charge":
                    raw = bytes.fromhex(row["stick_pairs_hex"])
                    result.extend((0, x, y) for x, y in struct.iter_unpack("bb", raw))
                else:
                    result.extend([tuple(int(row[k]) for k in ("buttons", "x", "y"))]
                                  * int(row["count"]))
        assert len(result) == last
    assert all(not buttons & A for buttons, x, y in result)
    return result


def inputs(original, held):
    # Align to completed movie samples. The inherited-A opening uses one extra poll.
    if held:
        finish = {51: 69, 57: 58, 58: 70, 59: 69}
        for i in range(60):
            yield i + 34, (A | (B if i in (33, 44) else 0), 0, finish.get(i, 127))
    changes = {515: (Z, -10, -70), 516: (0, -125, -79), 533: (0, -106, -103)}
    for index in range(93 if held else 34, len(original)):
        q = original[index]
        if held:
            b, x, y = changes.get(index + 1, q)
            q = b | A, x, y
        yield index + 1, q


def advance(game, held, q):
    STAGE["advance"](game, *q)
    assert game.read("gCurrLevelNum") == 27
    assert game.read("gPlayer1Controller.buttonDown") & A == (A if held else 0)
    assert game.read("gPlayer1Controller.buttonPressed") & A == 0


def check_stock(row, sample, action, pos, vel, speed, yaw):
    assert int(row["sample"]) == sample and int(row["level"]) == 27
    assert int(row["action"], 16) == action and int(row["face_yaw"]) == yaw
    assert not (int(row["down"]) | int(row["pressed"])) & A
    for key, value in zip(("x", "y", "z", "vx", "vy", "vz", "forward"), (*pos, *vel, speed)):
        assert struct.pack(">f", float(row[key])) == struct.pack(">f", value), (sample, key)


def sweep(game):
    before = game.save_state()
    counts = {AIR: 0, SLIDE: 0}
    best = {}
    for x in range(-128, 128):
        for y in range(-128, 128):
            game.load_state(before)
            STAGE["advance"](game, 0, x, y)
            act = game.read("gMarioState.action")
            counts[act] += 1
            choice = game.read("gMarioState.forwardVel"), x, y
            if act not in best or choice < best[act]:
                best[act] = choice
    game.load_state(before)
    assert counts == {AIR: 30528, SLIDE: 35008}
    assert best == {AIR: (PEAK, 8, -128), SLIDE: (-401.12164306640625, -7, -128)}
    STAGE["advance"](game, 0, -7, -128)
    assert game.read("gMarioState.vel") == [0, 0, -89.99999237060547]
    game.load_state(before)
    print("Checked all 65,536 unbuttoned sticks from the last landing.")


def boundary_and_turns(game, held, walls, gate_stock):
    before = game.save_state()

    def tick(q):
        b, x, y = q
        advance(game, held, (b | (A if held else 0), x, y))

    # These two controller branches meet the two adjacent normal velocities
    # at the wall. Their sideways components and positions differ.
    for stick, last, vz, z, action in (
        (-101, -124, 400.000244140625, -1828.0, LAND),
        (-105, -121, 400.000274658203125, -1427.99951171875, AIR),
    ):
        game.load_state(before)
        def gate_tick(n, q):
            tick(q)
            if gate_stock:
                sample = gate_stock[0 if action == LAND else 1][n]
                read = game.read
                check_stock(sample, n, read("gMarioState.action"), read("gMarioState.pos"),
                            read("gMarioState.vel"), read("gMarioState.forwardVel"),
                            read("gMarioState.faceAngle[1]"))

        gate_tick(3581, (0, -8, -67))
        gate_tick(3582, (0, 8, stick))
        assert game.read("gMarioState.pos[2]") == -1828
        assert game.read("gMarioState.action") == AIR
        gate_tick(3583, (0, -16, last))
        assert game.read("gMarioState.vel[2]") == vz
        assert game.read("gMarioState.pos[2]") == z
        assert game.read("gMarioState.action") == action
        assert (768 in walls()) == (action == LAND)
        if action == LAND:
            assert game.read("gMarioState.floor") == game.address("sSurfacePool[299]")

    # The T11 search branched before the two additional charging polls.
    game.load_state(before)
    tick((0, -8, -128))
    tick((0, 8, -128))
    assert game.read("gMarioState.forwardVel") == -400.993011474609375
    release = game.save_state()
    with (HERE / "turns.csv").open(newline="") as stream:
        turns = list(csv.DictReader(stream))
    for line, last, distance, error, speed in (
        ("position", 3693, 110.141, 169.277, -271.54834),
        ("direction", 3692, 363.943, 1.406, -271.96130),
        ("positive", 3672, 204.377, 123.135, 315.81805),
    ):
        game.load_state(release)
        rows = [r for r in turns if r["line"] == line]
        assert [int(r["sample"]) for r in rows] == list(range(3583, 3607))
        for r in rows:
            tick(tuple(int(r[k]) for k in ("buttons", "x", "y")))
        for _ in range(3607, last + 1):
            tick((0, 0, 0))
            pushes = walls()
            assert (903, 1034) not in zip(pushes, pushes[1:])
        assert game.read("gMarioState.action") == DECEL
        assert abs(game.read("gMarioState.forwardVel") - speed) < 0.00001
        p = game.read("gMarioState.pos")
        vx, _, vz = game.read("gMarioState.vel")
        angle = math.atan2(vx, vz) - math.atan2(-324.573, 78.1337)
        assert abs(math.dist(p, (997.484497, -2369.03833, -5618.12109)) - distance) < 0.001
        assert abs(abs(math.degrees(math.remainder(angle, math.tau))) - error) < 0.001
    game.load_state(before)


def westward(game, held, walls):
    before = game.save_state()
    controls = ([(0, -94, 32)] * 14 + [(0, -116, -33)] * 3 + [(0, -16, 119)] * 2
                + [(8, 23, 118), (0, 23, 118)] + [(0, 0, 0)] * 7)
    for n, (b, x, y) in enumerate(controls, 3607):
        advance(game, held, (b | (A if held else 0), x, y))
        if n >= 3630:
            assert game.read("gMarioState.action") == DECEL
            expected = 358.771942138671875 - (n - 3630)
            assert game.read("gMarioState.forwardVel") == (-expected if n == 3634 else expected)
            if n == 3630:
                assert 770 in walls() and game.read("gMarioState.vel[0]") < -253
            if n == 3634:
                assert 779 in walls()
    game.load_state(before)


def dive(game, held, wall_line):
    before = game.save_state()
    for i in range(1, 17):
        advance(game, held, ((A if held else 0) | (B if i == 15 else 0), 0, -117))
        if i == 15:
            assert game.read("gMarioState.forwardVel") == 373.370635986328125
            assert game.read("gMarioState.action") == 0x010208B0
            assert 695 in wall_line()
    assert game.read("gMarioState.forwardVel") == -16
    game.load_state(before)


def replay(original, held, stock=None, all_sticks=False, gate_stock=None):
    game = STAGE["enter_slide"](held)

    def read(field):
        return game.read("gMarioState." + field)

    # Map pool indices to collision.inc.c lines, skipping the COL_TRI_INIT lines.
    labels = [683 + i + sum(i >= cut for cut in (968, 970, 972, 974, 1094))
              for i in range(1126)]
    floors = {game.address(f"sSurfacePool[{i}]"): label for i, label in enumerate(labels)}

    def walls():
        return [labels[e["surface"]] for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]

    assert [game.read(f"sSurfacePool[299].vertex{i}") for i in (1, 2, 3)] == [
        [-5845, -3931, -1778], [-5743, -3931, -1777], [-5721, -3839, -2592]]
    assert [game.read(f"sSurfacePool[85].vertex{i}") for i in (1, 2, 3)] == [
        [-5845, -3010, -1778], [-5026, -5058, -1778], [-5845, -5058, -1778]]
    results = []
    milestones = iter((333, 345.845, 360.845, 400))
    target = next(milestones)
    first = None
    returns = 0
    peak = 0
    for n, q in inputs(original, held):
        advance(game, held, q)
        pos, vel, speed = read("pos"), read("vel"), read("forwardVel")
        floor, action, yaw = floors.get(read("floor"), ""), read("action"), read("faceAngle[1]")
        if stock is not None:
            check_stock(stock[n], n, action, pos, vel, speed, yaw)
        if gate_stock and n <= 3580:
            for log in gate_stock:
                check_stock(log[n], n, action, pos, vel, speed, yaw)
        if floor == 982 and first is None:
            first = n
        if n == 533:
            assert floor == 895 and action == 0x0800034B and yaw == -16323
        if n == 571:
            assert action == SLIDE and speed < 0
        if n == 905:
            assert first == n and action == SLIDE
        record = n in CHECKS
        if 916 <= n <= 3584:
            assert pos[1:] == [-3925.2431640625, -1828.0] and abs(pos[0] + 5742) < 1
            assert 768 in walls() and speed < 0
            if n % 2:
                assert action == LAND and floor == 982 and vel[1] == -4
                returns += 1
            else:
                assert action == AIR and read("floorHeight") == -8191 and vel[1] == 0
                if -speed >= target:
                    record = True
                    target = next(milestones, float("inf"))
            peak = min(peak, speed)
        if 3608 <= n <= 3687:
            pushes = walls()
            assert all(pair != (903, 1034) for pair in zip(pushes, pushes[1:]))
        if n == 3583:
            assert vel[2] == 400.000213623046875
        if n == 3584:
            assert speed == PEAK and yaw == -32768
        if n == 3585:
            assert action == AIR and pos[2] > -1500 and 768 not in walls()
        if n == 3603:
            assert action == LAND and speed == -384.772064208984375
        if n == 3630:
            assert action == DECEL and vel[2] < -360 and speed < -360
        if n == 3637:
            assert 1135 in walls() and speed > 353
        if n == 3679:
            assert 1186 in walls() and speed < 0
        if record:
            results.append(["held" if held else "released", n, floor, f"{action:08x}", *pos, *vel,
                            speed, yaw, read("slideYaw"), " ".join(map(str, dict.fromkeys(walls())))])
        if n == 3580:
            boundary_and_turns(game, held, walls, gate_stock)
        if n == 3606:
            westward(game, held, walls)
        if n == 3583 and all_sticks:
            sweep(game)
        if n == 3584:
            dive(game, held, walls)
    assert returns == 1334 and peak == PEAK and target == float("inf")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--stock", type=Path, help="optional complete released-A US observer CSV")
    parser.add_argument("--gate-stock", nargs=2, type=Path, metavar=("CATCH", "PASS"),
                        help="optional released-A US observations for both air-speed endpoints")
    parser.add_argument("--all-sticks", action="store_true")
    parser.add_argument("--write", action="store_true", help="refresh the recorded JP checkpoints")
    args = parser.parse_args()
    original = pads(args.movie)
    stock = None
    if args.stock:
        with args.stock.open(newline="") as stream:
            stock = list(csv.DictReader(stream))
        assert len(stock) == len(original) + 1
    gates = []
    for path in args.gate_stock or []:
        with path.open(newline="") as stream:
            log = list(csv.DictReader(stream))
        assert len(log) == 3584
        gates.append(log)
    released = replay(original, False, stock, args.all_sticks, gates)
    held = replay(original, True)
    assert [r[1:] for r in released if r[1] >= 571] == [r[1:] for r in held if r[1] >= 571]
    rows = [HEADER] + released + [r for r in held if r[1] < 571]
    path = HERE / "observations.csv"
    if args.write:
        with path.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows(rows)
    with path.open(newline="") as stream:
        assert list(csv.reader(stream)) == [list(map(str, r)) for r in rows]
    print("Both A histories verified on 982 with 1,334 returns and a -401.120728 departure.")
    if gates:
        print("Stock US agrees on all 3,549 samples of each wall-limit branch.")
    if stock is not None:
        print("Stock US agrees for all 3,656 released-A samples from 35 to 3690.")


if __name__ == "__main__":
    main()

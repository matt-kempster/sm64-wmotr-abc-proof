"""Follow-ups to west_rhythm, only branching after the window replay.

The first test changes controller inputs. The second computes a necessary
floor condition on the static map, without advancing any supplied state.
"""
import sys
from math import hypot
from pathlib import Path
from itertools import product
from collections import Counter

sys.path.insert(0, str(Path(__file__).resolve().parent))
from west_rhythm import A, PEAK, route, start, sticks, tick, observe
from first_ascent import single, cells
from climb_continuous import STAGE


def western(offset):
    g, faces = start()
    checkpoints = {}
    pads = {}
    last = 7111 if offset == 183 else 7099
    for n, pad in route(g, offset):
        tick(g, pad)
        pads[n] = pad
        if n >= last - 6 or n == 4245:
            p = observe(g, faces)
            if n == 4245:
                assert "box" in p["events"]
            else:
                assert "child" in p["events"] and "pickup" not in p["events"]
                checkpoints[n] = g.save_state()
    assert n == last and p["y"] == PEAK
    return g, faces, pads, checkpoints


def descend():
    g, faces, _, saved = western(183)
    table = sticks(g)
    read = lambda name: g.read("gMarioState." + name)

    def drive(a):
        tick(g, table[(read("slideYaw") + a - read("area.camera.yaw")) % 65536])

    best = {}
    count = rails = 0
    for delay in range(0, 27, 2):
        g.load_state(saved[7111])
        for _ in range(delay):
            drive(0)
        common = g.save_state()
        for angle in range(-16384, 20001, 512):
            count += 1
            g.load_state(common)
            for n in range(1, 106):
                drive(angle)
                x, y, z = read("pos")
                floor = faces.get(read("floor"))
                wall = faces.get(read("wall"))
                if floor in (981, 982):
                    rails += 1
                    break
                for key, value in (
                    ("height at east wall", y if wall in (783, 784) else None),
                    ("distance to charger", -hypot(x + 5742, z + 1828)),
                    ("east at charge height", x if y >= -3925.2431640625 else None),
                ):
                    if value is not None and value > best.get(key, (-1e6,))[0]:
                        best[key] = value, delay, angle, n, x, y, z, floor, wall
                if z > -1777 or y < -4100:
                    break
    print(count, "schedules,", rails, "rail visits")
    for key, value in best.items():
        print(key, value)
    assert count == 1008 and rails == 0
    assert best["height at east wall"][0] == -4005.269775390625


def rail():
    g, _, _, _ = western(183)
    # Compare full-precision heights using the game's F32 operation order.
    # A ground quarter queries the floor at the old Y truncated to int.
    for ids in ((1131, 1133), (981, 982)):
        best = None
        eligible = 0
        x0, y0, z0 = g.read("gMarioState.pos")
        for fid in ids:
            for x, z, y in cells(g, fid):
                if int(y0) < single(y - 78.0):
                    continue
                eligible += 1
                # In the negative quadrant, query X=i means i-1 < X <= i.
                dx = max(0., x - 1 - x0, x0 - x)
                dz = max(0., z - 1 - z0, z0 - z)
                row = (hypot(dx, dz), fid, x, z, y)
                if best is None or row < best:
                    best = row
        print("rail cells", ids, eligible, "nearest", best,
              "speed lower bound without pushes", 4*(best[0] - .001))


def return_turns():
    """Can a second change of direction recover the lost height?"""
    g, faces, _, saved = western(183)
    table = sticks(g)
    read = lambda field: g.read("gMarioState." + field)
    angles = range(-32768, 32768, 2048)
    changes = (4, 8, 16, 24, 32)

    def drive(angle):
        tick(g, table[(read("slideYaw") + angle - read("area.camera.yaw")) % 65536])

    attempts = visits = returns = 0
    retry_count = climbs = 0
    smallest = (1e5,)
    gain = (-1e5,)
    best = {}
    for a in angles:
        g.load_state(saved[7111])
        for count in range(1, max(changes) + 1):
            drive(a)
            if count not in changes:
                continue
            checkpoint = g.save_state()
            for b in angles:
                g.load_state(checkpoint)
                attempts += 1
                returned = False
                for j in range(1, 97):
                    drive(b)
                    x, y, z = read("pos")
                    fid = faces.get(read("floor"))
                    wall = faces.get(read("wall"))
                    if fid in (981, 982, 1131, 1133):
                        visits += 1
                        break
                    if not returned and wall in (785, 1130):
                        returns += 1
                        returned = True
                        # At the first reported west wall after the turn,
                        # give the slide twelve polls to start up again.
                        contact = g.save_state()
                        smallest = min(smallest, (read("slideVelZ"), a, count, b, j))
                        for c in angles:
                            g.load_state(contact)
                            retry_count += 1
                            rising = False
                            for k in range(1, 13):
                                drive(c)
                                h = read("pos[1]")
                                rising |= h > y
                                gain = max(gain, (h - y, a, count, b, j, c, k))
                            climbs += rising
                        g.load_state(contact)
                    for label, score in (
                        ("highest after switch", y),
                        ("back at west wall", y if wall in (785, 1130) else None),
                        ("at east wall", y if wall in (783, 784) else None),
                    ):
                        if score is not None and score > best.get(label, (-1e6,))[0]:
                            best[label] = score, a, count, b, j, x, z, fid, wall
                    if z > -1600 or y < -4100:
                        break
            g.load_state(checkpoint)
    print(attempts, "turns", visits, "reached rail", returns, "returned to west wall")
    print("minimum initial slide Z", smallest)
    print(retry_count, "restarts", climbs, "surpassed contact", "largest change", gain)
    assert returns == 1669 and retry_count == len(angles) * returns
    for name, result in best.items():
        print(name, result)
    assert attempts == len(angles)**2 * len(changes)


def departures(offset):
    g, faces, pads, saved = western(offset)
    last = max(saved)
    high = (-1e5,)
    stats = Counter()
    for n in range(last - 5, last + 2):
        # All raw sticks from the last position on 1408. For buttons test a
        # neutral and eight compass directions plus the recorded stick.
        sticks9 = list(product((-100, 0, 100), repeat=2)) + [pads.get(n, (A,0,0))[1:]]
        def trials():
            for mask in range(32):
                buttons = sum(v for i, v in enumerate((A, 0x4000, 0x2000, 0x10, 8))
                              if mask & (1 << i))
                for x, y in sticks9:
                    yield buttons, x, y
            if n == last - 2:
                for x in range(-128, 128):
                    for y in range(-128, 128):
                        yield A, x, y
        for pad in trials():
            g.load_state(saved[n-1])
            # Releasing A is allowed. It stays released for the whole branch.
            buttons = pad[0] & A
            for j in range(n, last + 3):
                actual = pad if j == n else (buttons, *pads.get(j, (A,0,0))[1:])
                STAGE["advance"](g, *actual)
                assert not g.read("gPlayer1Controller.buttonPressed") & A
                if j == n:
                    stats[g.read("gMarioState.action")] += 1
                y = g.read("gMarioState.pos[1]")
                if y > high[0]:
                    high = y, n, pad, j
    print(offset, "first actions", stats, "best", high)
    assert high[0] == PEAK and stats == {0x008C0453: 67776}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use the normal interpreter with assertions enabled.")
    if "--sticks" in sys.argv:
        for a in (183, 204):
            departures(a)
    elif "--turns" in sys.argv:
        return_turns()
    else:
        rail()
        descend()

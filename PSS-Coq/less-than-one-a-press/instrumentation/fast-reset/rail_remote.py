"""Replay the height, speed and timing tests from the recorded cuboids."""
import sys
from pathlib import Path
from struct import pack, unpack
from rail_regions import allowance, distance


def f32(x):
    return unpack("f", pack("f", x))[0]


def contact(initial, steps):
    # Use full-frame vertical speeds, allowing the collision on any quarter.
    summed = 0
    for i in range(steps):
        vy = max(-75, initial - i * 4)
        if i + 1 == steps:
            last = [summed + q * vy / 4 for q in (1, 2, 3, 4)]
            return min(last) - 0.25, max(last) + 81.25
        summed += vy


def flight(n):
    cases = []
    for bounce in range(1, n):
        a, b = contact(0, bounce)
        c, d = contact(min(37.5, 2 * bounce), n - bounce)
        cases.append((a + c, b + d))
    return min(x for x, _ in cases), max(x for _, x in cases)


def verify(path):
    lines = [s.split() for s in path.read_text(encoding="ascii").splitlines()]
    yaws = {int(s[1]): (int(s[3]), int(s[5])) for s in lines if s[0] == "yaw"}
    assert set(yaws) == set(range(-12597, -12590))
    assert [sum(i) for i in zip(*yaws.values())] == [258, 79]
    for marker in (["member", "1"], ["group", "38", "remote"]):
        i, = [i for i, s in enumerate(lines) if s[:len(marker)] == marker]
        assert lines[i + 1][-4:] == ["0"] * 4
        for q in range(1, 5):
            row = lines[i + 1 + q]
            assert row[0] == "quarter" and int(row[1]) == q and float(row[5]) < 100
        print("Maximum gap bound", marker, max(float(s[5]) for s in lines[i+2:i+6]))

    # The slope table and initial position are inputs to this arithmetic
    # check. It cannot validate triangle selection or the projection archive.
    bands = [{}, {}]
    expected = {}
    for s in lines:
        if s[0] == "height":
            r, floor = map(int, s[1:3])
            assert floor not in bands[r]
            bands[r][floor] = f32(float(s[3])), f32(float(s[4])), int(s[5])
        elif s[:2] == ["launch", "-1"]:
            a, b, u = map(int, s[2:5])
            y0, y1 = map(lambda v: f32(float(v)), s[5:])
        elif s[:2] == ["best", "-1"]:
            h, r, floor, t, m, start, gain, cap = map(int, s[2:])
            assert u == start and bands[r][floor][2] == gain
            expected[h, r] = cap, floor, t, m
    assert 1652 in bands[1] and 1653 in bands[1]
    assert len(expected) == 4
    # A second exclusion independent of the timing envelope. Grant both
    # entire timers, no turn and the best gain in each support class.
    for r, recorded in enumerate((300321, 300062)):
        gain = max(v[2] for v in bands[r].values())
        limit = u + gain + allowance(60, 0)
        assert limit == recorded and limit < 300500
        print("60 updates, no turn, remote", r, "upper bound", limit)
    for row in lines:
        if row[:2] == ["split", "group"]:
            assert (int(row[2]), int(row[4]), int(row[6])) in ((33, 14, 504), (35, 15, 2464))
    heights = {t: flight(t) for t in range(2, 31)}
    assert all(v[1] <= 166 for v in heights.values())
    print(len(heights)**2, "duration pairs covering", sum(t-1 for t in heights)**2, "bounce schedules")
    for h, (l, right, low, high, required) in enumerate((
        (-14322, -13298, -2358, -2266, 300500),
        (-13872, -13857, f32(-2347.32), f32(-2347.31), 301079),
    )):
        turn = max(0, distance(a, b, l, right) - 1024)
        for r, floors in enumerate(bands):
            top = -1
            check = False
            for t, (dy0, dy1) in heights.items():
                for m, (dz0, dz1) in heights.items():
                    if turn > 513 * (t + m):
                        continue
                    extra = allowance(t + m, turn)
                    for floor, (c, d, gain) in floors.items():
                        lo, hi = max(y0 + dy0, c), min(y1 + dy1, d)
                        if hi < lo or lo - 301 + dz0 > high or hi + 238 + dz1 < low:
                            continue
                        value = u + gain + extra
                        top = max(top, value)
                        if (value, floor, t, m) == expected[h, r]:
                            check = True
            assert check and top == expected[h, r][0] and top < required
            print("target", h, "remote", r, "ceiling", top, "shortfall", required-top)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_suffix(".txt"))

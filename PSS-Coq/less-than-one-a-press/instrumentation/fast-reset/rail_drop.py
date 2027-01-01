"""Independent timing and accounting checks on the recorded 1509 boxes.

The floor census, interval collision queries and resulting speed ceilings
remain inputs. This script needs neither the archive nor an emulator.
"""
import sys
from pathlib import Path
from collections import Counter
from rail_regions import allowance, distance

HERE = Path(__file__).parent


def minimum(speed, turn, target, limit):
    for n in range(2, limit + 1):
        if turn <= 513 * n and speed + allowance(n, turn) >= target:
            return n
    return limit + 1


def gates():
    rows = (HERE / "rail_remote.txt").read_text().splitlines()
    data = [r.split() for r in rows if r.startswith("height ")]
    gains = [max(int(r[-1]) for r in data if int(r[1]) == k) for k in (0, 1)]
    assert gains == [3322, 3063]
    assert allowance(60, 0) == 9181
    assert 300500 - gains[0] - allowance(60, 0) == 287997
    for lo, hi, target, expected in ((-14322, -13298, 300500, [33, 34, 52]),
                                     (-13872, -13857, 301079, [37, 39, 57])):
        k = distance(-10415, -10269, lo, hi) - 1024
        got = [minimum(292538 + g, k, target, 60) for g in gains + [250]]
        assert got == expected
        print("Target", target, "requires", got, "air updates for nearby, remote, flat")
    assert 292538 + gains[0] + allowance(31, 1859) == 300294
    # Could this middle takeoff itself equal the recorded exit? Grant
    # the full 30 initial air updates and both ground turns as before.
    for start, cap, expected in ((-10415, 292538, 299925), (-10201, 291603, 298889)):
        turn = start + 13810 - 1024
        limit = cap + gains[0] + allowance(30, turn)
        assert limit == expected < 302046
        print("Direct exit ceiling at -13810 in thousandths", limit)


def check(path, group, distinct, total, kept):
    rows = [r.split() for r in path.read_text().splitlines()]
    assert rows[-1] == ["overlaps", "0"]
    assert [int(r[2]) for r in rows if r[0] == "grade"] == [3322, 3063]
    starts = [r for r in rows if r[0] == "start"]
    assert len(starts) == 2
    for r in starts:
        assert list(map(int, r[1:8:2])) == [group, distinct, total, kept]
    assert sum(r[0] == "cell" for r in rows) == sum(int(r[11]) for r in starts)
    joined, checked, traces = {}, set(), set()
    slopes = set()
    for r in rows:
        if r[0] not in ("join", "check", "flight"):
            continue
        key = f, t, remote = tuple(map(int, r[1:4]))
        assert 1 <= f < t <= 30 and remote in (0, 1)
        if r[0] == "join":
            assert key not in joined and int(r[5]) >= int(r[6]) >= 0
            joined[key] = int(r[9]) > 0
            assert joined[key] == (int(r[8]) >= 300500) == (int(r[10]) > 0)
        elif r[0] == "check":
            assert joined[key] and key not in checked
            checked.add(key)
            a, b, speed, turn, cap, need, count, after, rest = map(int, r[4:13])
            assert turn == max(0, distance(a, b, -14322, -13298) - 512)
            assert need == minimum(speed, turn, 300500, 30)
            assert count == 0
            longest, peak = map(int, r[-2:])
            assert after + rest == longest < need <= cap <= 30
            if not longest:
                assert peak == 0
            elif turn <= 513 * longest:
                assert peak == speed + allowance(longest, turn) < 300500
        else:
            assert key in checked and key not in traces
            assert 1 <= int(r[4]) < 30 and r[8] == "steep"
            slopes.update(map(int, r[9:]))
            traces.add(key)
    assert {k for k, v in joined.items() if v} == checked == traces
    assert slopes == ({1020, 1021, 1028, 1032} if group == 33 else set())
    assert Counter(r for f, t, r in checked) == ({0: 20, 1: 4} if group == 33 else {0: 2})
    assert len(joined) == (106 if group == 33 else 66)
    print("Group", group, "joined timing classes", len(joined),
          "takeoff classes by gap", dict(Counter(r for f, t, r in checked)))


if __name__ == "__main__":
    gates()
    paths = sys.argv[1:] or [HERE / f"rail_drop{g}.txt" for g in (33, 35)]
    assert len(paths) == 2
    check(Path(paths[0]), 33, 487, 529, 504)
    check(Path(paths[1]), 35, 2276, 2464, 2464)

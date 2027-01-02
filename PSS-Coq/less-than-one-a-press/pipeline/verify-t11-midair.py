"""Check coverage of the midair calculator tables, including the vertical clock.

The transition velocities are generated here by a one-update state machine,
independently of the capped j/k loops in the C++ calculators. This does not
recheck wall geometry or turn a cuboid into a controller trajectory.
"""
from collections import Counter
import csv
from itertools import product
from pathlib import Path
import sys

DEPTHS = {0: 14, 14: 50, 50: 70, 70: 79.02}
Y = -2348.819091796875


def transitions(may_release):
    # All velocities in eighths. Holding through the bounce, releasing at
    # any one poll, or starting with A up grants the same union here.
    states = {(0, False, True)}
    seen = set()
    age = 0
    while True:
        if age >= 30:
            states -= seen
            if not states:
                return {v / 8 for v, _, _ in seen}
            seen.update(states)
        following = set()
        for v, spent, down in states:
            for held in ((True, False) if down and may_release else (down,)):
                if v > 160 and not held:
                    assert v % 4 == 0
                    w = v // 4
                else:
                    w = max(-600, v - 32)
                following.add((w, spent, held))
                if not spent and w < 0:
                    assert w % 2 == 0
                    following.add((-w // 2, True, held))
        states = following
        age += 1


def key(row):
    return float(row['vy']), int(row['n']), int(row['q']), int(row['depth'])


def vertical_window(timing):
    vy, n, q, depth = timing
    shift = 0
    for move in range(1, n + 1):
        shift += vy * (1 if move < n else q / 4)
        vy = max(-75, vy - 4)
    # The C++ inverse widens each quarter by .002. Include an extra
    # .0005 per quarter for rounding of its endpoints and CSV printing.
    slack = .0025 * (4 * (n - 1) + q)
    return Y - DEPTHS[depth] - shift - slack, Y - depth - shift + slack


def check(directory, group, velocities):
    pending = set(product(velocities, range(1, 35), range(1, 5), DEPTHS))
    counts = {}
    summary = {n: [0, 0, 0, 0, 0] for n in range(1, 35)}
    alive = eligible = 0
    with (directory / f't11-{group}.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            t = key(row)
            pending.remove(t)
            before, far, source = (int(row[k]) for k in ('before', 'far', 'source'))
            assert (source > 0) <= (far > 0) <= (before > 0), row
            tracker = summary[t[1]]
            for i, delta in enumerate((1, before > 0, far > 0, source > 0, source)):
                tracker[i] += delta
            alive += before > 0
            eligible += far > 0
            if source:
                assert row['floors'] == '1653', row
                counts[t] = source
    assert not pending, sorted(pending)[:8]
    reference = Path(__file__).resolve().parents[1] / 'instrumentation' / 'fast-reset'
    with (reference / f't11-{group}.txt').open() as stream:
        for line in stream:
            if line.split(',')[0].isdigit():
                n, *ref = map(int, line.split(','))
                assert summary.pop(n) == ref, (group, n, ref)
    assert not summary
    checked = Counter()
    with (directory / f't11-{group}-boxes.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            t = key(row)
            assert int(row['box']) == checked[t], row
            checked[t] += 1
            lo, hi = vertical_window(t)
            assert lo <= float(row['ylo']) <= float(row['yhi']) <= hi, (row, lo, hi)
    assert counts == checked
    print(group, len(velocities), 'velocities,', 34 * 16 * len(velocities), 'cases,',
          alive, 'before gate,', eligible, 'after gate,', len(counts), 'retained,',
          sum(counts.values()), 'boxes')
    return counts


def main(directory):
    held = transitions(False)
    either = transitions(True)
    assert held < either and (len(held), len(either)) == (61, 198)
    groups = check(directory, 'midair', held)
    groups.update(check(directory, 'release', either - held))
    results = Counter()
    deepest = set()
    with (directory / 't11-precursor.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            t = key(row)
            assert 0 < int(row['boxes']) <= groups.pop(t), row
            last = int(row['empty_after'])
            assert 0 <= last <= 9, row
            results[last] += 1
            if last == 6:
                deepest.add(t)
    assert not groups
    assert max(results) == 6 and len(deepest) == 17
    assert all(vy > 0 and 12 <= n <= 16 for vy, n, _, _ in deepest)
    print('All retained cases checked, empty after preceding movements', sorted(results.items()))
    print('Speeds in final 17 cases', sorted({row[0] for row in deepest}))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so coverage checks are active')
    main(Path(sys.argv[1]))

"""Check the archived partition and summarize live two-bounce covers.

The C++ search merges touchdown quarters in its CSV. Count (t,f,n,floor)
keys here, not (f,n,q) schedules or controller histories.
"""
import csv
import math
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path


def partitions(path):
    rows = [list(map(int, line.split())) for line in Path(path).read_text().splitlines()
            if re.fullmatch(r'-\d+(?: -?\d+){7}', line)]
    assert len(rows) == 12 and sum(r[1] for r in rows) == 105170
    data = Path(__file__).with_name('rail1033_chain.cpp').read_text(encoding='utf-8')
    for _, _, a, b, c, d, e, f in rows:
        assert '{{%d,%d},{%d,%d},{%d,%d}}' % (a, b, c, d, e, f) in data
    print("Checked 12 release hulls covering 105170 archived projections")


def summarize(path, far):
    counts = defaultdict(Counter)
    shortest = {}
    seen = set()
    with open(path, newline='') as src:
        reader = csv.DictReader(src)
        assert reader.fieldnames[-1] == 'speed_max'
        for row in reader:
            name = row['target']
            assert name in ('Measured band', 'Full rail')
            t, f, n, floor = [int(row[k]) for k in ('t', 'f', 'n', 'floor')]
            assert 2 <= t <= 30 and f > 0 and n > 0 and f+n <= 30
            key = (name, t, f, n, floor)
            assert key not in seen
            seen.add(key)
            for prefix in ('x', 'y', 'z', 'speed_', 'yaw_'):
                lo, hi = [float(row[prefix+s]) for s in ('min', 'max')]
                assert math.isfinite(lo) and math.isfinite(hi) and lo <= hi, row
            counts[name][floor] += 1
            item = (t+f+n, t, f, n, floor)
            if name not in shortest or item < shortest[name][0]:
                shortest[name] = (item, row)
    if far:
        assert not seen
        print("No far matches")
        return
    for name in ('Measured band', 'Full rail'):
        n = counts[name]
        print(name, 'rows', sum(n.values()), 'floors', len(n))
        print(' '.join('%d=%d' % (i, n[i]) for i in sorted(n)))
        if n:
            print('Shortest by total air time, then t, f, n, floor')
            print(','.join(shortest[name][1].values()))


if __name__ == '__main__':
    partitions(sys.argv[1])
    summarize(sys.argv[2], True)
    summarize(sys.argv[3], False)

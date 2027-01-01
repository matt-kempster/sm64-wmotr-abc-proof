"""Check timing arithmetic and join the 1516 result to the earlier 1033 search."""
from collections import Counter
from math import isqrt
from pathlib import Path
import re
import sys

from rail1033_first import check, key, rows, time


def gain(n, turn):
    # Integer ceiling of the aggregate forward component, in thousandths.
    if turn > n*513:
        return -10**6
    d = 1000001*n*n*51200**2 - 1000000*max(0, 100*turn-101*n)**2
    top, base = 9*d, 4*51200**2
    return isqrt((top-1)//base)+1-1347*n


def flight_rise():
    # Zero vertical launch speed, one renewed bounce, no intervening lift.
    # Compute the nominal maximum change before the two landing snaps.
    def rise(f, n, a, b):
        before = [-min(75,4*j) for j in range(f)]
        after = [max(-75,min(37.5,2*f)-4*j) for j in range(n)]
        return (sum(before[:-1]) + before[-1]*a/4 +
                sum(after[:-1]) + after[-1]*b/4)

    top = max(rise(f,n,a,b) for f in range(1,30) for n in range(1,31-f)
              for a in range(1,5) for b in range(1,5))
    check(top == 3)
    check(-2524 + top + 2*81 + 120*.002 < -2358)
    check(-2765 + 3*79.01 < -2524)
    print("Second flight max rise", top, "plus two snaps and rounding")


def times(report):
    flight_rise()
    rounds = {}
    later = set()
    seen = set()
    late_top = {}
    bounces = []
    renewed = {}
    for line in report.read_text(encoding="utf-8").splitlines():
        if line.startswith("L "):
            t = int(line.split()[1])
            if t>13:
                upper = float(line.split(" y[")[1].split(",")[1].split("]")[0])
                late_top[t] = max(upper,late_top.get(t,-10000))
        elif line.startswith("Course "):
            floor, t, bonus, full, tight = map(int, re.fullmatch(
                r"Course (\d+): \d+ links t = (\d+) G <= (\d+) m >= (\d+) or (\d+) .*", line
            ).groups())
            for need, end, want in [(300500, -13298, full), (301079, -13857, tight)]:
                check(want == min(m for m in range(2, 31) if
                      297616+bonus+gain(t+m, -9716-end-1024) >= need))
            group = floor, t
            check(group not in rounds)
            rounds[group] = []
            limit = 30
            check(297616+bonus+160*(t+30) < 304000)
        elif line.startswith("B2 "):
            fields = line.split()
            f = int(fields[1])
            bounces.append((f, int(fields[4][3:]), int(fields[6][3:])))
            if floor == 1516:
                check(f <= 3)
                high = float(line.split(" y[")[1].split(",")[1].split("]")[0])
                check(high < -2195.01)
                # Independent upper bound. Use Y=-2195 at every contact,
                # every quarter on arrival, and 81.3 for snap plus roundoff.
                for n in range(17-f, 31-f):
                    for q in range(1, 5):
                        vy = [max(-75, 2*f-4*i) for i in range(n)]
                        y = -2195 + sum(vy[:-1]) + q*vy[-1]/4 + 81.3
                        check(y < -2358)
        elif line.startswith("Round "):
            a, b, c = map(int, re.fullmatch(
                r"Round (\d+) -> (\d+) measured (\d+) wide fallbacks 0", line).groups())
            check(a == limit and b < a)
            check(b == max((f+n for f,n,_ in bounces if n), default=0))
            check(c == max((f+n for f,_,n in bounces if n), default=0))
            rounds[group].append((full, tight, b, c))
            bounces.clear()
            limit = b
        elif line.startswith("Late rebound "):
            fields = line.split()
            f, n = int(fields[2]), int(fields[6])
            if n:
                check(line.endswith(" floors 1170") and f not in renewed)
                renewed[f] = n
                bounds = re.findall(r"\[(-?[\d.]+),(-?[\d.]+)\]", line)
                check(len(bounds) == 3)
                for (a,b), (lo,hi) in zip(bounds, [(-1241,-533),(-2590,-2445),(-6692,-6162)]):
                    check(lo+.01 < float(a) <= float(b) < hi-.01)
        elif line.startswith("Later "):
            k = line.split()
            seen.add(int(k[1]))
            check(k[4:7] == ["via1516", "0", "floors"])
            if int(k[3]):
                later.add(int(k[1]))
    check(line == "Done wide fallbacks 0" and seen == set(range(14,31)))
    check(set(rounds) == {(1516,2), (1514,2), (1514,3), (1514,4), (1514,5)})
    for group, tests in rounds.items():
        full, tight, wide_max, narrow_max = tests[-1]
        check(wide_max < full and narrow_max < tight)
        print(group, "min air updates (wide, measured)", full, tight,
              "upper limits by pass", [p[2:] for p in tests])
    check(renewed == {3:3, 4:4, 5:6, 6:7, 7:6})
    print("Renewed bounce 1170 and maximum remaining times", sorted(renewed.items()))
    print("Later landing times", sorted(later))
    above = {t for t in later if late_top[t] >= -2765.01}
    print("Of these, high enough before the ground update", sorted(above))
    return above


def count(path, later):
    old = {key(r) for r in rows(path/"edge.csv") if int(r["local"])}
    seen = set()
    joint = {}
    for r in rows(path/"first-all.csv"):
        k = key(r)
        check(k not in seen)
        seen.add(k)
        if k in old and int(r["local"]):
            joint[k] = int(r["landing"]), int(r["selected"])
    check(len(seen) == 118967 and old <= seen)
    early = set()
    for r in rows(path/"first-verified.csv"):
        k = key(r)
        check(int(r["finish"]) == 0 and k not in early)
        early.add(k)
    check(len(early) == 87 and early <= joint.keys())
    for name, total in [("Measured band",8841), ("Full rail",20491)]:
        before = {k for k in joint.keys()-early if k[0] == name}
        check(len(before) == total)
        short = {k for k in before if k[1] <= 13}
        rest = before-short
        print(name, "before", total, "first through 13 removed", len(short),
              "left", len(rest))
        print("First saved fits removed", sorted(Counter(joint[k] for k in short).items()))
        left = {k for k in rest if k[1] in later}
        print("After requiring a possible later landing height", len(left),
              "by first duration", sorted(Counter(k[1] for k in left).items()))
        check(len(left) == (44 if name == "Measured band" else 75))
        check({k[4] for k in left} == {1502})
        print("All require floor 1502. Matches after requiring the second bounce", 0)
        first = min(map(time,left),default=None)
        print("Earliest before last check", first, "first saved fits",
              sorted(Counter(joint[k] for k in left if time(k)==first).items()))


def continuation(path):
    checked = Counter()
    east = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("After 1170 "):
            parts = line.split()
            f, j = int(parts[3]), int(parts[5])
            checked[f] += 1
            check(checked[f] == j and j <= 7)
            if j < 7 and int(parts[7]) == 0:
                checked[f] = 7
            if " x[" in line:
                east.append(float(line.split(" x[")[1].split(",")[1].split("]")[0]))
    check(checked == Counter({f:7 for f in range(3,8)}))
    check(line == "Rail contacts 0 wide fallbacks 0")
    print("Highest X at update ends or landing",max(east,default="no retained cells"))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: rail1516.py build build/rail1516.txt build/rail1170.txt")
    count(Path(sys.argv[1]), times(Path(sys.argv[2])))
    continuation(Path(sys.argv[3]))

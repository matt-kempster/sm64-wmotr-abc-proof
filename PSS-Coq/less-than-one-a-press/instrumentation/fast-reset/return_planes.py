"""Reproduce the static launch tests in ReturnHeight.v.

Run from PSS-Coq/less-than-one-a-press after generating the ordinary
t11-static/surfaces mesh. No controller state is supplied or sampled.
"""
from pathlib import Path


def mesh():
    lines = Path("build/t11-static/surfaces").read_text().splitlines()
    assert len(lines) == 1126
    for line in lines:
        fields = line.split()
        points = [tuple(map(int, fields[i:i+3])) for i in (5, 8, 11)]
        (a, _, b), (c, _, d), (e, _, f) = points
        if (d-b)*(e-a) > (c-a)*(f-b) and max(p[1] for p in points) > -4484:
            yield int(fields[0]), points


def threshold(planes):
    # Each linear inequality must hold on all three vertices of one
    # face. Return the first face(s) the joint test does not eliminate.
    survivors = []
    for face, points in mesh():
        if any(max(k*y+z for x,y,z in points) <= cap for k,cap in planes):
            continue
        survivors.append((min(y for x,y,z in points), face))
    first = min(survivors)[0]
    return first, sorted(i for h,i in survivors if h == first)


def rise(n):
    m = min(n, 27)  # generous initial vertical speed +30
    return 30*m - 2*m*(m-1) - 75*(n-m)


def kick(n):
    return n*(13-n) if n <= 44 else -1364 - 75*(n-44)


def double_height(i, j):
    b = min(75, 4*i)
    m = min(j, (b+157)//8)
    drop = 2*(i-1)*(i-2) if i <= 20 else 75*(i-1)-741
    return 158 - 2*drop + b*m - 4*m*(m-1) - 150*(j-m)


def budget(k, cap, target, ordinary, slide, bounce):
    # After each terminal cap these linear scores never increase.
    limit = 5653 - 150 + k*(target-2) - cap
    assert max(ordinary, slide, bounce) <= 75*k
    peaks = (max(k*rise(n)+ordinary*n for n in range(28)),
             max(k*kick(n)+slide*n for n in range(45)),
             max(k*double_height(i,j)//2+bounce*(i+j)
                 for i in range(1,31) for j in range(31)))
    print(k, target, "maxima", peaks, "budget", limit)
    assert max(peaks) <= limit


def direct_time():
    # The 72 comes from a supporting line above the entire height
    # curve, with a loss of 36 ordinary Y units per extra update.
    grid = [(i+j, double_height(i,j)) for i in range(1,31) for j in range(31)]
    ceiling = max(h+72*n for n,h in grid)
    assert ceiling == 1734
    for side, y, z in (("east", -3940, -2620), ("west", -3906, -2678)):
        for target in (-4325, -4435):
            n = (ceiling - 2*(target-y-2)) // 72
            assert n == max(k for k,h in grid if 2*(target-y-2) <= h)
            print(side, "to", target, "updates at most", n,
                  "required mean Z greater than", (5653-z)/n,
                  "distance under 192 test", 150+192*n)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    slow = [(4, -14836), (2, -6700)]
    fast = [(8, -32873)]
    for planes in (slow, fast):
        altitude, ids = threshold(planes)
        print("first unexcluded whole faces", ids, "Y", altitude, "gain", altitude+4587)
        assert altitude == (-2027 if planes == slow else -3788)
    for k, cap in slow:
        budget(k, cap, -4435, 150, 135, 110)
    budget(8, -32873, -4325, 234, 242, 192)
    budget(8, -32873, -4435, 173, 199, 158)
    direct_time()

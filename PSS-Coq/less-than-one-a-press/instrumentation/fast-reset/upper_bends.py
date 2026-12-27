"""Controller tests for upper wall pairs 840/852 and 828/829, JP PSS."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_arch import A, B, E, UP, advance, air_sticks, alternatives, check_a, compact


def step(g, s, pad, held):
    p = advance(g, s, pad, held)
    assert p and not set(p["events"]).intersection(("box", "child", "pickup"))
    check_a(g, held)
    return p


def report(label, held, n, p):
    print(label, held, n, compact(p), "input", hex(p["input"]), flush=True)


def transfer(g, s, held, pads, first, last, a, b):
    # Change fifteen raw inputs in Kieran's opening. Test both walls on
    # the same path. Count a same-poll hit separately from successive hits.
    checkpoint = g.save_state()
    cases = list(air_sticks())
    assert len(cases) == 65 and all(not pad[0] for pad in cases)
    seen = Counter()
    same = 0
    for pad in cases:
        for duration in (5, 10, 15, 20, 28):
            g.load_state(checkpoint)
            touched = set()
            for n in range(first, last + 1):
                p = step(g, s, pad if n < first + duration else pads[n], held)
                walls = set(p["pushes"]).intersection((a, b))
                same += len(walls) == 2
                touched.update(walls)
            seen[tuple(sorted(touched))] += 1
    print("stick tests", first, held, seen, "same poll", same, flush=True)
    assert sum(seen.values()) == 325 and seen[tuple(sorted((a, b)))] == 21 and same == 0

    g.load_state(checkpoint)
    route = {n: ((0, -67, -100) if n < first + 15 else pads[n])
             for n in range(first, last + 1)}
    hits = []
    choices = Counter()
    for n, pad in route.items():
        if n >= last - 10:
            cp = g.save_state()
            for _, _, seq in alternatives(pad):
                g.load_state(cp)
                for k in range(6):
                    p = step(g, s, seq[k] if k < len(seq) else (UP, 0, 0), held)
                    choices[p["action"], bool(p["input"] & 8)] += 1
            g.load_state(cp)
        p = step(g, s, pad, held)
        if set(p["pushes"]).intersection((a, b)):
            report("contact", held, n, p)
            hits.append((n, p["floor"], p["pushes"]))
    expected = ([(200, 855, [840]*3), (201, 851, [852])] if first == 176 else
                [(264, 830, [832, 829, 829, 829]), (265, 826, [829]), (266, 826, [828])])
    assert hits == expected
    print("30 schedules x 11 starts x 6 polls", first, held, choices, flush=True)
    assert choices == {("dive slide", True): 1980}


def release(g, s, held, n, counts, best):
    cp = g.save_state()
    for _, u, v in air_sticks():
        g.load_state(cp)
        walls = set()
        for i in range(13):
            p = step(g, s, (B if i == 0 else 0, u, v), held)
            if not i:
                assert p["action"] == "butt slide"
            hit = {840, 852}.intersection(p["pushes"])
            walls.update(hit)
            for w in hit:
                if w not in best or best[w][0] < p["speed"]:
                    best[w] = (p["speed"], n, u, v, n+i, compact(p))
            assert p["action"] != "braking"
        counts[tuple(sorted(walls))] += 1
    g.load_state(cp)


def braking(g, s, held):
    # Walk west. Turn before the slope, then press and hold C-up.
    for _ in range(34, 118):
        step(g, s, (0, 0, 127), held)
    checkpoint = g.save_state()
    near = [None, None]
    ends = Counter()
    reached = Counter()
    for length in range(1, 8):
        for x in sorted(set(range(-127, -10, 3)).union(range(-72, -59))):
            g.load_state(checkpoint)
            for n in range(118, 125):
                step(g, s, (0, x if n >= 125 - length else 0, 127), held)
            floors = set()
            for n in range(125, 300):
                p = step(g, s, (UP, 0, 0), held)
                if p["action"] != "braking":
                    ends[p["action"]] += 1
                    break
                floors.add(p["floor"])
                assert not set(p["pushes"]).intersection((840, 852, 828, 829))
                for i, (tx, tz) in enumerate(((-5097, -4685), (-5233, 1164))):
                    d = hypot(tx - p["x"], tz - p["z"])
                    if near[i] is None or d < near[i][0]:
                        near[i] = (d, length, x, n, compact(p))
            else:
                raise AssertionError("braking did not end in the test window")
            reached.update(floors.intersection((855, 851, 830, 826)))
    print("braking", held, sum(ends.values()), ends, reached, near, flush=True)
    assert ends == {"backward ground kb": 336} and reached == {855: 202, 851: 200}
    assert 61.669 < near[0][0] < 61.670
    counts, best = Counter(), {}
    for x in (-67, -70):
        g.load_state(checkpoint)
        for n in range(118, 300):
            if x == -67 and 240 <= n <= 252:
                release(g, s, held, n, counts, best)
            pad = (0, x if n >= 121 else 0, 127) if n < 125 else (UP, 0, 0)
            p = step(g, s, pad, held)
            if n in (124, 125, 251) or n >= 125 and p["action"] != "braking":
                report("walk " + str(x), held, n, p)
            if n >= 125 and p["action"] != "braking":
                break
    assert sum(counts.values()) == 845 and set(best) == {840, 852}
    print("B releases", held, counts, best, flush=True)


def compare(movie, held):
    g = E["STAGE"]["enter_slide"](held)
    s = {g.address(f"sSurfacePool[{i}]"): 683+i+sum(i >= c for c in (968,970,972,974,1094))
         for i in range(1126)}
    pads = {n: (b & ~A, x, y) for n, (b, x, y) in
            E["inputs"](E["pads"](movie)[:270], held)}
    assert min(pads) == (34 if held else 35)
    start = g.save_state()
    for n in range(min(pads), 246):
        if n == 176:
            before = g.save_state()
            transfer(g, s, held, pads, 176, 203, 840, 852)
            g.load_state(before)
        step(g, s, pads[n], held)
    transfer(g, s, held, pads, 246, 269, 828, 829)
    g.load_state(start)
    braking(g, s, held)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    movie = parser.parse_args().movie
    for held in (True, False):
        compare(movie, held)

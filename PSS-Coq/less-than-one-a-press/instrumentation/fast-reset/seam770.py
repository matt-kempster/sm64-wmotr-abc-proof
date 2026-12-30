"""Branch only on controller input along the two JP post-box climbs."""
from collections import Counter
from itertools import product
from pathlib import Path
import argparse
import csv
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from rail783 import stomach, observation, pads, tick, _driver, row, write, HERE

BUTTONS = (0, 8, 0x2000, 0x2008, 0x4000, 0x4008, 0x6000, 0x6008)
STICKS = ((0, 0), (7, 0), (8, 0), (70, 0), (-70, 0), (0, 70), (0, -70),
          (100, 100), (-100, 100), (100, -100), (-100, -100), (-50, 109))


def check(g, s, action):
    a, f, w, p, v, h, *_ = observation(g, s)
    assert a == action and p[1] == h and v[1] == 0, (a, f, w, p, v, h)
    assert g.read('gMarioState.input') & 8
    return f, w


def compare(g, s, start, pad, reference):
    for hold, b in product((True, False), BUTTONS):
        if hold and b == pad[0]:
            continue
        g.load_state(start)
        tick(g, (b, *pad[1:]), hold)
        assert observation(g, s) == reference


def sequence(g, s, start, action):
    # Release the buttons between taps. Test A held, released at the
    # first tap or released at the second. Never re-press it.
    trials = 0
    for release, (x, y), b in product((0, 2, 4), STICKS, BUTTONS):
        g.load_state(start)
        for i, btn in enumerate((b, 0, 0x6008 ^ b, 0)):
            tick(g, (btn, x, y), i < release)
            check(g, s, action)
        trials += 1
    return trials


def extended(g, s, controls, seam, action):
    # Hold or repeatedly tap across the entire possible departure
    # distance for a +30 ordinary arc to the first target cell.
    start = g.save_state()
    z = g.read('gMarioState.pos[2]')
    assert z > -1314
    outcomes = Counter()
    for release, pattern, b in product((0, 1, 2), ('hold', 'tap'), BUTTONS):
        g.load_state(start)
        release_at = (seam-176, seam-1, seam+21)[release]
        for n in range(seam-176, seam+21):
            btn = b if pattern == 'hold' or (n-seam) % 2 == 0 else 0
            tick(g, (btn, *controls[n][1:]), n < release_at)
            check(g, s, action)
        outcomes[observation(g, s)[3]] += 1
    g.load_state(start)
    print('extended', seam-177, z, outcomes, flush=True)


def reversal(g, s, start, action):
    # Two steering inputs from the hypothetical airborne crossing.
    # This replay branches from the ground, with no action or lift supplied.
    outcomes = Counter()
    for release, b, c in product((0, 1, 2), BUTTONS, BUTTONS):
        g.load_state(start)
        for i, (buttons, stick) in enumerate(((b, -70), (c, 70))):
            tick(g, (buttons, stick, 0), i < release)
            f, w = check(g, s, action)
            if release == 2 and b == c == 0:
                assert g.read('gMarioState.intendedMag') == 32
                rel = (g.read('gMarioState.intendedYaw')-16099+32768) % 65536-32768
                print('reversal', i+1, rel, f, w, tuple(g.read('gMarioState.pos')))
                assert rel == (16384, -16496)[i]
        outcomes[f, w] += 1
    print('reversal outcomes', outcomes, flush=True)


def sweep(g, s, start, action):
    counts = Counter()
    for x, y in product(range(-128, 128), repeat=2):
        g.load_state(start)
        tick(g, (0, x, y), True)
        counts[check(g, s, action)] += 1
    return counts


def replay(movie, belly, args):
    g, s = _driver()['S']['start'](movie, True)
    controls = stomach() if belly else pads()
    seam = 6385 if belly else 6380
    first = 4459 if belly else 4458
    label = 'stomach slide' if belly else 'butt slide'
    count = multi = 0
    trail = []
    for n in range(3585, seam + 22):
        pad = controls[n]
        if args.extended and n == seam-176:
            extended(g, s, controls, seam, g.read('gMarioState.action'))
        buttons = args.buttons and first <= n < seam
        block = args.sequence and seam-30 <= n <= seam+16
        grid = args.grid and seam-1 <= n <= seam
        reverse = args.reversal and n == seam
        if buttons or block or grid or reverse:
            base = g.save_state()
            tick(g, pad, True)
            expected = observation(g, s)
            if buttons:
                compare(g, s, base, pad, expected)
                count += 15
            if block:
                multi += sequence(g, s, base, expected[0])
            if grid:
                print(label, n, sweep(g, s, base, expected[0]), flush=True)
            if reverse:
                reversal(g, s, base, expected[0])
            g.load_state(base)
        tick(g, pad, True)
        if n < 4245:
            continue
        r = row(g, s, n)
        if n == 4245:
            assert 'box' in r['events']
        if n >= 4356:
            assert 'child' in r['events'] and 'pickup' not in r['events']
        if n >= first:
            assert r['action'] == label
            x, z = int(r['x']), int(r['z'])
            assert -6868 <= x <= -5846 and -2610 <= z <= 4066
            if z <= -1778:
                assert x >= -5940
            t = 1000*r['y'] + 95*z + 14*min(0, z+1778)
            assert -4203035 <= t <= -4199783
            assert g.read('gMarioState.input') & 8
            assert r['y'] == g.read('gMarioState.floorHeight')
            assert g.read('gMarioState.vel[1]') == 0
            if n == seam - 1:
                assert r['floor'] == 1410 and r['wall'] == '770 770 770 770'
            if n == seam:
                assert r['floor'] == 1389 and r['wall'] == '770 784 784 784'
        if n in (4245, 4356, first-1, first) or seam-35 <= n <= seam+21:
            r.update(camera=g.read('gMarioState.area.camera.yaw'),
                     bits=g.read('gMarioState.input'), buttons=pad[0] | 0x8000,
                     stick_x=pad[1], stick_y=pad[2])
            trail.append(r)
    print(label, 'button variants', count, 'four-poll variants', multi, flush=True)
    return trail


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    for flag in ('buttons', 'sequence', 'grid', 'record', 'reversal', 'extended'):
        parser.add_argument('--'+flag, action='store_true')
    args = parser.parse_args()
    data = [r for belly in (False, True) for r in replay(args.movie, belly, args)]
    path = HERE / 'seam770_trace.csv'
    if args.record:
        write(path, data)
    with path.open(newline='') as f:
        assert list(csv.DictReader(f)) == [{k:str(v) for k,v in r.items()} for r in data]

"""Exhaust the raw JP stick on one update at a time at the 1067 bend."""
import argparse
import csv
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from uphill import _driver, tick, inputs, HERE
from uphill_bend import climb_pads, write
from pin_launch_jp import raw_table, aim


def grid(g):
    """Same 6698 state, five relative stick directions, camera updated each poll."""
    tab = raw_table(g)
    choices = [(-16384, -15800, -15500, -17000), range(13000, 17500, 500),
               range(-8000, 1, 1000), range(-13000, 1, 1800), range(-15000, 1, 2500)]
    top, count = None, 0

    def visit(k, pads):
        nonlocal top, count
        if k == len(choices):
            count += 1
            x, y, z = g.read('gMarioState.pos')
            if top is None or (y, -z) > top[:2]:
                top = y, -z, x, pads
            return
        parent = g.save_state()
        yaw = g.read('gMarioState.slideYaw')
        cam = g.read('gMarioState.area.camera.yaw')
        for relative in choices[k]:
            g.load_state(parent)
            pad = aim(tab, yaw, cam, relative)
            tick(g, pad, True)
            visit(k+1, pads + [pad])
        g.load_state(parent)

    visit(0, [])
    print('Grid size, best Y, -Z, X, pads', count, top, flush=True)
    assert count == 18144
    assert top[:3] == (-3941.066162109375, 2619.040283203125, -5873.66845703125)
    assert top[3] == [climb_pads()[n] for n in range(6699, 6704)]


def one(g, surfaces, n):
    state = g.save_state()
    lo, hi, best = float('inf'), float('-inf'), None
    hits, acts, floors = 0, set(), set()
    for x in range(-128, 128):
        for y in range(-128, 128):
            g.load_state(state)
            tick(g, (0, x, y), True)
            v = g.read('gMarioState.slideVelX')
            if n == 6700:
                # Enclosure used by bend_clearance.py for the following update.
                px, py, pz = g.read('gMarioState.pos')
                assert -5874 <= px <= -5872 and -3943 <= py <= -3940
                assert -2615 <= pz <= -2612
                assert -0.527 <= v <= 0.019
                assert -4 <= g.read('gMarioState.slideVelZ') <= -3.96
                assert 0 < g.read('gMarioState.forwardVel') < 4
                assert 49.99 < -0.9716461896896362*px - 0.23643966019153595*pz - 6274.03173828125 < 50.01
            lo = min(v, lo)
            if v > hi:
                hi, best = v, (x, y)
            hits += surfaces.get(g.read('gMarioState.wall')) == 1067
            acts.add(g.read('gMarioState.action'))
            floors.add(surfaces.get(g.read('gMarioState.floor')))
    g.load_state(state)
    assert acts == {0x00840452} and floors == {1409}
    return dict(sample=n, raw_pairs=65536, last_wall_1067=hits,
                min_slide_x=lo, max_slide_x=hi, best_x=best[0], best_y=best[1])


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie', type=Path)
    ap.add_argument('--record', action='store_true')
    ap.add_argument('--grid-only', action='store_true')
    args = ap.parse_args()
    g, surfaces = _driver()['S']['start'](args.movie, True)
    pads = inputs()
    pads.update(climb_pads())
    rows = []
    for i in range(3585, 6702):
        if args.grid_only and i == 6699:
            grid(g)
            raise SystemExit(0)
        if i in (6700, 6701):
            rows.append(one(g, surfaces, i))
            print(rows[-1], flush=True)
        tick(g, pads[i], True)
    dest = HERE / 'bend_sticks.csv'
    if args.record:
        write(dest, rows)
    with dest.open(newline='') as f:
        assert list(csv.DictReader(f)) == [{k: str(v) for k,v in r.items()} for r in rows]

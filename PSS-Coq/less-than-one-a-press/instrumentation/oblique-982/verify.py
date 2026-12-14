"""Replay a delayed return to 982 with more than 8.45 sideways speed."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
E = runpy.run_path(str(HERE.parent / 'east-charge/verify.py'))
A, AIR, LAND, SLIDE = (E[key] for key in ('A', 'AIR', 'LAND', 'SLIDE'))
HEADER = 'sample,x,y,z,vx,vy,vz,forward,face_yaw,slide_yaw,floor_height,action,floor,walls'.split(',')


def inputs(movie):
    pads = E['pads'](movie)[:3580]
    with (HERE / 'inputs.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            assert int(row['sample']) == len(pads) + 1
            pads.append((0, int(row['x']), int(row['y'])))
    assert len(pads) == 3601
    return pads


def sweep(g):
    cp = g.save_state()
    counts = {AIR: 0, SLIDE: 0}
    best = {0: None, 8.45: None}
    for x in range(-128, 128):
        for y in range(-128, 128):
            g.load_state(cp)
            E['STAGE']['advance'](g, 0, x, y)
            act = g.read('gMarioState.action')
            counts[act] += 1
            if act != AIR:
                continue
            vx = g.read('gMarioState.vel[0]')
            cand = (-g.read('gMarioState.forwardVel'), x, y, vx)
            for threshold in best:
                if (threshold == 0 or abs(vx) > threshold) and (best[threshold] is None or cand > best[threshold]):
                    best[threshold] = cand
    g.load_state(cp)
    assert counts == {AIR: 42087, SLIDE: 23449}
    assert best[0] == (399.81732177734375, 7, -70, 8.41221809387207)
    assert best[8.45] == (399.8163757324219, 8, -117, 8.748489379882812)
    print('Released A at 3587, AIR count and best releases', counts[AIR], best)


def replay(pads, held, do_sweep, stock=None):
    g = E['STAGE']['enter_slide'](held)
    surfaces = {g.address('sSurfacePool[299]'): 982, g.address('sSurfacePool[969]'): 1653}
    rows = []

    def read(k):
        return g.read('gMarioState.' + k)

    for n, q in E['inputs'](pads, held):
        E['advance'](g, held, q)
        if stock is not None:
            E['check_stock'](stock[n], n, read('action'), read('pos'), read('vel'),
                             read('forwardVel'), read('faceAngle[1]'))
        if n < 3580:
            continue
        pos, vel, act = read('pos'), read('vel'), read('action')
        floor = surfaces[read('floor')]
        pushes = [ev['surface'] + 683 for ev in g.frame_log() if ev['type'] == 'FLT_WALL_PUSH']
        assert pos[2] == -1828 and pushes and set(pushes) == {768}
        rows.append([n, *pos, *vel, read('forwardVel'), read('faceAngle[1]'),
                     read('slideYaw'), read('floorHeight'), f'{act:08x}', floor, len(pushes)])
        if n == 3585:
            assert act == AIR and floor == 982 and pos[1] > read('floorHeight')
            assert vel[1] == -4
        elif (n < 3585 and n % 2 == 1) or (n > 3585 and n % 2 == 0):
            assert act == LAND and floor == 982
        else:
            assert act == AIR and floor == 1653
        if n == 3586:
            assert vel == [8.454833030700684, -8., 398.6067810058594]
            assert (read('slideVelX'), read('slideVelZ')) == (vel[0], vel[2])
            cp = g.save_state()
            if not held and do_sweep:
                sweep(g)
            E['advance'](g, held, (A if held else 0, 8, -117))
            assert read('action') == AIR and read('forwardVel') == -399.8163757324219
            assert read('vel[0]') == 8.748489379882812
            g.load_state(cp)
        if n == 3587:
            assert read('forwardVel') == -399.81732177734375
        if n == 3601:
            assert read('forwardVel') == -401.0418701171875
    print('Inherited A' if held else 'Released A', rows[6], rows[7], rows[-1])
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--all-sticks', action='store_true')
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--stock', type=Path)
    args = parser.parse_args()
    pads = inputs(args.movie)
    stock = None
    if args.stock:
        with args.stock.open(newline='') as f:
            stock = list(csv.DictReader(f))
        assert len(stock) == len(pads) + 1
    rows = replay(pads, False, args.all_sticks, stock)
    if stock:
        print("US comparisons", len(stock) - 35)
    assert rows == replay(pads, True, False)
    obs = HERE / 'observations.csv'
    if args.write:
        with obs.open('w', newline='') as stream:
            csv.writer(stream, lineterminator='\n').writerows([HEADER] + rows)
    with obs.open(newline='') as stream:
        assert list(csv.reader(stream)) == [HEADER] + [list(map(str, row)) for row in rows]

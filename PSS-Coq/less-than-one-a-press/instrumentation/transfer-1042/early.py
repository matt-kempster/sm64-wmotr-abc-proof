"""Vary the C-up stick on 3626. Replay one representative of each recorded state."""
import argparse
import csv
from collections import Counter
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE / 'verify.py'))
NEAR, E, A, ALT = [V[k] for k in ('NEAR', 'E', 'A', 'ALT')]


def search(movie):
    g = E['STAGE']['enter_slide'](True)

    def rd(field):
        return g.read('gMarioState.'+field)

    def tick(q=(0, 0, 0)):
        b, x, y = q
        assert not b & A
        E['advance'](g, True, (b | A, x, y))

    def motion():
        return (rd('action'), rd('forwardVel'), rd('faceAngle[1]'), *rd('pos'),
                *rd('vel'), rd('floor'), rd('slideYaw'), rd('area.camera.yaw'),
                rd('actionState'), rd('actionTimer'), g.read('gCameraMovementFlags'))

    for _, q in E['inputs'](E['pads'](movie)[:3584], True):
        E['advance'](g, True, q)
    assert rd('forwardVel') == E['PEAK']
    for q in NEAR[:41]:
        tick(q)
    start = g.save_state()
    choices = {}
    for x in range(-128, 128):
        for y in range(-128, 128):
            g.load_state(start)
            tick((8, x, y))
            choices.setdefault(motion(), (x, y))
    print('Unique sampled motion keys on 3626', len(choices), flush=True)
    reps = {}
    for x, y in choices.values():
        g.load_state(start)
        tick((8, x, y))
        tick(NEAR[-1])
        if rd('action') == ALT['DECEL']:
            reps.setdefault(motion(), (x, y))
    print('Deceleration keys on 3627', len(reps), flush=True)
    rows = []
    pairs = []
    for i, (x, y) in enumerate(reps.values()):
        if i % 500 == 0:
            print(i, 'keys tested,', len(rows), '1042 reflections', flush=True)
        g.load_state(start)
        tick((8, x, y))
        tick(NEAR[-1])
        path = None
        for n in range(3628, 3721):
            v = rd('forwardVel')
            tick()
            if rd('action') != ALT['DECEL']:
                if ALT['ENTRY']['pair'](g):
                    pairs.append((x, y, n))
                break
            if v*rd('forwardVel') >= 0:
                continue
            touches = V['V']['walls'](g)
            if not touches:
                continue
            w = touches[-1]
            if w == 1042:
                path = [x, y, n, rd('forwardVel'), rd('faceAngle[1]'), [], '', '', '']
                rows.append(path)
            elif path is not None:
                path[5].append(w)
                if w in (1189, 1190):
                    path[6:] = [n, rd('forwardVel'), rd('faceAngle[1]')]
                    path = None
    print('Paired departures', pairs)
    assert (len(choices), len(reps), len(rows), pairs) == (766, 454, 59, [])
    for row in rows:
        row[5] = ' '.join(map(str, row[5]))
    print('After 1042', Counter(row[5] for row in rows), flush=True)
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    rows = search(args.movie)
    out = HERE / 'turns.csv'
    header = 'x,y,sample1042,speed1042,yaw1042,following_reflections,sample1189_or_1190,speed,yaw'.split(',')
    if args.write:
        with out.open('w', newline='') as fp:
            csv.writer(fp, lineterminator='\n').writerows([header]+rows)
    assert ALT['ENTRY']['read_rows'](out) == [dict(zip(header, map(str, row))) for row in rows]

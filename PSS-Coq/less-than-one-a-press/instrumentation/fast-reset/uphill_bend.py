"""Replay the wall climb, export the JP overlay data and check the bend."""
import argparse
import csv
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from uphill import HERE, inputs, tick, _driver, row


def climb_pads():
    pads = {}
    for name, start, end in [('uphill_butt.csv', 4411, 6407),
                             ('uphill_bend.csv', 6408, 6733)]:
        next_sample = start
        with (HERE / name).open(newline='') as f:
            for record in csv.DictReader(f):
                a, b, buttons, x, y = map(int, record.values())
                if a > end:
                    break
                assert a == next_sample and a <= b
                assert -128 <= x <= 127 and -128 <= y <= 127
                for n in range(a, min(end, b) + 1):
                    assert buttons == (0x4000 if n == 4447 else 0)
                    pads[n] = buttons, x, y
                next_sample = b + 1
        assert end in pads
    return pads


def replay(movie):
    game, surfaces = _driver()['S']['start'](movie, True)
    pads = {i: pad for i, pad in inputs().items() if i <= 4410}
    pads.update(climb_pads())
    rows = {}
    for i in range(3585, 6734):
        pad = pads[i]
        tick(game, pad, True)
        p = row(game, surfaces, i)
        p['buttons'], p['stick_x'], p['stick_y'] = pad
        p['buttons'] |= 0x8000
        p['act'] = '%08x' % game.read('gMarioState.action')
        if i >= 4356:
            assert 'child' in p['events'] and 'pickup' not in p['events']
        if 4458 <= i <= 6703:
            assert p['action'] == 'butt slide' and p['z'] < rows[i-1]['z']
        if 6550 <= i <= 6698:
            assert (p['floor'], p['yaw'], p['slideYaw']) == (1409, 16099, 32483)
            assert p['slideZ'] < -3.99 and p['wall'].split()[-1] in ('783','784')
        rows[i] = p
    assert next(i for i,r in rows.items() if 'box' in r['events']) == 4245
    assert rows[4447]['action'] == 'jump kick'
    assert rows[6408]['yaw'] == 15587
    assert rows[6699]['wall'] == '783 783 783 1067'
    assert rows[6700]['wall'] == '1067 1067 1067 1067'
    assert (rows[6700]['slideX'], rows[6700]['slideZ']) == (0, -4)
    assert max(range(4457, 6734), key=lambda n: rows[n]['y']) == 6703
    assert rows[6703]['z'] < -2619 and rows[6733]['z'] > -2300
    return rows


def write(dest, rows):
    with dest.open('w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator='\n')
        w.writeheader()
        w.writerows(rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--all-rows', type=Path)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    rows = replay(args.movie)
    if args.all_rows:
        write(args.all_rows, list(rows.values()))
    selected = [r for n,r in rows.items() if n in
                (4238,4245,4356,4447,4457,4458,6407,6408,6409,6549,6550,6551,6599,6733)
                or 6698 <= n <= 6704 or
                (n >= 4458 and (r['floor'] != rows[n-1]['floor'] or
                 (n >= 6551 and '783' in r['wall'] and '783' not in rows[n-1]['wall'])))]
    dest = HERE / 'uphill_bend_trace.csv'
    if args.record:
        write(dest, selected)
    with dest.open(newline='') as f:
        assert list(csv.DictReader(f)) == [{k: str(v) for k,v in r.items()} for r in selected]
    print('Peak', rows[6703])
    print('Uphill updates', 6703-4457, 'rise', rows[6703]['y']-rows[4457]['y'])

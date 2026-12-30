"""JP wall climb: keep the second 1067 push, postpone reflection one update."""
import argparse
import csv
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from uphill import HERE, _driver, tick, row, inputs
from uphill_bend import climb_pads, write


def pads():
    p = inputs()
    p.update(climb_pads())
    # Start the lighter stick 14 polls earlier to place the new first
    # contact on quarter four. Start increasing facing at 6683.
    p.update(dict.fromkeys(range(6585, 6683), (0, 17, 66)))
    turn = [(39,76),(43,82),(41,75),(38,67),(38,65),(42,70),(46,75),(65,104),
            (50,77),(49,73),(79,116),(47,66),(54,74),(60,80),(85,111),(51,64)]
    corner = [(23,78),(24,97),(-126,-106),(-52,127),(-65,126),(-102,126)]
    for n, (x,y) in enumerate(turn + corner, 6683):
        p[n] = (0, x, y)
    p.update(dict.fromkeys(range(6705,6734), (0,0,0)))
    return p


def check(movie):
    g, surfaces = _driver()['S']['start'](movie, True)
    rows = {}
    for n, pad in pads().items():
        tick(g, pad, True)
        r = row(g, surfaces, n)
        r['buttons'], r['stick_x'], r['stick_y'] = pad
        r['buttons'] |= 0x8000
        r['act'] = '%08x' % g.read('gMarioState.action')
        r['lastWall'] = surfaces.get(g.read('gMarioState.wall')) or 0
        rows[n] = r
        if n >= 4356:
            assert 'child' in r['events'] and 'pickup' not in r['events']
        if 4458 <= n <= 6704:
            assert r['action']=='butt slide' and r['z'] < rows[n-1]['z']
        if 6683 <= n <= 6698:
            assert r['yaw']==16099+512*(n-6682) and r['lastWall']==783
            assert r['slideX']==rows[6682]['slideX'] and r['slideZ']==rows[6682]['slideZ']
    assert next(n for n,r in rows.items() if 'box' in r['events']) == 4245
    assert rows[6699]['wall']=='783 783 783 1067'
    assert [rows[n]['yaw'] for n in range(6699,6702)]==[24803,25315,24803]
    assert all(rows[n]['lastWall']==1067 for n in range(6699,6702))
    assert all(rows[n]['wall']=='1067 1067 1067 1067' for n in (6700,6701))
    assert 1.65 < rows[6700]['slideX'] < 1.66
    assert rows[6701]['slideZ'] < -3.83
    assert max(range(4457,6734), key=lambda n: rows[n]['y']) == 6704
    assert [n for n in range(4457,6734) if rows[n]['floor']==1412]==[6704]
    assert rows[6704]['z'] < -2620 and rows[6705]['slideZ'] > 0
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--all-rows',type=Path)
    parser.add_argument('--record',action='store_true')
    args = parser.parse_args()
    rows = check(args.movie)
    if args.all_rows:
        write(args.all_rows,list(rows.values()))
    selected = [r for n,r in rows.items() if n in (4245,4356,4457,6550,6584,6585,6682,6733)
                or 6683<=n<=6706]
    file = HERE/'glance1067.csv'
    if args.record:
        write(file,selected)
    with file.open(newline='') as f:
        assert list(csv.DictReader(f))==[{k:str(v) for k,v in r.items()} for r in selected]
    print('Peak',rows[6704])
    print('Rise',rows[6704]['y']-rows[4457]['y'])

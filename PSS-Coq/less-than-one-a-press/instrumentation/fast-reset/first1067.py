"""PSS JP. Vary the input of the first 1067 hit and the previous poll."""
from pathlib import Path
import argparse
import csv
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from uphill import HERE, tick, observe, _driver, inputs
from uphill_bend import climb_pads, write


def at_seam(g, surfaces, n):
    checkpoint = g.save_state()
    groups = {}
    vectors = {}
    for x in range(-128, 128):
        for y in range(-128, 128):
            g.load_state(checkpoint)
            tick(g, (0, x, y), True)
            r = observe(g, surfaces)
            assert r['floor'] == 1409 and r['action'] == 'butt slide'
            assert 'child' in r['events'] and 'pickup' not in r['events']
            last = r['wall'] or 0
            hits = tuple(r['pushes'])
            key = last, hits
            vx, vz = [g.read('gMarioState.slideVel'+k) for k in 'XZ']
            d = groups.setdefault(key, dict(sample=n, final=last, contacts=' '.join(map(str,hits)),
                                            pairs=0, min_x=float('inf'), max_x=-float('inf'),
                                            min_z=float('inf'), max_z=-float('inf'),
                                            stick_x=0, stick_y=0, count=0))
            d['pairs'] += 1
            if vx > d['max_x']:
                d.update(max_x=vx, stick_x=x, stick_y=y)
            d.update(min_x=min(d['min_x'],vx), min_z=min(d['min_z'],vz), max_z=max(d['max_z'],vz))
            vectors.setdefault(key,set()).add((vx,vz))
    g.load_state(checkpoint)
    for key in sorted(groups):
        groups[key]['count'] = len(vectors[key])
        print(groups[key], flush=True)
        yield groups[key]


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie', type=Path)
    ap.add_argument('--record', action='store_true')
    args = ap.parse_args()
    g, surfaces = _driver()['S']['start'](args.movie, True)
    observe(g, surfaces)  # identify the box before the rollout
    pads = inputs()
    pads.update(climb_pads())
    rows = []
    for i in range(3585, 6700):
        if i >= 6698:
            rows.extend(at_seam(g, surfaces, i))
        tick(g, pads[i], True)
    dest = HERE / 'first1067.csv'
    if args.record:
        write(dest, rows)
    with dest.open(newline='') as f:
        assert list(csv.DictReader(f)) == [{k:str(v) for k,v in r.items()} for r in rows]

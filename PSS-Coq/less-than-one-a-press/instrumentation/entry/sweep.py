"""Check all unbuttoned final sticks at seven fixed backward landings in Wafel JP."""
import argparse
import csv
from itertools import product
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
PROBE = runpy.run_path(str(HERE / 'probe.py'))
SPOTS = PROBE['SPOTS']
ADVANCE = PROBE['advance']
ORDER = [4, 5, 8, 1, 0, 2, 3]
COLUMNS = ('spot floor departure_update incoming_speed raw_sticks freefalls front_freefalls '
           'edge_departures edge_min edge_x edge_y edge_max any_min any_x any_y '
           'any_action any_max').split()


def restore(g, initial, idx):
    with (HERE / 'measurements.csv').open(newline='') as stream:
        row, = [r for r in csv.DictReader(stream)
                if int(r['spot']) == idx and float(r['forward']) == 0]
    tick = int(row['at_update'])
    assert tick % 2 and float(row['most_negative']) < 0
    pads = []
    with (HERE / 'sticks.csv').open(newline='') as stream:
        for r in csv.DictReader(stream):
            if int(r['spot']) == idx and float(r['backward_speed']) == 0:
                assert int(r['start_update']) == len(pads) + 1
                pads.extend(struct.iter_unpack('bb', bytes.fromhex(r['stick_bytes_hex'])))
    floor, y = PROBE['prepare'](g, initial, SPOTS[idx], 0.0, abs(float(row['vx'])))
    for pad in pads[:tick - 1]:
        ADVANCE(g, pad)
    assert g.read('gMarioState.action') == PROBE['LAND']
    assert g.read('gMarioState.floor') == floor
    assert g.read('gMarioState.pos')[1] == y
    return tick, y, pads[tick - 1], float(row['most_negative'])


def sweep(g, initial, idx):
    tick, y, reference, expected = restore(g, initial, idx)
    line, front, x, z, _ = SPOTS[idx]
    seed = g.save_state()
    incoming = g.read('gMarioState.forwardVel')
    total = free = hits = edge = 0
    low = edge_low = (float('inf'),)
    high = edge_high = float('-inf')
    floor_1409 = g.address('sSurfacePool[726]')
    for pad in product(range(-128, 128), repeat=2):
        g.load_state(seed)
        ADVANCE(g, pad)
        value = g.read('gMarioState.forwardVel')
        action = g.read('gMarioState.action')
        total += 1
        low = min(low, (value, *pad, f'{action:08x}'))
        high = max(high, value)
        ok = False
        if action == PROBE['AIR']:
            free += 1
            if set(PROBE['walls'](g)).intersection(front):
                hits += 1
                px, py, pz = g.read('gMarioState.pos')
                height = g.read('gMarioState.floorHeight')
                below = (g.read('gMarioState.floor') == floor_1409 if line == 981
                         else height == -8191)
                ok = (py == y and abs(px - x) < 1 and abs(pz - z) < .03
                      and height < y - 100 and below)
                if ok:
                    edge += 1
                    edge_low = min(edge_low, (value, *pad))
                    edge_high = max(edge_high, value)
        if pad == reference:
            assert ok and value == expected, (idx, pad, value, expected)
    assert total == 65536 and edge_low[0] <= expected and high < 0
    return [idx, line, tick, incoming, total, free, hits, edge, *edge_low, edge_high, *low, high]


def run(movie, spots):
    g = PROBE['BASE']['prepare'](movie)
    initial = g.save_state()
    for idx in spots:
        values = sweep(g, initial, idx)
        print(*values, flush=True)
        yield values


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--spots', type=int, nargs='+', default=ORDER, choices=ORDER)
    args = parser.parse_args()
    indices = args.spots
    assert len(indices) == len(set(indices))
    path = HERE / 'sweep.csv'
    results = sorted(run(args.movie, indices))
    if args.write:
        assert sorted(indices) == sorted(ORDER)
        with path.open('w', newline='') as stream:
            csv.writer(stream, lineterminator='\n').writerows([COLUMNS, *results])
    with path.open(newline='') as stream:
        header, *rows = csv.reader(stream)
        assert header == COLUMNS
        assert [int(r[0]) for r in rows] == sorted(ORDER)
        assert [r for r in rows if int(r[0]) in indices] == [list(map(str, r)) for r in results]
    print('Verified', len(indices) * 65536, 'unbuttoned final-stick trials.')

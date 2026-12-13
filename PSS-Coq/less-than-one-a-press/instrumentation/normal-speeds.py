"""Replay four controller-reached charging sites and the sustained positive turn.

The first 34 movie inputs correspond to the warp setup handled by enter_slide.
No PSS state is supplied. Every reported range is indexed by completed samples.
"""
import argparse
import csv
import hashlib
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
HSG = HERE.parent / 'hsg'
STAGE = runpy.run_path(str(HERE.parent / 'normal-entry/replay.py'))
AIR, LAND, DECEL = 0x0100088C, 0x04000471, 0x0400044A


def rows(name):
    with (HSG / name).open(newline='') as f:
        return list(csv.DictReader(f))


def append(pads, records):
    for row in records:
        assert int(row['sample']) == len(pads) + 1
        pads.append(tuple(int(row[k]) for k in ('buttons', 'x', 'y')))


def replay(movie):
    prefix = movie.read_bytes()[1024:1024 + 4 * 1987]
    assert hashlib.sha256(prefix).hexdigest() == 'db753f5dfd491f3aed79217f4796d24716562bc627a1047268e3d353b14b4b01'
    low = list(struct.iter_unpack('>Hbb', prefix))
    east, west = low[:513], low[:513]
    for r in rows('upper-alternatives/west-inputs.csv'):
        if r['route'] == 'triple' and r['phase'] == 'entry':
            assert int(r['raw_input_index']) == len(low)
            low.extend([tuple(int(r[k]) for k in ('buttons', 'x', 'y'))] * int(r['count']))
    append(east, rows('upper-charge/entry-inputs.csv'))
    append(east, rows('upper-charge/release-inputs.csv')[:1])
    append(east, rows('upper-alternatives/rail-inputs.csv'))
    append(west, rows('upper-alternatives/left-inputs.csv'))
    for name, pads, windows in [
        ('lower', low, [(1131, 796, 1987)]),
        ('east', east, [(1541, 586, 3211), (1541, 3224, 4657)]),
        ('west', west, [(1220, 667, 4540)]),
    ]:
        g = STAGE['enter_slide']()
        log = {}
        for i, pad in enumerate(pads[34:2037 if name == 'lower' else windows[-1][-1]], 35):
            assert pad[0] & 0x8000 == 0
            STAGE['advance'](g, *pad)
            assert g.read('gCurrLevelNum') == 27
            assert (g.read('gPlayer1Controller.buttonDown') | g.read('gPlayer1Controller.buttonPressed')) & 0x8000 == 0
            speed = g.read('gMarioState.forwardVel')
            action = g.read('gMarioState.action')
            log[i] = speed, action
            for line, first, last in windows:
                if i == first:
                    assert action == LAND and g.read('gMarioState.floor') == g.address(f'sSurfacePool[{line-683}]')
                if i in {first, last} or name == 'lower' and 2033 <= i <= 2037:
                    if i == last:
                        assert action == AIR and (speed, i) == min((log[j][0], j) for j in range(first, last + 1))
                    if name == 'lower' and 2033 <= i <= 2037:
                        assert action == DECEL
                        assert speed == (358.924560546875 - (i - 2033)) * (-1 if i == 2037 else 1)
                    yield [name, i, f'{action:08x}', speed, *g.read('gMarioState.pos'), *g.read('gMarioState.vel')]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    observed = ['route sample action forward x y z vx vy vz'.split(), *replay(args.movie)]
    path = HERE / 'normal-speeds.csv'
    if args.write:
        with path.open('w', newline='') as f:
            csv.writer(f, lineterminator='\n').writerows(observed)
    with path.open(newline='') as f:
        assert list(csv.reader(f)) == [list(map(str, r)) for r in observed]
    print('Verified four normal-entry charge windows and the four-sample positive turn.')

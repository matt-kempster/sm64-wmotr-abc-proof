"""Test all unbuttoned sticks at each of seven supplied JP −310 landings."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE.parent / 'entry/probe.py'))
SPOTS = P['SPOTS']
ORDER = [0, 1, 2, 3, 8, 4, 5]


SLIDE = 0x008C0453


def run(movie, indices, samples_only):
    game = P['BASE']['prepare'](movie)
    initial = game.save_state()
    for idx in indices:
        spot = SPOTS[idx]
        num, front, x, z, _ = spot
        floor, y = P['prepare'](game, initial, spot, 310.0, 0.0)
        state = game.save_state()
        q1, q2 = ((54, -96), (44, -101)) if idx < 4 else {
            8: ((-54, 96), (-44, 101)),
            4: ((-58, 96), (-59, 96)),
            5: ((-58, 96), (-45, 96)),
        }[idx]
        P['advance'](game, q1)
        act = game.read('gMarioState.action')
        if idx < 4:
            assert act == SLIDE
        else:
            assert act == P['AIR']
            if idx == 8:
                assert P['walls'](game) == [770, 770]
                assert game.read('gMarioState.pos')[0] == -5895
        P['advance'](game, q2)
        value = game.read('gMarioState.forwardVel')
        if idx < 4:
            assert -102 < value < -100
        elif idx == 8:
            assert game.read('gMarioState.action') == P['AIR']
        else:
            assert game.read('gMarioState.action') == P['LAND']
            assert game.read('gMarioState.floor') == floor
            assert value == {4: -310.52923583984375, 5: -310.2710876464844}[idx]
        print(idx, num, q1, q2, value, flush=True)
        if samples_only:
            continue
        counts = Counter()
        best = (0,)
        for pad in product(range(-128, 128), repeat=2):
            game.load_state(state)
            P['advance'](game, pad)
            act = game.read('gMarioState.action')
            counts[hex(act)] += 1
            if act != P['AIR']:
                continue
            px, py, pz = game.read('gMarioState.pos')
            if py == y and abs(px-x)<1 and abs(pz-z)<.03 and set(front).intersection(P['walls'](game)):
                counts['edge'] += 1
                best = min(best, (game.read('gMarioState.forwardVel'), *pad))
        print(idx, num, counts, best, flush=True)
        assert counts[hex(SLIDE)] + counts[hex(P['AIR'])] == 65536
        if idx < 4:
            assert counts[hex(SLIDE)] == 65536
        elif idx == 8:
            assert counts[hex(P['AIR'])] == 65536 and counts['edge'] == 0
        else:
            assert (counts[hex(P['AIR'])], counts['edge']) == {
                4: (33441, 9256), 5: (32805, 8579)
            }[idx]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--spots', nargs='+', type=int, choices=ORDER, default=ORDER)
    parser.add_argument('--samples-only', action='store_true')
    args = parser.parse_args()
    run(args.movie, args.spots, args.samples_only)

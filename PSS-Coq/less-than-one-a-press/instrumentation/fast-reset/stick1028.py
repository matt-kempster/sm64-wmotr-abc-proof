"""JP final stick test before three guardrail bypass takeoffs.

Each prefix first replays Kieran's opening and uses only controller inputs
inside PSS. Deduplicate the observed launch tuples before the exact test.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))

from launch1028 import line, aim, step, tick, TURN, LATE, SLIDE, FLY
from skip_pin import bounds, correction_bounds


def classify(g, floors):
    read = lambda k: g.read('gMarioState.' + k)
    counts = Counter()
    verdict = {}
    examples = {}
    root = g.save_state()
    for x in range(-128, 128):
        for y in range(-128, 128):
            g.load_state(root)
            tick(g, (0, x, y), True)
            act = read('action')
            if act != FLY:
                key = (hex(act), floors.get(read('floor')))
            elif read('vel[1]') != 0:
                key = 'vertical speed'
            else:
                launch = (*read('pos'), read('faceAngle[1]'), read('forwardVel'))
                if launch not in verdict:
                    args = [Q(a) for a in launch]
                    inside, slack = (correction_bounds if '--wide' in sys.argv else bounds)(*args)
                    verdict[launch] = ('outside range' if not inside else
                                       'open inequality' if min(slack.values()) <= 0 else
                                       'inside')
                key = verdict[launch]
            counts[key] += 1
            if key not in examples:
                examples[key] = (x,y,read('pos'),read('faceAngle[1]'),read('forwardVel'))
    assert sum(counts.values()) == 65536
    print(counts, 'different launch tuples', Counter(verdict.values()), flush=True)
    for key, item in examples.items():
        print(key, item, flush=True)


def run(movie):
    g, floors = line(movie, True)
    root = g.save_state()
    for name, plan, release in [('western', TURN, 564), ('fast', LATE['fast'], 562),
                                ('lift', LATE['lift'], 561)]:
        g.load_state(root)
        for n, off in enumerate(plan[:release-525],525):
            p = step(g, floors, aim(g, off), True)
        print(name, n, p['floor'], p['action'], p['speed'], flush=True)
        assert n == release-1 and p['act'] == SLIDE and p['floor'] in (1025,1028)
        classify(g, floors)


if __name__ == '__main__':
    run(Path(sys.argv[1]))

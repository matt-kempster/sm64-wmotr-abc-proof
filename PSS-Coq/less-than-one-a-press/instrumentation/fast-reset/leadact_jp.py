"""Action transitions on the supplied 1597 uphill approach, JP, inherited A."""
from collections import Counter
from itertools import product
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from leadforward_jp import S, OPEN, frame, FIELDS, STICKS, setup, TAKEOFF, REBOUND, BONK

MASKS = tuple(sum(v) for v in product([0, 0x4000], [0, 0x2000], [0, 8]))
ACTIONS = {
    'butt_slide': 0x00840452,
    'crouch_slide': 0x04808459,
    'walking': 0x04000440,
    'decelerating': 0x0400044A,
    'moving_punch': 0x00800457,
    'braking': 0x04000445,
    'freefall_land': 0x04000471,
    'freefall': 0x0100088C,
    'jump_kick': 0x018008AC,
    'slide_kick': 0x018008AA,
}
# Raw sticks from the same supplied slide and camera as leadforward_jp.
# First two inputs in STICKS are shared. Continue without any game edits.
FAST = ((-28,119), (16,84), (-127,25), (-128,8), (-120,-13), (-128,-8),
        (-118,10), (-123,16), (-124,22))
HIGH = ((-66,-118), (-97,127), (-128,24), (-128,0), (-12,124), (-36,126))

def state(g, p):
    return (p['action'], *(p[k] for k in FIELDS), p['vy'],
            g.read('gMarioState.actionTimer'), g.read('gMarioState.actionState'))

def poll(g, s, stick, mask=0):
    p = frame(g, s, (mask, *stick), True)
    assert p is not None
    return p

def main():
    g, s = S['start'](OPEN, True)
    root = g.save_state()
    for name, action in ACTIONS.items():
        by_action = Counter()
        same = 0
        for vy in [-75., 0., 37.5]:
            setup(g, s, root)
            g.write('gMarioState.action', action)
            g.write('gMarioState.vel[1]', vy)
            start = g.save_state()
            for mask in MASKS:
                g.load_state(start)
                p = poll(g, s, STICKS[0], mask)
                by_action[p['action']] += 1
                if state(g,p) == ('butt slide air', *TAKEOFF, 0., 0, 0):
                    same += 1
        assert same == (24 if name in ('butt_slide', 'crouch_slide') else 0)
        print(name, by_action, 'exact takeoff', same)
    setup(g,s,root)
    stops = []
    for i,stick in enumerate(STICKS):
        stops.append(g.save_state())
        p = poll(g,s,stick)
        if i == 1:
            assert state(g,p) == ('butt slide air', *REBOUND, 2., 1, 1)
        if i == 7:
            assert state(g,p) == ('backward air kb', *BONK, -22., 0, 0)
    stops.append(g.save_state())
    for i, start in enumerate(stops):
        results = Counter()
        for mask in MASKS:
            g.load_state(start)
            p = poll(g,s,STICKS[i] if i<len(STICKS) else (0,0),mask)
            results[state(g,p)] += 1
        assert len(results) == 1
        if i == 8:
            assert p['speed'] == -16.
        print('sample', i, results)
    for kind in ('butt_slide','crouch_slide'):
        for label,pads in [('fast',FAST), ('high',HIGH)]:
            setup(g,s,root)
            g.write('gMarioState.action', ACTIONS[kind])
            for stick in STICKS[:2]:
                p=poll(g,s,stick)
            assert state(g,p)==('butt slide air', *REBOUND, 2., 1, 1)
            trace = []
            for j,stick in enumerate(pads,1):
                p=poll(g,s,stick)
                trace.append(state(g,p))
                if kind=='butt_slide':
                    print(label,j,stick,trace[-1],p['pushes'])
            assert trace[0][0]=='butt slide' and trace[0][6]==1597
            assert trace[1][0]=='butt slide air' and trace[1][6:]==(1652,0.,0,0)
            if label=='fast':
                assert trace[1][1:6]==(5154.99853515625,-268.8576354980469,
                                       5274.1611328125,315.4261169433594,27037)
                assert trace[7][0]=='backward air kb' and trace[8][4]==-16.
            else:
                assert trace[1][4]==310.43853759765625
                assert trace[2]==('butt slide air',5229.41943359375,-233.0278778076172,
                                  5143.2099609375,309.0885314941406,27654,1591,2.,1,1)
                assert trace[3][0]=='butt slide' and trace[3][6]==1591
                assert trace[4][4]==306.27825927734375 and trace[5][4]==98.53756713867188
    print('Verified both relaunches with A held from both supplied ground actions.')

if __name__=='__main__':
    main()

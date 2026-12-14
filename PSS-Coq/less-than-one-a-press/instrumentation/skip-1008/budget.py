"""Conditional no-extra-travel tests to the whole 896-point approach strip.

Run with the guide's Wafel JP Python and local movie from the workspace root.
These are travel calculations on replay checkpoints, outside the Rocq proof.
They do not certify which paths are forced to cross the projected road cuts.
"""
import argparse
from fractions import Fraction as F
import math
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
ROAD = runpy.run_path(str(ROOT / 'into-1044/budget.py'))
BEND = runpy.run_path(str(ROOT / 'feed-1041/distance.py'))
R = runpy.run_path(str(ROOT / 'into-1185/verify.py'))
E, A, ENTRY = R['E'], R['A'], R['ENTRY']
TARGET = F(317.2113037109375)
# Every position has X = 1622.33544921875, Z >= -5041.17431640625.
DIRECT = (1622, -5042)
# Before seven straight final quarters at yaw -20470 with normal Y >= .97,
# X and Z must exceed these lower bounds. Allow 1 error unit per coordinate.
TAIL = (2119, -4836)
RESERVE = (7 * TARGET + 3) / 4


def length(endpoint, start=0):
    # Append the 919 crossing from feed-1041 to the nine cuts from
    # Transport1042. Truncate the final unit vector towards zero.
    cuts = ROAD['GATES'] + [(919, -5544), endpoint]
    dx, dz = endpoint[0]-919, endpoint[1]+5544
    scale = 100000
    unit = tuple(int(scale * d / math.hypot(dx, dz)) for d in (dx, dz))
    axes = ROAD['AXES'] + [(88400, 46700), unit]
    # Check all projection inequalities exactly on the chosen rational axes.
    # At fixed Z cuts, unknown X <= its listed bound. Later cuts are fixed X
    # with Z <= the listed bound except at X=-2003, where Z >= -4217.
    assert all(u*u+v*v <= scale*scale for u, v in axes)
    assert min(unit) >= 0
    assert start == 0 and axes[0][0] == 0 or start == 6 and axes[6][1] <= 0
    for i in range(start+1, len(axes)):
        j = 0 if i <= 3 else 1
        assert (1 if i == 6 else -1)*(axes[i-1][j]-axes[i][j]) >= 0
    return sum(F(u*(xx-x)+v*(zz-z), scale) for (x,z),(xx,zz),(u,v)
               in zip(cuts[start:], cuts[start+1:], axes[start:]))


def limits():
    for x,z in BEND['GATES']:
        assert BEND['section'](0,x,-3200,-2000)[1] == z
    upper = BEND['rows'](ROOT/'incoming-1189')['upper','prepared',20]
    assert int(upper['yaw']) == -20470 and F(upper['speed']) == TARGET
    assert -F(upper['vx']) / TARGET > F('.9238')
    assert -F(upper['vz']) / TARGET > F('.3826')
    assert F(1622.33544921875) + F('.9238')*F('.97')*RESERVE - 1 > TAIL[0]
    assert F(-5041.17431640625) + F('.3826')*F('.97')*RESERVE - 1 > TAIL[1]
    for endpoint, n, reserve in ((DIRECT,45,0), (TAIL,48,RESERVE)):
        need = length(endpoint)
        # Below TARGET+n, count at most n movements including the entire
        # crossing update. Later movements lose at least one magnitude unit.
        # The reserved quarters follow all crossings and use at least RESERVE.
        available = n*(TARGET+n)-F(n*(n-1),2)-reserve
        print('Mouth',endpoint,'need >= %.6f, below %.9f have < %.6f, missing > %.6f'
              % (need,TARGET+n,available,need-available))
        assert need > available


def margin(position, v, endpoint):
    # This starting update has already finished. Require the six crossings
    # in feed-1041. For the fork west of X=-2003 independently include
    # that lower Z gate and the subsequent Transport1042 cuts as above.
    x,z = position
    assert x < -465
    need = BEND['shortest'](position, endpoint)
    if x < -2003:
        need = max(need, -2003-x+float(length(endpoint,6)))
    moves = math.floor(v-float(TARGET))
    available = BEND['budget'](v,moves) - (float(RESERVE) if endpoint == TAIL else 0)
    return available-need


def check(movie):
    engine = E['STAGE']['enter_slide'](True)
    read = lambda k: engine.read('gMarioState.'+k)
    for _,pad in E['inputs'](E['pads'](movie)[:3584], True):
        E['advance'](engine, True, pad)
    assert read('forwardVel') == E['PEAK']
    cp = engine.save_state()
    early = ENTRY['controls'](ROOT/'early-east/inputs.csv',3585)
    high = ENTRY['controls'](ROOT/'bypass-1192/inputs.csv',3585)['high']
    seq = R['sequences']()
    skip = runpy.run_path(str(ROOT / 'skip-1008/verify.py'))['sequences']()
    failures = {'fork': (3652,3648), 'high': (3662,3654), 'west': (3663,3656)}
    for route, pads, end in [('side',seq['side'],3671),
                             ('bypass',early['bypass'],3671),
                             ('positive',early['positive'],3671),
                             ('close',early['close'],3662),
                             ('fork',seq['fork'],3673),
                             ('high',high,3672),
                             ('west',skip['west'],3673),
                             ('turn',skip['turn'],3671),
                             ('fast',skip['fast'],3670),
                             ('near',skip['near'],3666)]:
        engine.load_state(cp)
        rows = {}
        mouth = None
        for n in range(3585,end+1):
            b,a,c = pads[n-3585] if n-3585 < len(pads) else (0,0,0)
            assert not b & A
            E['advance'](engine,True,(b|A,a,c))
            walls = [q['surface']+683 for q in ENTRY['pushes'](engine)]
            assert 1008 not in walls, (route,n,walls)
            x,_,z = read('pos')
            v = abs(read('forwardVel'))
            if n >= 3614 and z <= 4067 and mouth is None:
                mouth = (n,v)
            if mouth:
                assert read('action') == E['DECEL']
                assert v == mouth[1] - (n-mouth[0])
            rows[n] = ((x,z),v,walls)
        assert rows[end][1] >= TARGET > rows[end][1]-1
        m = int(mouth[1]-TARGET)+1
        extra = float(length(DIRECT)) - (m*mouth[1]-m*(m-1)/2)
        print(route, 'mouth',mouth,'through',end,'direct shortfall %.6f' % extra)
        if route not in failures:
            assert extra > 0
            continue
        # Report the first failure of each budget after reaching the bend.
        # Passing a budget only means this distance test does not rule it out.
        first = failures[route]
        for endpoint, n in zip((DIRECT,TAIL), first):
            for j in range(3638 if route=='fork' else 3647,n+1):
                pt,v,w = rows[j]
                room = margin(pt,v,endpoint)
                assert (room < 0) == (j == n), (route,j,room)
                if j >= n-1:
                    print(' ',endpoint,j,pt,v,'margin %.6f' % room,w)
        if route in ('high','west'):
            pt,v,w = rows[3657]
            assert w == [1009]
            for s in sorted({v,float(TARGET)+16,float(TARGET)+17}):
                short = -margin(pt,s,TAIL)
                print('  1009', pt, s, 'seven-quarter shortfall %.6f' % short)
                assert (short > 0) == (s < TARGET+17)
            # Even an initial speed strictly below TARGET+17 permits at
            # most 16 movements and hence does not close the gap.
            assert BEND['shortest'](pt,TAIL) > BEND['budget'](float(TARGET)+17,16)-float(RESERVE)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie',type=Path)
    limits()
    check(parser.parse_args().movie)

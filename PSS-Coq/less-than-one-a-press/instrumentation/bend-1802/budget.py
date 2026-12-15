"""Conditional travel limits for the X=1802 line. This is not a Rocq theorem.

Require each specified crossing in increasing X order before the reserved
ending. Require at least one unit of magnitude lost per movement, with no
displacement beyond that movement's horizontal speed allowance. A reserved
quarter subtracts one fourth of the final speed. Other movement types, extra
travel and cutting across a gap in the projected mesh can escape these tests.
Run from the workspace root using Wafel JP Python and the private movie.
"""
import argparse
import csv
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
V = runpy.run_path(str(ROOT / 'pre-1186-890/verify.py'))
E, A = V['E'], V['A']
MESH = runpy.run_path(str(ROOT / 'into-1185/budget.py'))['read'](
    Path('build/pss-tyler/corner-study/surfaces'))
SPEED = F(324.2113037109375)
GOAL = (1802, F(-4154.47509765625))
# Ordinary unpushed binary32 predecessors. Use the smaller Z for the full
# update, granting the easier of the two candidates for travel from the bend.
LAST = (1877.7115478515625, F(-4127.64697265625))
PREV = (2104.84619140625, F(-4047.162353515625))
ENDS = [(GOAL, 0), (LAST, 1), (PREV, 4)]
RAIL_X = [-465, -285, -31, 308, 620, 919, 1184]
DECK_X = [-562, -365, -78, 300, 656, 993, 1280]


def section(x, deck):
    """Extrema in Z of the chosen static floor projections at X=x.

    Include upward triangles spanning some part of Y in [-3500,-1800].
    Deck means the main road block at source lines 1400 through 1550.
    The broader check includes the upward triangles on the rails too.
    """
    values = []
    for i, ((_,ny,_,_), vs) in MESH.items():
        if deck and not 1400 <= i <= 1550:
            continue
        if ny <= F('.01') or min(y for _,y,_ in vs) > -1800 or max(y for _,y,_ in vs) < -3500:
            continue
        for (x1,_,z1),(x2,_,z2) in zip(vs,vs[1:]+vs[:1]):
            if x == x1:
                values.append(F(z1))
            elif min(x1,x2) < x < max(x1,x2):
                values.append(z1+F((x-x1)*(z2-z1),x2-x1))
    return min(values), max(values)


RAIL = [(x,section(x,False)[1]) for x in RAIL_X]
DECK = [(x,section(x,True)[1]) for x in DECK_X]
LOW = [(-2003,section(-2003,False)[0])]
ROAD_LOW = [(x,section(x,True)[0]) for x in (-2174,-2003)]
assert [z for _,z in RAIL] == [-5061,-5388,-5634,-5717,-5702,-5544,-5235]
assert [z for _,z in DECK] == [-5096,-5453,-5725,-5819,-5798,-5614,-5272]
assert LOW == [(-2003,-4217)]
assert ROAD_LOW == [(-2174,-4024),(-2003,F(-53376,13))]


def distance(a,b):
    # Round each nonnegative term down at 1e-9.
    d2 = sum((F(x)-F(y))**2 for x,y in zip(a,b))
    return F(isqrt(int(d2*10**18)),10**9)


def slope(a,b):
    assert a[0]<b[0]
    return (F(b[1])-a[1])/(F(b[0])-a[0])


def required(start, end, low=LOW, high=RAIL):
    """Lower bound on horizontal path length through the stated gates.

    Project each leg onto the unit vector between successive retained
    corners. Their Z components increase exactly when the slopes increase.
    A free crossing Z has coefficient incoming minus outgoing: nonnegative
    at a lower gate, nonpositive at an upper gate. Discarding gates is safe.
    """
    assert start[0]<high[0][0] and high[-1][0]<end[0]
    lower = [p for p in low if start[0]<p[0]]
    best = F(0)
    for mask in range(1<<len(lower)):
        pts = [start]+[p for j,p in enumerate(lower) if mask & (1<<j)]
        n = len(pts)
        for p in high+[end]:
            while len(pts)>n and slope(pts[-2],pts[-1]) >= slope(pts[-1],p):
                pts.pop()
            pts.append(p)
        rates = list(map(slope,pts,pts[1:]))
        if any(u<v for u,v in zip(rates[:n-1],rates[1:n])):
            continue
        assert all(u<v for u,v in zip(rates[n-1:],rates[n:]))
        assert rates[-1]>=0  # The other full-step Z is slightly larger.
        best = max(best,sum(map(distance,pts,pts[1:])))
    assert best>0
    return best


def allowance(s,q):
    n = int(s-SPEED)
    return n*s-F(n*(n+1),2)-q*SPEED/4


def deficits(state, low, high):
    x,_,z,v = state
    return [required((x,z),end,low,high)-allowance(v,q) for end,q in ENDS]


def detail(state):
    x,y,z,s = state
    start = (x,z)
    cap = allowance(s,0)
    assert int(s-SPEED)==14
    old = required(start,GOAL)
    print('3652 old allowance minus lower bound %.6f' % (cap-old))
    assert 20.541 < cap-old < 20.542
    # Independent of the ending direction. Make just one of the seven
    # original crossings use the road deck. Other cuts still grant rails.
    for i,(u,v) in enumerate(RAIL):
        top = section(u,True)[1]
        gates = RAIL.copy()
        gates[i] = (u,top)
        gap = required(start,GOAL,LOW,gates)-cap
        print('One deck cut X %d Z <= %.6f short %.6f' % (u,top,gap))
        assert gap > 12
    # If all seven are granted, adding the climb instead would require
    # this much beyond a *3D* movement cap. This separate cap need not be
    # valid for wall pushes, height changes at a seam or surface snapping.
    ascent = F(-2114.735595703125)-y
    print('3D travel excess to prepared Y >= %.6f' % (distance((0,0),(old,ascent))-cap))
    # A looser quarter test with no dependence on exact floor choice:
    # yaw -19922 unpushed, Y normal [.97,1], 1 error unit per coordinate.
    g = E['STAGE']['enter_slide'](True)
    t = (-19922 & 65535)>>4
    dx,dz = [F(g.read(f'gSineTable[{j}]')) for j in (t,(t+1024)%4096)]
    assert dx<0 and dz<0
    end = tuple(c-d*F('.97')*SPEED/4-1 for c,d in zip(GOAL,(dx,dz)))
    # The last projection points to increasing X and Z, so lower bounds
    # on the coordinates suffice.
    short = required(start,end)-allowance(s,1)
    print('One final unpushed quarter .97 grade, missing %.6f' % short)
    assert short>119


# First sampled deficit for free ending, last quarter and full final update.
FAILURES = {
    'dash': {'rail':[3653,3652,3649], 'deck':[3651,3651,3646]},
    'quick': {'rail':[3653,3652,3649], 'deck':[3652,3651,3647]},
    'coast': {'rail':[3640]*3, 'deck':[3640]*3},
    'fork': {'rail':[3642,3641,3639], 'deck':[3641,3640,3638]},
    'west': {'rail':[3641]*3, 'deck':[3641]*3},
    'exact': {'rail':[3637]*3, 'deck':[3637]*3},
}


def flat_grid():
    # Projection onto +X until the first gate and then the retained
    # segments. At the first gate Z >= -4217, the incoming Z coefficient
    # is zero and the outgoing one negative. This only raises the bound.
    pre = (F(2098.158447265625), F(-3930.559814453125)-F(11,4096))
    road = required(LOW[0],pre,[],RAIL)
    assert all(x>LOW[0][0] and z<LOW[0][1] for x,z in RAIL)
    groups,total = {},0
    with Path(__file__).with_name("first.csv").open() as f:
        for r in csv.DictReader(f):
            w,k = int(r["wall"]),int(r["remaining"])
            # first.cpp prints 14 significant digits. Recover the exact
            # binary32 X from the 2^-11 lattice at these magnitudes.
            x = F(round(F(r["max_x"])*2048),2048)
            assert -8192<x<-4096 and abs(x-F(r["max_x"]))<F(1,10**9)
            assert 2<=k<=int(r["losses"])
            cap = (k-2)*(SPEED+k)-F((k-2)*(k-1),2)
            gap = LOW[0][0]-x+road-cap
            total += int(r["count"])
            groups.setdefault(w,[]).append(gap)
    assert total==11997076 and set(groups)=={1135,1136,1139}
    for w,gs in groups.items():
        print('Flat first bend',w,'minimum missing to pre-1185',float(min(gs)))
        assert min(gs)>70


def bends(g,cp):
    """Compare real bends to the western start and the intact 1185 route.

    All 18 prepared 1185 inputs share X. The smallest Z gives a valid
    lower bound on all distances since the last supporting leg points
    toward increasing Z. Discard fractional speed slack at the end only.
    """
    pre = (F(2098.158447265625), F(-3930.559814453125)-F(11,4096))
    runs = runpy.run_path(str(Path(__file__).with_name('verify.py')))['controls']()
    runs['dash'] = V['controls']()['dash']
    watch = {'via1135':3637,'via1136':3641,'via1139':3645,'tight':3637,
             'east':3659,'inner':3655,'outer':3649,'short':3659,'dash':3637}
    for name,pads in runs.items():
        g.load_state(cp)
        table = {}
        for n in range(3585,watch[name]+1):
            b,x,y = pads[n-3585] if n-3585<len(pads) else (0,0,0)
            assert not b&A
            E['advance'](g,True,(b|A,x,y))
            if n<watch[name] and (name!='dash' or n<3608):
                continue
            x,_,z = map(F,g.read('gMarioState.pos'))
            s = abs(F(g.read('gMarioState.forwardVel')))
            gaps = []
            for end,extra in [(GOAL,0),(PREV,1),(pre,2)]:
                k = int(s-SPEED-extra)
                assert k>=0
                gaps.append(required((x,z),end) - (k*s - F(k*(k+1),2)))
            table[n] = gaps
        print(name,n,'missing to 1802, one update before, pre-1185',
              [round(float(v),4) for v in gaps])
        assert gaps[2]>74
        if name=='dash':
            print('dash first pre-1185 deficit', next(i for i,v in table.items() if v[2]>0))


def trials(movie):
    g = E['STAGE']['enter_slide'](True)
    for _,pad in E['inputs'](E['pads'](movie)[:3584],True):
        E['advance'](g,True,pad)
    read = lambda field:g.read('gMarioState.'+field)
    assert read('forwardVel') == E['PEAK']
    cp = g.save_state()
    bends(g,cp)
    routes = runpy.run_path(str(ROOT/'into-1185/verify.py'))['sequences']()
    routes['west'] = runpy.run_path(str(ROOT/'skip-1008/verify.py'))['sequences']()['west']
    routes['exact'] = runpy.run_path(str(ROOT/'even-1189/verify.py'))['PADS']
    routes.update(V['controls']())
    # These are completed sample numbers. Compare only checkpoints still
    # west of every upper cut, starting at the selected first bend.
    for name,first in [('dash',3637),('quick',3637),('coast',3640),('fork',3638),
                       ('west',3641),('exact',3637)]:
        g.load_state(cp)
        pads = routes[name]
        rows = {}
        for n in range(3585,3666):
            b,x,y = pads[n-3585] if n-3585<len(pads) else (0,0,0)
            assert not b&A
            E['advance'](g,True,(b|A,x,y))
            x,y,z = map(F,read('pos'))
            s = abs(F(read('forwardVel')))
            if n>=first and x < DECK_X[0] and s>=SPEED+1:
                rows[n] = (x,y,z,s)
        print(name)
        if name=='dash':
            detail(rows[3652])
        for label,lo,hi in [('rail',LOW,RAIL), ('deck',ROAD_LOW,DECK)]:
            vals = {n:deficits(row,lo,hi) for n,row in rows.items()}
            stops = [next(n for n,gaps in vals.items() if gaps[i]>0) for i in range(3)]
            assert stops == FAILURES[name][label], (name,label,stops)
            gaps = [float(vals[n][i]) for i,n in enumerate(stops)]
            assert all(j in rows for j in range(first,max(stops)+1))
            print('  %s first deficits' % label,stops, [round(gap,4) for gap in gaps])
            if name=='dash':
                print('  %s 3652' % label, [round(float(v),6) for v in vals[3652]])
        for r in (0,45):
            # Additional assumption: at each of these nine X sections
            # stay r units inside the deck boundary *along Z*.
            low = [(a,b+r) for a,b in ROAD_LOW]
            high = [(a,b-r) for a,b in DECK]
            gap = deficits(rows[first],low,high)[2]
            if r == 45 and name in ('dash','quick'):
                assert gap > (24 if name=='dash' else 10)
            print('  %d deck inset %d, full final update missing %.6f' % (first,r,gap))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie',type=Path)
    args = parser.parse_args()
    flat_grid()
    trials(args.movie)

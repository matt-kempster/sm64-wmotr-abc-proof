"""Travel to the pre-1186 family under ordinary one-unit speed loss.

Run from the workspace root with Wafel Python and the same movie as reverse.py.
Conditional numerical checks only. Count one full movement on the mouth
crossing, then at least one unit of magnitude lost before each movement.
Through the specified endpoint require horizontal distance at most movement
speed, including any wall corrections. At a fractional endpoint allow the
elapsed fraction times that update's speed. Require the ordered Transport1042
cuts followed by 919, and for steeper endpoints X=1184 with Z<=-5235 as
well. After the bend use the six feed-1041 cuts, also the -2003 cut while
farther west, and the same 1184 cut when indicated. Extra displacement, skipped cuts or recharging
can invalidate the tests. Earlier endpoints require the indicated portions
of the reverse.py model in addition to those travel conditions.
"""
import argparse
from fractions import Fraction as F
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REV = runpy.run_path(str(HERE/'reverse.py'))
PREV = runpy.run_path(str(ROOT/'skip-1008/budget.py'))
GEO = runpy.run_path(str(ROOT/'into-1185/budget.py'))
V, P = PREV['R'], REV['PRIOR']
E, A, ENTRY = V['E'], V['A'], V['ENTRY']
BEND, ROAD = PREV['BEND'], PREV['ROAD']
T = F(REV['SPEED'])
GATE = (1184,-5235)
# X and Z lower bounds, and updates left before the pre-1186 sample.
POINT = {
    'pre': (2050,-4664,0),
    '1044': (1478,-4385,2),
    'pre44': (1619,-4269,3),  # Separate 891-point test slice in reverse.py
    'slice8': (1914,-4165,4),
    'eight': (1668,-4177,4),
    'nine': (1742,-4151,F(17,4)),
    '1185': (2223,-4064,5),
    '1048': (1499,-3700,8),
    'to1048': (1685,-3461,10),
    '890': (2224,-3335,11),
    '1050': (1504,-2968,14),
}


def verify_points():
    for x,z in BEND['GATES']:
        assert BEND['section'](0,x,-3200,-2000)[1] == z
    mesh = GEO['read'](P['dump'])
    assert GEO['top'](mesh,GATE[0]) == GATE[1]
    assert all(x >= POINT['pre'][0] and z >= POINT['pre'][1] for x,z in REV['TARGETS'])
    assert 1619.87353515625 >= POINT['pre44'][0] and -4267-3414/2048 >= POINT['pre44'][1]
    regions = REV['earlier'](REV['straight']())
    for j,k in zip((15,12,9,6,3), ('1044','1185','1048','890','1050')):
        (x,_),(z,_) = regions[j]
        a,b,n = POINT[k]
        assert x >= a and z >= b and n == 17-j

    # On the established pre-1044 slice, trace a further unpushed full
    # movement on the same heading. Independently, trace eight or nine
    # quarters before any of the candidate 1044/1049 exits. Only the
    # final update can include nonnegative corrections on this plane,
    # with sum <=400. Allow 1 coordinate error on each axis.
    dx,dz = P['dyaw'](-19922,1)
    nx,_,nz,_ = P['W'][1044][0]
    assert dx < 0 and dz < 0
    assert 1619.87353515625-dx*.97*(T+3)-1 >= POINT['slice8'][0]
    assert -4267-3414/2048-dz*.97*(T+3)-1 >= POINT['slice8'][1]
    (x,_),(z,_) = regions[15]
    for k in ('eight','nine'):
        a,b,offset = POINT[k]
        dist = .97*(2*(T+2)+1+(offset-4)*(T+4))
        assert x-dx*dist-400*max(0,nx)-1 >= a
        assert z-dz*dist-400*max(0,nz)-1 >= b

    # Two incoming movements on yaw -20452 before the 1048/1050 exit.
    # Allow one unit of coordinate error and up to 400 total correction.
    dx,dz = P['dyaw'](-20452,1)
    nx,_,nz,_ = P['W'][1048][0]
    assert dx < 0 and dz < 0
    dist = .97*(2*(T+8)+1)
    assert POINT['1048'][0]-dx*dist-400*max(0,nx)-1 >= POINT['to1048'][0]
    assert POINT['1048'][1]-dz*dist-400*max(0,nz)-1 >= POINT['to1048'][1]
    return regions[15]


def prefix(k,start=0):
    x,z,_ = POINT[k]
    gx,gz = GATE
    # For the steeper legs, append an extra cut at X=1184, Z<=-5235.
    # Its arriving unit direction has smaller Z component than the final one.
    if (z-gz)*265 >= (x-gx)*309:
        return PREV['length'](GATE,start) + ROAD['lower_distance'](x-gx,z-gz)
    return PREV['length']((x,z),start)


def mouth():
    v = F('376.808')
    for k,(_,_,offset) in POINT.items():
        goal = T+int(offset)
        reserved = (offset-int(offset))*goal
        need = prefix(k)
        # Strictly below goal+n, at most n movements including the crossing.
        n = max(n for n in range(80) if n*(goal+n)-F(n*(n-1),2)-reserved < need)
        m = int(v-goal)+1
        cap = m*(v-F(m-1,2))-reserved
        print(k,'distance >= %.5f, mouth >= %.9f, at 376.808 need - cap %.5f'
              % (need,goal+n,need-cap))


def bend(k,pt,v):
    x,z = pt
    a,b,offset = POINT[k]
    assert x < -465 and v >= T+offset
    # When attaching 1184, the last retained bend has Z derivative
    # no greater than the line from 919 to 1184 (by the hull algorithm).
    if (b+5235)*265 >= (a-1184)*309:
        need = BEND['shortest'](pt,GATE)+math.dist(GATE,(a,b))
    else:
        need = BEND['shortest'](pt,(a,b))
    if x <= -2003:
        need = max(need, -2003-x+float(prefix(k,6)))
    # For nine quarters the last quarter of the movement into the
    # eight-quarter start cannot also be spent reaching this point.
    goal = T+int(offset)
    return need-BEND['budget'](v,int(v-goal)) + float((offset-int(offset))*goal)


def turn():
    # Omit the last two movements into 1185/1186. Their net displacement
    # satisfies .423*dX + dZ <= 1 with one projected error unit, heading
    # -12194 at negative speed, and nonnegative pushes on these planes only.
    dx,dz = P['dyaw'](-12194,-1)
    assert 423*dx + 1000*dz <= 0
    for i in (890,1183,1185,1186):
        nx,_,nz,_ = P['W'][i][0]
        assert 423*nx + 1000*nz <= 0
    x,z,n = POINT['1185']
    # This projection is a lower bound even if the start of the two
    # movements is farther west than X=1184. Require crossing 1184 first.
    assert 423**2+1000**2 <= 1086**2 and F(1000,1086) > F(760,1000)
    need = PREV['length'](GATE,6)+F(423*(x-1184)+1000*(z+5235-1),1086)
    # From Z >= 6092 via a bend X+Z <= -10187 before crossing X=-2003.
    v = F('381.808')
    m = int(v-T-n)+1-2
    extra = 6092+10187-2003+need-m*(v-F(m-1,2))
    assert extra > 78
    print('1185 via rear bend, after 3608, missing >= %.5f' % extra)
    return float(need)


def correction(pt,v,exit_bounds,limit):
    # Refine the eight-quarter case. For any correction sum <= limit
    # along the plane normal, the start lies above both coordinate bounds
    # evaluated with that sum. Both are beyond the 1184 gate. Squared
    # distance from the gate to the resulting corner decreases up to limit,
    # since (corner - gate) dot normal is still positive there.
    (xl,xh),(zl,_) = exit_bounds
    nx,_,nz,_ = P['W'][1044][0]
    dx,dz = P['dyaw'](-19922,1)
    dist = .97*(2*(T+2)+1)
    x = xl-dx*dist-1-limit*nx
    z = zl-dz*dist-1-limit*nz
    assert nx > 0 > nz and x > 1184 and zl-dz*dist-1 > -5235
    assert nx*(x-1184)+nz*(z+5235) > 0
    assert (z+5235)*265 >= (x-1184)*309
    need = BEND['shortest'](pt,GATE)+math.dist(GATE,(x,z))
    gap = need-BEND['budget'](v,int(v-T-4))
    assert gap > .2
    # Applying the inferred strict lower bound to just the last movement
    # uses floor normal Y<=1 and at most 1 coordinate error there too.
    xmax = xh-dx*(T+2)+1-limit*nx
    print('  correction >',limit,'(smaller missing %.6f), pre44 X < %.6f' % (gap,xmax))
    assert xmax < 1619


def routes(movie,exit_bounds):
    g = E['STAGE']['enter_slide'](True)
    read = lambda k: g.read('gMarioState.'+k)
    for _,pad in E['inputs'](E['pads'](movie)[:3584],True):
        E['advance'](g,True,pad)
    assert read('forwardVel') == E['PEAK']
    base = g.save_state()
    q = V['sequences']()
    q['dash'] = runpy.run_path(str(HERE/'verify.py'))['controls']()['dash']
    q['west'] = runpy.run_path(str(ROOT/'skip-1008/verify.py'))['sequences']()['west']
    q['direct'] = ENTRY['controls'](ROOT/'feed-1041/inputs.csv',3585)['direct']
    q['exact'] = runpy.run_path(str(ROOT/'even-1189/verify.py'))['PADS']
    tail = turn()
    tests = ('pre','1044','pre44','eight','nine','slice8','1185')
    first_failures = {
        'quick':  (3637, [3659,3656,3654,3653,3652,3652,3649]),
        'dash':   (3637, [3659,3655,3654,3653,3652,3652,3648]),
        'fork':   (3638, [3647,3645,3643,3642,3642,3642,3638]),
        'west':   (3641, [3653]+[3641]*6),
        'direct': (3637, [3649]+[3637]*6),
        'exact':  (3637, [3649]+[3637]*6),
    }
    for name,(j,failures) in first_failures.items():
        g.load_state(base)
        pads = q[name]
        rows = {}
        mouth_sample = None
        for n in range(3585,3671):
            b,x,y = pads[n-3585] if n-3585 < len(pads) else (0,0,0)
            assert not b & A
            E['advance'](g,True,(b|A,x,y))
            x,_,z = read('pos')
            v = abs(read('forwardVel'))
            if n >= 3614 and mouth_sample is None and z <= 4067:
                mouth_sample = (n,v)
            if name == 'dash' and n == 3608:
                assert z >= 6092 and read('forwardVel') == -(T+62)
            if name == 'dash' and n == 3652:
                assert read('faceAngle[1]') == 9468 and read('forwardVel') == -(T+18)
            if n < j or x >= -465 or v < T+5:
                continue
            walls = [e['surface']+683 for e in ENTRY['pushes'](g)]
            rows[n] = ((x,z),v,walls)
        (x,z),v,walls = rows[j]
        print(name,'mouth',mouth_sample,'bend',j,x,z,v,walls)
        assert x < -2003
        gap = -2003-x+tail-BEND['budget'](v,int(v-T-5)-2)
        print('  projected 1185 missing >= %.5f' % gap)
        assert gap > 273
        for k,expected in zip(tests,failures):
            vals = {n:bend(k,pt,v) for n,(pt,v,_) in rows.items()}
            first = next(n for n in vals if vals[n] > 0)
            assert first == expected and all(n in vals for n in range(j,first+1))
            print(' ',k,first, 'missing %.6f' % vals[first], rows[first])
        for n in (3652,3657):
            if n in rows:
                pt,v,walls = rows[n]
                print(' ',n,'missing', {k:round(bend(k,pt,v),3) for k in tests})
                if n == 3652 and name in ('quick','dash'):
                    assert walls == [1008]*4+[1007]*2
                    correction(pt,v,exit_bounds,185 if name == 'quick' else 209)
                    if name == 'dash':
                        # The last gate stays active for these five examples.
                        # Fourteen movements from completed sample 3652 to 3666.
                        for start in REV['SHIFTED']:
                            dx,dz = start[0]-GATE[0], start[1]-GATE[1]
                            assert dz*265 >= dx*309
                            cost = BEND['shortest'](pt,GATE)+math.dist(GATE,start)
                            room = BEND['budget'](v,14)-cost
                            assert (room>0) == (start[0]<=1842)
                            print('   shifted',start,'distance allowance minus need %.6f' % room)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie',type=Path)
    args = parser.parse_args()
    bounds = verify_points()
    mouth()
    routes(args.movie,bounds)

"""Conditional interval check for continuing along the plane of 1067.

U points uphill along the wall. W points into it. At each poll we allow
either sign of steering, either 1409 or 1412, and any sequence of glances.
The question is whether the first reflection can be followed by TWO more
reflections before U ceases to be positive. A touch is not a reflection.

All arithmetic in the recurrence is rational, rounded out to 1e-5.
The input allowances below are hypotheses, not a model of every action.
"""
import csv
from fractions import Fraction as F
from math import ceil, floor, hypot
from pathlib import Path

Q = F(1, 100000)
MAX = F('4.001')


def down(x):
    return floor(x/Q)*Q


def up(x):
    return ceil(x/Q)*Q


def advance(u, low, high):
    # 0 < U <= u and low <= W <= high. Put P=137/hypot(563,137)
    # and R=563/hypot(563,137). U=P*x-R*z, W=R*x+P*z.
    # SM64 rotates x first, then z using the new x. Thus the exact
    # unnormalised components are U+t*W+R*z*t*t, W-t*U-P*z*t*t.
    # |t|<=.05001, |z|<=6, R<1, P<.237. Bound the quadratic terms.
    assert u > 0 and low <= high
    assert u*u + max(abs(low),abs(high))**2 < 36
    t = F('.05001')
    a = u + t*max(abs(low), abs(high)) + F('.0151')
    b = low - t*u - F('.0036')
    c = high + t*u + F('.0036')

    # Assume old/new speed in [.998,1.002], aggregate component error
    # <=.001 through slope addition and <=.0005 after friction.
    # Slope U <= -1.117, W in [.055,.085]. Loss in [.95,1.001].
    def limit(y, gravity, side):
        v = y + side*F('.002')*abs(y) + gravity + side*F('.001')
        k = F('1.001') if side*v > 0 else F('.95')
        return k*v + side*F('.0005')
    return (up(limit(a, F('-1.117'), 1)),
            down(limit(b, F('.055'), -1)), up(limit(c, F('.085'), 1)))


def after_reflection(u, low):
    # Incoming W>=low>0 and 0<U<=u. A speed-four reflection
    # has W=-4*W_in/hypot(U_in,W_in), with .03 error allowed for
    # wall normal, table angles and rounding. Use an upper bound
    # on the denominator at (u,low). Check that bound rationally.
    assert low > 0 and u > 0
    d = up(F(hypot(u,low)))
    assert d*d >= u*u+low*low
    return MAX, -MAX, up(-4*low/d + F('.03'))


def no_return(state):
    # Assume the first query begins at distance >=49.98. Check EVERY
    # quarter before any later push. Allow .002 displacement error per
    # quarter and .005 distance evaluation error. Both floor Y normals
    # lie in [.98,1]. Other walls and additional translations are excluded.
    margin = F('-.02')
    minimum = None
    for i in range(1, 6):
        state = advance(*state)
        u, _, w = state
        if u <= 0:
            return i, minimum
        for q in range(4):
            margin -= (w if w >= 0 else w*F('.98'))/4 + F('.002')
            assert margin > F('.005')
            minimum = margin if minimum is None else min(margin, minimum)
    raise AssertionError('Still travelling uphill')


def from_783():
    # Additional sufficient conditions for the first reflected velocity.
    # Incoming x in [.07,.111], z in [-4,-3.998], slope from 1409.
    # Verify the projection ranges with rational bounds on the unit axes.
    d2 = 137**2 + 563**2
    p, r = F('.236439'), F('.971646')
    assert p*p*d2 < 137**2 < (p+Q)**2*d2
    assert r*r*d2 < 563**2 < (r+Q)**2*d2
    for x in (F('.07'), F('.111')):
        for z in (F('-4'), F('-3.998')):
            assert F('3.90') < p*x-r*z < (p+Q)*x-(r+Q)*z < F('3.914')
            assert F('-.879') < r*x+(p+Q)*z < (r+Q)*x+p*z < F('-.837')
    # z<0 gives the signs of the quadratic terms. A common positive
    # friction factor cancels in the heading. Allow .002 projected
    # error including rounding after division by that common factor.
    t = F('.05001')
    du = F('.879')*t
    dw = F('3.914')*t
    a = F('.998')*(F('3.90')-du-4*t*t) - F('1.129') - F('.002')
    b = F('1.002')*(F('3.914')+du) - F('1.117') + F('.002')
    c = F('1.002')*(F('-.879')-dw) + F('.055') - F('.002')
    d = F('.998')*(F('-.837')+dw+F('.237')*4*t*t) + F('.062') + F('.002')
    assert 0 < a <= b and c <= d < 0
    # Before reflection W is negative. Bound -4W/hypot(U,W)
    # by monotonicity and squaring. Again allow .03 projection error.
    assert 16*d*d > F('.78')**2*(b*b+d*d)
    assert 16*c*c < F('1.42')**2*(a*a+c*c)
    assert MAX*MAX-F('.75')**2 < F('3.94')**2
    return F('3.94'), F('.75'), F('1.45')


def inputs():
    # Diagnostic projections of empirical extrema. Only the rational
    # interval hypotheses go into the following recurrence.
    h = hypot(563,137)
    def across(x,z):
        return (563*x+137*z)/h
    for x,z in [(-.210,1.10),(-.207,1.11),(-.276,1.45),(-.273,1.47),
                (-.210,1.11),(-.207,1.10),(-.276,1.47),(-.273,1.45)]:
        assert (137*x-563*z)/h < -1.117 and .055 < across(x,z) < .085
    with Path(__file__).with_name('first1067.csv').open(newline='') as f:
        rows = [r for r in csv.DictReader(f) if r['final']=='1067']
    assert sum(int(r['pairs']) for r in rows) == 30472
    for r in rows:
        for key in ('min','max'):
            assert .75 < across(float(r[key+'_x']),float(r[key+'_z'])) < 1.4
    with Path(__file__).with_name('glance1067.csv').open(newline='') as f:
        r = next(r for r in csv.DictReader(f) if r['sample']=='6699')
    print('Recorded W',across(float(r['slideX']),float(r['slideZ'])))


if __name__=='__main__':
    inputs()
    state = from_783()
    for delay in range(1,5):
        # Ignoring whether each glance or missed contact is available
        # enlarges the choices. Keep the whole pre-reflection interval.
        state = advance(*state)
        u, low, high = state
        if u <= 0:
            print('No further uphill motion by update',delay,'without a reflection')
            break
        outgoing = after_reflection(u,low)
        stop, margin = no_return(outgoing)
        print('Second reflection at +%d, W <= %.5f, min clearance %.5f, U <= 0 by +%d' %
              (delay,float(outgoing[2]),float(margin-F('.005')),stop))
    assert u <= 0

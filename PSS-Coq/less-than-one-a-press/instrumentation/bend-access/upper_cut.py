"""Necessary access conditions for the two upper bends, from PSS Clight data.

This is a finite calculator check. See README.md for how the bounds combine
and exactly which kinds of paths it covers.
"""
from pathlib import Path
from fractions import Fraction as Q
from struct import pack, unpack
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2] / 'docs'))
from brake_hold import params
from charge_sites import EXTENTS, MESH, SIN, WALLS, FLOORS

# Crossing east to west between the two X planes, ending on the high road.
WEST, EAST = -3450, -2840
slip = unpack('<f', pack('<I',1065350661))[0]

def envelope():
    # Allow a 2-unit expansion in X and 15 in Y for the floor positions.
    left = [i for i in FLOORS if EXTENTS[i][0][0]<=EAST+2]
    high = [i for i in left if EXTENTS[i][1][1]>-2027]
    assert all(EXTENTS[i][1][0]>=2817 and MESH[i][1]<slip for i in high)
    bands = [[],[]]
    for i in FLOORS:
        (x0,x1),(y0,y1),_ = EXTENTS[i]
        if x0>EAST+12 or x1<WEST-12 or y1<2585:
            continue
        assert MESH[i][1]>=.95
        if 2817<=y0<=y1<=3113:
            bands[0].append(i)
        else:
            assert 4608<=y0<=y1<=6052
            bands[1].append(i)
    assert len(high)>0 and list(map(len,bands))==[7,3]
    print('high floors at or west of X -2840',len(high),'bands',bands)
    return bands

def west_cost(lo,hi):
    # Every static wall whose projected query could lie in this window.
    # Sum even mutually exclusive hits, once per face in each probe.
    walls = [i for i in WALLS if MESH[i][0]<0 and EXTENTS[i][1][1]>=2580
             and EXTENTS[i][0][0]<=hi+75 and EXTENTS[i][0][1]>=lo-75]
    west = Q(1,10)+2*(2*50+2*24)*sum(Q(-MESH[i][0]) for i in walls)
    print(lo,hi,walls,'west allowance',float(west))
    return west

def check():
    bands=envelope()
    assert west_cost(WEST-30,32768)<610
    assert west_cost(WEST-30,0)<9
    assert west_cost(WEST-10,EAST+10)<Q(3,2)
    # BendSpeed.strip forces at least +23.89 projected X of travel
    # per paired quarter at the bend, with speed <399.6.
    assert 4*Q(2389,100)/Q(3996,10)>Q(239,1000)
    assert Q(239,1000)*Q(95,100)*30/4>Q(3,2)
    # Effective heading accounts for facing the opposite way with
    # negative forward speed. Check every signed yaw, not just bin starts.
    for sign in (1,-1):
        angles = [h for h in range(-32768,32768) if sign*SIN[h//16]>=.239]
        for j,floors in enumerate(bands):
            lo,hi=10.,-10.
            for floor in floors:
                for h in angles:
                    drag,gain=params(floor,h)
                    delta=sign*gain-drag
                    lo=min(lo,delta)
                    hi=max(hi,delta)
            print('speed sign',sign,'band',j,'yaw count',len(angles),'delta',lo,hi)
            if j==0: assert lo>.36
            else: assert hi< -1.58
    # For the bounds below grant a further .01 speed error. At most
    # two partial controller polls straddle the interval endpoints.
    slow_updates=1+int(30//Q(35,100))
    slow_quarters=4*(slow_updates+2)
    print('at most',slow_quarters,'slow quarters. Required',-(-(EAST-WEST)//Q(3,2)))
    assert slow_quarters*Q(3,2)<EAST-WEST

if __name__=='__main__':
    check()

"""Conditional +Z envelope for the JP immediate relaunches, in thousandths.

Read measured launches only. Give Mario an independently favorable steering
choice on every move, following the per-step costs from RorySteering. No
control quantization, X target or wall restrictions are used to prune.
"""
import argparse
from decimal import Decimal
from functools import lru_cache
from math import ceil
from pathlib import Path

from charge_sites import FLOORS, MESH, SIN, EXTENTS

UNIT = 1000
SCALE = 1000000
# Check both signs of the angle using the actual single-precision table.
COS = [max(SIN[(1024+i)%4096],SIN[(1024-i)%4096]) for i in range(1025)]
assert COS[0] == 1 and all(a >= b >= 0 for a,b in zip(COS,COS[1:]))
assert max(SIN[2048:]) <= 0
COS = [ceil(c*SCALE) for c in COS]

ROAD = (1585,1410,1417)
OTHERS = [i for i in FLOORS if MESH[i][1]>=.9847 and i not in ROAD
          and EXTENTS[i][1][0]<=-3550 and EXTENTS[i][2][0]<=700]


def planes():
    # Rational lower support line on every non-death floor, before the
    # explicit extra allowances for query coordinates and float rounding.
    def offset(y,z):
        return 4825*(y+4034)+456*(z+1778)
    verts = [(y,z) for i in FLOORS for _,y,z in MESH[i][-1]]
    assert min(offset(y,z) for y,z in verts) == -2905
    assert min(y for y,z in verts) == -4587
    assert max(EXTENTS[i][2][1] for i in OTHERS) == -1777
    for i in ROAD:
        for _,y,z in MESH[i][-1]:
            assert offset(y,z)==0 and -1778<=z<=3047


def up(a,b):
    return -(-a//b)


@lru_cache(None)
def distance(v0,yaw):
    # Let D be accumulated absolute yaw change. In a bin lo..hi
    # take speed at lo and cos at hi, giving the favorable endpoint
    # of BOTH bounds. Turns past zero cannot improve on cos=1.
    assert 0 < yaw < 16384
    path = [0]
    for i in range(1,60):
        limit = min(513*i,yaw)
        peak = 0
        for lo in range(0,limit+1,64):
            hi = min(limit,lo+63)
            speed = min(v0+160*i,v0+1160*i-(lo*UNIT)//256)
            idx = max(0,yaw-hi-16)//16
            peak = max(peak,speed*COS[idx])
        # One extra thousandth per quarter for floating movement.
        quarter = up(peak,4*SCALE)+1
        for q in range(4):
            path.append(path[-1]+quarter)
    return path


@lru_cache(None)
def drop(j):
    return sum(min(4*k,75) for k in range(j))*UNIT


@lru_cache(None)
def after(b):
    # Height gained since the bounce, sampled at quarter boundaries.
    y = [0]
    for j in range(36):
        vy = max(-75000,min(2000*b,37500)-4000*j)
        for _ in range(4):
            y.append(y[-1]+vy//4)
    assert y[-1]-4032000 < -4589000 and vy < 0
    return y


def farthest_z(y):
    # Invert Y <= plane(Z) + 2, rounding toward larger Z.
    return up((-4032000-y)*4825,456)-1778000


def bound(starts,extra):
    best, gap = {}, 0
    uphill, headroom = (), 0
    for ix,(y0,z0,v0,yaw) in enumerate(starts):
        d = distance(v0,yaw)
        assert y0-drop(23) < -4589000
        for b in range(1,24):
            fall = min(4*(b-1),75)*250
            for q in range(1,5):
                k = 4*(b-1)+q
                # Previous quarter still airborne above live support.
                prev = y0-drop(b-1)-(q-1)*fall
                if (prev+4036002)*4825+456*(z0+extra+d[k-1]+1778000) < 0:
                    continue
                # Any other static bounce. Ignore X and separate the
                # most favorable Y and Z on each triangle. Permit a
                # floor snap of 81 units above the incoming quarter.
                zcap = z0+extra+d[k]
                ycap = prev-fall+81002
                assert zcap <= 699000 and ycap <= -3552000
                for i in OTHERS:
                    _,(ymin,ymax),(zmin,zmax) = EXTENTS[i]
                    bz = min(zcap,(zmax+1)*UNIT)
                    by = min(ycap,(ymax+2)*UNIT)
                    if bz < (zmin-1)*UNIT or by < max((ymin-2)*UNIT,prev-fall-3):
                        continue
                    ys = after(b)
                    assert by+ys[-1] < -4589000
                    # A single contiguous interval starts on the floor,
                    # rises, then falls. Find the last possible quarter.
                    j = len(ys)-1
                    while j and by+ys[j-1] < -4589000:
                        j -= 1
                    if not j:
                        continue
                    uphill = max(uphill,(bz+extra+d[4*b+j]-d[4*b],ix,i,b,q,j))
                    for a in range(4*(30-b),j+1,4):
                        end = bz+extra+d[4*b+a]-d[4*b]
                        support = max(-4589000,-4036000-up(456*(end+1778000),4825))
                        headroom = max(headroom,by+ys[a]-support)
                # Launch Y was rounded up by <0.001. Also allow 0.002
                # on either side for crossing a binade before contact.
                far = min(3048000,z0+extra+d[k],farthest_z(prev-fall-3))
                if far < -1779000:
                    continue
                rise = after(b)
                for j in range(1,len(rise)):
                    # Before the last quarter Y must still clear -4589.
                    # An earlier bounce further uphill buys more time.
                    bz = min(far,farthest_z(-4589000-rise[j-1]))
                    if bz < -1779000:
                        continue
                    dz = extra+d[4*b+j]-d[4*b]
                    result = (bz+dz, ix, q, j, bz)
                    best[b] = max(best.get(b,()),result)
                    if j%4==0 and b+j//4>=30:
                        # At a timer check only complete airborne moves
                        # matter. Include 2 units on each support query.
                        gap = max(gap,rise[j]+4000+up(456*dz,4825))
    return best,gap,uphill,headroom


def read(paths):
    launches = {}
    for path in paths:
        for line in path.read_text().splitlines():
            row = line.split()[9:]
            x,y,z,s,a,f = map(Decimal,row)
            assert len(row)==6 and 200<s<210 and int(a)==a
            launches[tuple(row)] = (ceil(y*UNIT),ceil(z*UNIT),ceil(s*UNIT),abs(int(a)))
    return list(launches.values())


def room_drop():
    # The ordinary ground step asks for more than 100 units of drop.
    # Keep only lower-room faces, ignoring the roof and dynamic objects.
    room = [i for i in FLOORS if EXTENTS[i][2][1]>=4118 and EXTENTS[i][1][0]<=-4000]
    low = min(EXTENTS[i][1][0] for i in room)
    top = [i for i in room if EXTENTS[i][1][1]>low+100]
    near = min(EXTENTS[i][2][0] for i in top)
    steps = {EXTENTS[i][1] for i in room if EXTENTS[i][2][0]<near}
    assert low == -4587 and near == 5321
    assert steps == {(h,h) for h in (-4587,-4561,-4535,-4510)}
    assert all(EXTENTS[i][1]==(-4484,-4484) for i in top)
    # At least one more quarter is needed to leave high ground.
    print("first possible high support Z",near,"largest pre-top drop",max(steps)[1]-low)
    print("necessary landing Z with <=220 movement and <=40 extra",near-3*220//4-40)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("launches",nargs="+",type=Path)
    opt = parser.parse_args()
    planes()
    room_drop()
    starts = read(opt.launches)
    print(len(starts),"distinct launch rows")
    for allowance in (40,80,120):
        best,gap,other,high = bound(starts,allowance*UNIT)
        print('uphill end Z, launch, floor, bounce, quarter, duration',other,'gap',high/UNIT)
        print("per-leg allowance",allowance,"max gap after timer 30",gap/UNIT)
        for b,(z,ix,q,j,bz) in sorted(best.items()):
            print("bounce",b,q,"post quarters",j,"launch",ix,"bounce Z",bz/UNIT,"end Z",z/UNIT)
        print("Z upper bound",max(best.values())[0]/UNIT)


if __name__=="__main__":
    main()

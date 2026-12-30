"""Necessary entry conditions for the recorded first bounce on 1585.

Uses controller records only as starting points. Subsequent stick inputs
are free variables. A first rebound is the goal, so there is no earlier
bounce or timer reset on this leg.
"""
import csv
from pathlib import Path
from collections import defaultdict
from math import ceil
from functools import lru_cache

SRC = Path(__file__).resolve().parent
BUILD = SRC.parents[1] / 'build'
ARCH = SRC.parents[4] / 'build/pss-tyler'
with open(ARCH / 'direct1597-rom/aim.csv') as f:
    trace = list(csv.reader(f))
end = trace[72]
assert (int(end[7]),float(end[8]),int(end[9]),int(end[10])) == (1585,37.5,40,1)
Y,V,A = float(end[3]),float(end[5]),int(end[6])
assert (Y,V,A) == (-4155.064453125,259.4929504394531,-4384)


def angles(a):
    return abs((a-A+32768)%65536-32768)


@lru_cache(maxsize=50000)
def ticks(y):
    # The snap may lift by <79 units. At most 0.1 in accumulated height
    # error for 63*4 ordinary quarters. The clearance before the final
    # contact may be over a lower floor, so don't require a crossing from
    # above the target plane on this quarter.
    assert -4600 < y < -900
    result=[]
    for n in range(1,64):
        dy=max(-75,-4*(n-1))*.25
        for q in range(1,5):
            y+=dy
            if n>=19 and Y-79.1<=y<=Y+.1:
                result.append((n,q))
    assert y < Y-79.1
    return result


def arch(path):
    for line in path.read_text().splitlines():
        sample,sx,sy,x,y,z,v,a,f,vy=line.split()
        assert float(vy)==0
        yield (sample+'_'+sx+'_'+sy, float(y),float(v),int(a))


def relaunch():
    with (BUILD/'relaunch_jp.csv').open() as f:
        for i,r in enumerate(csv.DictReader(f),1):
            yield r['landing'], (str(i),float(r['offY']),float(r['speed']),int(r['yaw']))


def check(name,rows):
    vertical,speed,turn,coupled,older,exact=0,0,0,0,0,0
    vmax=-1;best='';last=0;hi=0
    for idx,y,v,a in rows:
        assert 120<=v<=305
        pairs=ticks(y)
        if not pairs:continue
        vertical+=1
        n=pairs[-1][0]
        hi=max(hi,n)
        dist=angles(a)
        # RorySteering.costs, summed over all updates. The shortest
        # angular distance lower bounds the sum of absolute turns.
        basic=v+.16*n
        if basic<V:continue
        speed+=1
        if dist>513*n:continue
        turn+=1
        upper=min(basic,v+1.16*n-dist/256)
        if upper>vmax:
            best=idx;last=n;vmax=upper
        if upper<V:continue
        coupled+=1
        older+=(n>30)
        if 40 in {k for k,q in pairs} and dist<=513*40 and min(v+.16*40,v+1.16*40-dist/256)>=V:
            exact+=1
    print(name,len(rows),vertical,hi,speed,turn,coupled,older,exact,best,last,
          ceil(1000000*vmax)/1000000 if best else '',sep=',')
    return coupled


def projected(path):
    with open(path) as f:
        for i,line in enumerate(f,1):
            a=line.split()
            yield a[4]+'_'+a[12],(i,float(a[16]),float(a[18]),int(a[19]))


print('group,rows,vertical,last_update,speed,turn,coupled,after30,exact40,best_record,best_update,ceiling')
ctrl=trace[32]
assert int(ctrl[9])==0 and float(ctrl[8])==0
assert check('supplied_1601_control',[('launch',float(ctrl[3]),float(ctrl[5]),int(ctrl[6]))])==1
left=list(arch(ARCH/'rory890/arch-launches'))
right=list(arch(BUILD/'relaunch_jp_right.txt'))
assert (len(left),len(right))==(996,1106)
assert not check('left_1220',left)
assert not check('right_1541',right)
# More permissive envelope for every reported left B-only launch in
# the three exhaustive sweeps. Grant best speed, best angle and best
# height simultaneously. The corresponding right headings alone take
# 56 movements. Even a 54-movement allowance would not suffice.
assert not check('left_B_envelope',[('best',-1820.,273.63,-24069)])
assert angles(24069)>54*513 and angles(25091)>54*513
groups=defaultdict(list)
for name,r in relaunch():
    groups[int(name)].append(r)
assert len(groups)==14 and sum(map(len,groups.values()))==906
for name in sorted(groups):
    assert not check(f'relaunch_{name}',groups[name])

for label,filename in [('selector','return303_compare.txt'),('forced','return303_64_2_2.txt')]:
    groups=defaultdict(list)
    for name,r in projected(BUILD/filename):
        groups[name].append(r)
    assert sum(map(len,groups.values())) == (121206 if label=='selector' else 143051)
    for name in sorted(groups):
        check(f'{label}_{name}',groups[name])

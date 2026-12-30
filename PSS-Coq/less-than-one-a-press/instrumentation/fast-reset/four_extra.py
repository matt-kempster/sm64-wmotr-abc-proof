"""One additional grounded control before launch four, on the same 93 goals.

Use the mesh and flight enclosures from four_returns. The first three
resets are unchanged. Retain all eligible fourth landing tiles rather
than extending just the nine old boxes. No presumed loss per movement.
"""
from collections import Counter
from pathlib import Path
import sys
import numpy as np

import four_returns as fr
import four_recontact as local

HERE = Path(__file__).resolve().parent
ROWS = "four_extra"
CUBES = "four_extra_cuboids"
CASE = ' '.join(fr.KEY)
BOX = (' reset phase x_lo x_hi y_lo y_hi z_lo z_hi support_faces support_tiles'
       ' yaw_lo yaw_hi supports')
SUMMARY = (' landing_tiles terminal_tiles target_z_lo landing_z_hi'
           ' max_z_after_extra_and_slide verdict')


def check_walls():
    a = np.loadtxt(fr.BUILD/'arch4extra.csv', delimiter=',', skiprows=1)
    assert np.array_equal(a[:, :3], [[30,24,285], [60,50,285]])
    assert max(a[:,3]) <= 340 and not a[:,4].any() and max(a[:,5]) <= 285
    # Body poll at touchdown, then up to seven supported quarters.
    assert -1482-7*100 >= -2200 and -1365+7*80 <= -800


def fourth_ceiling(g):
    # FourReturns.climb grants 752.5 per leg less the time charge.
    # Here the fourth leg also gets four more 80-unit supported rises.
    t = fr.T
    try:
        fr.T = n = 124
        assert fr.UP+4*752.5+320-22.5*(n+1) < min(fr.goaly)
        h = [np.r_[0.,np.full(n,-fr.INF)]]
        one = fr.fc.cycle_heights()
        for _ in range(4):
            h.append(fr.convolution(h[-1],np.array([-fr.INF]+[one[k]/8 for k in range(1,n+1)])))
        _,_,caps = fr.launch_screen(g)
        # Restore even a low first contact filtered from the original
        # table. Below -2775 the best subsequent rise is 195+81.
        _,hit,start = fr.earlier_flights(g,h,np.maximum(caps,-2499))
        print("Third launch and fourth landing ceilings",max(start[3]),max(hit[4]))
        assert max(start[3])+fr.EPS <= -1483 and max(hit[4])+fr.EPS <= -1365
        return max(hit[4])+fr.EPS
    finally:
        fr.T = t


def seven(g, row, earliest, ceiling, road):
    _,lo,hi,_,_ = fr.target(row)
    mask,top,rect = g.terminal(row,lo,hi)
    # Continue the three reverse steps in terminal(). Self edges relax
    # early departure. 7 supported quarters precede the final air exit.
    for q in range(4,8):
        top = np.minimum(g.Y+80*q, np.maximum.reduceat(top[g.dst],g.off))
    land = (g.y<=ceiling)&(top>=lo-fr.EPS)&(g.Y>=lo-560-fr.EPS)
    end = mask & g.keep & (earliest<=ceiling)
    if not mask.any():
        return [],[0,0,'','','','no support']
    if not land.any() or not end.any():
        return [],[int(land.sum()),int(end.sum()),'','','','height or adjacency']
    assert g.y[land].min() >= -1482
    assert set(g.f[land]) <= {1230,1231,1234,1235,1240,1244}
    landing = fr.tile_box(g,land,lo-560-fr.EPS,ceiling,False,(-8192,8192,-8192,8192))
    launch = fr.tile_box(g,end,lo,hi,True,rect)
    yaw = [int(row['cached_launch_yaw_'+v]) for v in ('lo','hi')]
    _,j,m,_ = fr.key(row)
    assert 1<=j<=3 and 1<=m+1<=22 and -36553<=yaw[0]<=yaw[1]<=-29892
    assert landing[5]<=563 and launch[4]>=851.15234375
    for f in (1230,1231):
        assert (g.Z[land&(g.f==f)]<=217).all()
    # The initial body correction cannot exceed max(Z,285). Later
    # corrections cannot exceed max(requested,340), below 285+100.
    zmax = max(285,landing[5])+4*100+4*39
    assert 285+400+156 < launch[4]
    if launch[4]>zmax:
        verdict = 'short of takeoff'
        assert launch[4]>=1135.875
    else:
        assert j==1 and m==20
        # Intersect the last support and launch again with the proved
        # Z budget. At most three aimed quarters precede that support.
        end &= (g.z<=zmax-39)&(g.c<=zmax)
        launch = fr.tile_box(g,end,lo,hi,True,(*rect[:3],min(zmax,rect[3])))
        # On the rising strip, earlier support bins are more generous.
        # Bound the minimum support height at the first launch bin,
        # then check all eligible contact bins again in local.check().
        first = int(launch[4])-39
        assert 779 <= first <= 1846
        verdict = 'support too high' if min(road[first]) > launch[3] else 'misses first rebound'
    def faces(test):
        return ' '.join(str(f) for f in np.unique(g.f[test]))
    boxes = [[*fr.key(row),4,'landing',*landing,-32768,32767,faces(land)],
             [*fr.key(row),4,'takeoff',*launch,*yaw,faces(end)]]
    return boxes,[int(land.sum()),int(end.sum()),launch[4],landing[5],zmax,verdict]


def solve():
    check_walls()
    g = fr.Ground()
    ceiling = fourth_ceiling(g)
    earliest = g.earliest.copy()
    for q in range(4,8):
        earliest = np.maximum(g.y-80*q,np.minimum.reduceat(earliest[g.src],g.back))
    road = local.check_geometry()
    boxes,results = [],[]
    for row in fr.rows:
        pair,entry = seven(g,row,earliest,ceiling,road)
        boxes.extend(pair)
        results.append([*fr.key(row),*entry])
    fr.output(ROWS,CASE+SUMMARY,results)
    fr.output(CUBES,CASE+BOX,boxes)


def check():
    old = set(local.check(HERE/'four_arch.csv'))
    new = set(local.check(HERE/(CUBES+'.csv')))
    s = local.rows(HERE/(ROWS+'.csv'))
    boxes = local.rows(HERE/(CUBES+'.csv'))
    assert len(s)==93 and {fr.key(r) for r in s}=={fr.key(r) for r in fr.rows}
    assert old==new=={fr.key(r) for r in s if r['verdict'] in ('misses first rebound','support too high')}
    histogram = Counter(r['verdict'] for r in s)
    print(histogram)
    assert histogram=={'no support':2,'height or adjacency':65,
                       'short of takeoff':17,'support too high':3,'misses first rebound':6}
    assert len(boxes)==52
    for r in s:
        pair = [c for c in boxes if fr.key(c)==fr.key(r)]
        if not r['target_z_lo']:
            assert not pair
            continue
        a,b = pair
        assert (a['phase'],b['phase'])==('landing','takeoff')
        assert float(a['z_hi'])<=563 and float(b['z_lo'])>=851.15234375
        if r['verdict']=='short of takeoff':
            assert float(b['z_lo'])>=1135.875>1119>=float(r['max_z_after_extra_and_slide'])


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    if '--portable' not in sys.argv:
        solve()
    check()

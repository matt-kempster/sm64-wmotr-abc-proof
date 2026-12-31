"""Independent JP input checks for the local 10-movement retreat lemma.

Only the controller changes during PSS. Reload the state reached at each
peak, then test a constant raw stick for ten polls with inherited A.
"""
import argparse
import csv
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from uphill import start, tick, row
from glance1067 import pads
from rail783 import stomach
from rory_arch import check_a


def summit(movie, belly, stride):
    g,s=start(movie,True)
    route=stomach() if belly else pads()
    top=6709 if belly else 6704
    land=4458 if belly else 4457
    for n in range(4411,top+1):
        tick(g,route[n],True)
        check_a(g,True)
        if n==land:
            base=row(g,s,n)
    p=row(g,s,top)
    assert 'child' in p['events'] and p['floor']==1412
    assert (p['x'],p['y'],p['slideX'],p['slideZ'])==(
        -5875.86083984375,-3940.995849609375,-1.3257747888565063,-.6055923104286194)
    assert p['z']==(-2620.15869140625 if belly else -2620.158203125)
    print(top,p['action'],'rise',p['y']-base['y'],flush=True)
    root=g.save_state()
    def read(k):
        return g.read('gMarioState.'+k)
    act=read('action')
    peaks=[-1e6]*10
    low=[1e6]*10
    high=[-1e6]*10
    count=0
    for x in range(-128,128,stride):
        for y in range(-128,128,stride):
            g.load_state(root)
            for i in range(10):
                tick(g,(0,x,y),True)
                check_a(g,True)
                assert read('action')==act and s.get(read('floor'))==1409
                X,Y,Z=read('pos')
                assert Y<p['y'] and -5912.2<=X<=-5877.3 and -2619.5<=Z<=-2553.3
                peaks[i]=max(peaks[i],Y)
                low[i]=min(low[i],Z)
                high[i]=max(high[i],Z)
            count+=1
    assert low[9]-p['z']>40 and peaks[9]<=-3945.77
    print(count,'paths. Best Y',peaks[0],peaks[9],'Z retreat',
          low[9]-p['z'],high[9]-p['z'],flush=True)
    return [[top,i+1,count,peaks[i],low[i],high[i]] for i in range(10)]


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie',type=Path)
    ap.add_argument('--stride',type=int,default=1)
    ap.add_argument('--record',action='store_true')
    args=ap.parse_args()
    assert 1<=args.stride<=256
    rows=[['peak','after','trials','highest_y','min_z','max_z']]
    for belly in (False,True):
        rows.extend(summit(args.movie,belly,args.stride))
    if args.stride==1:
        path=HERE/'crest_return.csv'
        if args.record:
            with path.open('w',newline='') as f:
                csv.writer(f,lineterminator='\n').writerows(rows)
        with path.open(newline='') as f:
            assert list(csv.reader(f))==[list(map(str,r)) for r in rows]

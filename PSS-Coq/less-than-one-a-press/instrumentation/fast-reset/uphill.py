"""JP controller-only climb after the box break. Reuse the ordinary window
entry and first_visit through sample 4410. No in-course state edits.
"""
import argparse
import csv
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from first_visit import _driver, tick, observe, inputs
from controller_starts import CENTER, B

HERE = Path(__file__).resolve().parent
TRAIL = HERE / 'uphill.csv'
KEYS = ('sample','action','floor','x','y','z','speed','yaw','slideYaw','slideX','slideZ',
        'wall','events')


def climb():
    """All buttons and sticks after 4410, excluding the inherited A bit."""
    walk = [(0,70)]*27 + [(70,0)]*2 + [
        (90,8),(71,9),(74,11),(74,14),(85,19),(75,21),(90,29)]
    air = [(-52,125),(-59,127),(-44,83),(-67,118),(-77,124),(-85,127),
           (-91,126),(-89,115),(-104,126),(-109,126)]
    bend = [(-126,-9),(-28,114),(-125,32)] + [(-39,118),(-127,97)]*18
    bend += [(8,-128),(-112,-58),(8,-128),(-96,-128),(8,-128)]
    bend += [(-100,-122),(8,-128)]*70
    for x,y in walk:
        yield 0,x,y
    yield B,0,0
    for x,y in air:
        yield 0,x,y
    for _ in range(1928):
        yield CENTER
    for x,y in bend:
        yield 0,x,y


def start(movie,held):
    g,s = _driver()['S']['start'](movie,held)
    first = {}
    for i,pad in inputs().items():
        tick(g,pad,held)
        p=observe(g,s)
        for e in p['events']:
            first.setdefault(e,i)
        if i==4410:
            break
    assert first['box']==4245 and first['child']==4254 and 'pickup' not in first
    return g,s


def row(g,s,i):
    p=observe(g,s)
    p.update(sample=i,events=' '.join(p['events']),wall=' '.join(map(str,p['pushes'])))
    for k,f in [('slideX','slideVelX'),('slideZ','slideVelZ'),('slideYaw','slideYaw')]:
        p[k]=g.read('gMarioState.'+f)
    return {k:p[k] for k in KEYS}


def replay(movie,held,mode='bend'):
    g,s=start(movie,held)
    rows=[]
    for i,pad in enumerate(climb(),4411):
        if i>4457 and mode=='neutral':
            pad=CENTER
        if i>4457 and mode=='tap' and i%2==0:
            pad=(B,*pad[1:])
        tick(g,pad,held)
        p=row(g,s,i)
        if not held and i==4447:
            print('A up with identical B input',p)
        if not held and i>=4457:
            return rows
        if i==4457:
            assert (p['action'],p['x'],p['yaw'],p['slideX'],p['slideZ'])==(
                'freefall land',-5895,16384,0,-10)
        if i>=4458:
            assert 'child' in p['events'] and 'pickup' not in p['events']
            if i<=6385:
                assert p['action']=='stomach slide' and p['yaw']==16384 and p['x']==-5895
                assert p['z']<rows[-1]['z'] and p['slideYaw']==-32768
                if i>=4461:
                    assert (p['slideX'],p['slideZ'])==(0.,-4.)
            if mode!='neutral':
                assert p['z']<rows[-1]['z']
        rows.append(p)
    return rows


def replay_butt(movie):
    """Check the second climb using only recorded pad runs after 4410."""
    g,s=start(movie,True)
    sample=4410
    with (HERE/'uphill_butt.csv').open(newline='') as f:
        for entry in csv.DictReader(f):
            first,last,b,x,y=map(int,entry.values())
            assert first==sample+1 and last>=first
            for sample in range(first,last+1):
                assert b==(B if sample==4447 else 0)
                tick(g,(b,x,y),True)
                p=row(g,s,sample)
                assert 'child' in p['events'] and 'pickup' not in p['events']
                if sample==4457:
                    assert (p['floor'],p['yaw'],p['x'])==(782,16099,-5895)
                if sample>=4458:
                    assert p['action']=='butt slide' and p['z']<prev_z
                if sample in (4457,4458,6408,6550):
                    print('Second climb',p)
                prev_z=p['z']
    assert sample==6550 and p['floor']==1409 and p['yaw']==16099
    assert -2194.51<p['z']<-2194.49 and -3988.55<p['y']<-3988.53


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie',type=Path)
    ap.add_argument('--record',action='store_true')
    args=ap.parse_args()
    pads=list(climb())
    assert len(pads)==6569-4410
    assert [(i,b) for i,(b,x,y) in enumerate(pads,4411) if b]==[(4447,B)]
    rows=replay(args.movie,True)
    assert rows[-1]['floor']==1409
    neutral=replay(args.movie,True,'neutral')
    peak=min(neutral,key=lambda p:p['z'])
    print('Neutral peak',peak)
    print('Bend endpoint',rows[-1])
    assert peak['sample']==6389 and peak['floor']==1389
    assert rows==replay(args.movie,True,'tap')
    print('Identical movement and events when tapping B on alternate sliding updates.')
    replay(args.movie,False)
    replay_butt(args.movie)
    samples={4437,4446,4447,4456,4457,4458,4461,4462,4702,4770,4902,6385,6386,
             6387,6388,6389,6424,6425,6429,6568,6569}
    trace=[r for i,r in enumerate(rows) if r['sample'] in samples or not i or
           rows[i-1]['floor']!=r['floor'] or r['sample']%250==0]
    if args.record:
        with TRAIL.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=KEYS,lineterminator='\n')
            w.writeheader()
            w.writerows(trace)
    with TRAIL.open(newline='') as f:
        assert list(csv.DictReader(f))==[{k:str(v) for k,v in r.items()} for r in trace]


if __name__=='__main__':
    main()

"""JP approaches to the west bend. No edits to Mario or the level."""
import argparse
import csv
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from uphill import start, tick, row, HERE, climb
from uphill_bend import write
from pin_launch_jp import raw_table, aim


def steering(g, tab):
    def read(name):
        return g.read("gMarioState." + name)

    def act(a, b=0):
        return b, *aim(tab, 0, read("area.camera.yaw"), a)[1:]

    def steer(t):
        x, z = read("slideVelX"), read("slideVelZ")
        d = round(10430 * math.asin(max(-1, min(1, 20*(t-x)/z))))
        return act(read("slideYaw")+d) if d else (0,0,0)

    def route(a, n):
        for j in range(8+n):
            yield (0,-16,0) if j<5+2*n else act(a)
        yield act(a, 0x4000)
        for _ in range(10):
            yield act(-32768)

    def straight(a,n,h,lo):
        yield from route(a,n)
        f = read("faceAngle[1]")
        for j in range(2400):
            v = lo if j%2 else ((-16384-f)/10430+.0018 if not n else (h if j>=4 else 0))
            yield steer(v*(-read("slideVelZ")-1))
            if read("slideVelZ")>=0 or read("pos[2]")<-1773:
                break

    return read, steer, straight


def play(movie, search, record, controls):
    g, s = start(movie, True)
    read, steer, straight = steering(g, raw_table(g))
    inputs = []
    def apply(i, pad):
        tick(g,pad,True)
        inputs.append(dict(sample=i,buttonsWithoutA=pad[0],stickX=pad[1],stickY=pad[2]))

    for i, (b,x,y) in enumerate(climb(),4411):
        if i>4437:
            break
        apply(i,(b,-x,y))
    common = g.save_state()
    history = []
    for i,pad in enumerate(straight(-16589,0,0,-.041),4438):
        apply(i,pad)
        if i>=4457:
            r=row(g,s,i)
            assert r['action']=='stomach slide' and 'child' in r['events']
            history.append(r)
    assert i==6709
    for j in range(32):
        target=-.2 if j<2 else (0,.03)[j%2]
        apply(6710+j,steer(target))
        history.append(row(g,s,6710+j))
        if j==23:
            crest=g.save_state()
    high=max(history,key=lambda r:r['y'])
    print('Replay peak',high)
    assert high['sample']==6733 and high['floor']==1408
    assert high['y']==-4026.2275390625 and high['z']==-1833.0595703125
    assert all(r['action']=='stomach slide' and 'child' in r['events'] for r in history)
    assert history[-1]['slideZ']>0
    sample=[r for r in history if r['sample'] in (4457,4470,6400) or r['sample']>=6709]
    for filename,data in [('west_climb.csv',inputs),('west_crest.csv',sample)]:
        if record:
            write(HERE/filename,data)
        with (HERE/filename).open(newline='') as f:
            assert list(csv.DictReader(f))==[{k:str(v) for k,v in r.items()} for r in data]
    if controls:
        best=-float('inf')
        low=float('inf')
        for x in range(-128,128):
            for z in range(-128,128):
                g.load_state(crest)
                tick(g,(0,x,z),True)
                best=max(best,read('pos[1]'))
                low=min(low,read('slideVelZ'))
                assert s[read('floor')]==1408
        print('Best next height, lowest Z speed',best,low)
        assert best<=high['y'] and low>0
        g.load_state(common)
        checks=0
        for r in inputs:
            if r['sample']<=4437:
                continue
            pad=r['buttonsWithoutA'],r['stickX'],r['stickY']
            if 6709<=r['sample']<=6733:
                before=g.save_state()
                def state(b):
                    g.load_state(before)
                    tick(g,(b,*pad[1:]),True)
                    return tuple(read(k) for k in
                        ('action','faceAngle[1]','pos','slideVelX','slideVelZ','floor'))
                ref=state(0)
                for mask in (8,0x2000,0x4000,0x6000,0x2008,0x4008,0x6008):
                    assert state(mask)==ref
                    checks+=1
                g.load_state(before)
            tick(g,pad,True)
        print(checks,'individual B, Z and C-up comparisons')
    if search:
        for a,n,h,lo in [(-16589,0,0,-.041),(-16559,0,0,-.041),
                         (-16372,1,.008,-.055),(-16355,1,.006,-.055)]:
            g.load_state(common)
            for i,p in enumerate(straight(a,n,h,lo),4438):
                tick(g,p,True)
            print(a,i,row(g,s,i),flush=True)
            begin = g.save_state()
            high = read("pos[1]")
            best = None
            held = 0
            for t1 in (-.2,-.11,-.05,0,.018,.05,.08,.10,.12,.15,.18):
                for t2 in (-.2,-.12,-.09,-.05,-.02,0,.05,.10,.12,.145):
                    for t3 in (-.14,-.04,0,.055,.095,.11,.12,.13,.16,.19):
                        for t4 in (-.14,-.08,-.04,-.015,-.005,0,.03,.06,.085,.11):
                            ts=t1,t2,t3,t4
                            g.load_state(begin)
                            for j in range(32):
                                target = ts[j] if j<2 else ts[2+j%2]
                                tick(g,steer(target),True)
                                if read("pos[1]")>high:
                                    high=read("pos[1]")
                                    best=(ts,j+1,row(g,s,i+j+1))
                                if read("slideVelZ")>=0:
                                    break
                            held+=int(read("slideVelZ")<0)
            print("top",high,best,"still climbing",held,flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--search",action="store_true")
    parser.add_argument("--record",action="store_true")
    parser.add_argument("--controls",action="store_true")
    args=parser.parse_args()
    play(args.movie,args.search,args.record,args.controls)

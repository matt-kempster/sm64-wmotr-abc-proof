"""Explore the first western bend using the JP controller history only."""
from collections import Counter
from pathlib import Path
import argparse
import csv
import math
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from uphill import start, tick, row, HERE
from uphill_bend import write
from pin_launch_jp import raw_table, aim
from west_climb import steering
from seam770 import sequence, compare, sweep, observation


def history():
    with (HERE / 'west_climb.csv').open(newline='') as f:
        return {int(r['sample']): tuple(map(int, list(r.values())[1:]))
                for r in csv.DictReader(f)}


def search(g, s, pads, first, length, width, weight, action, balanced):
    # Branch on intended stick directions, retain several contact states
    # per yaw, and allow a temporary release from the rail.
    tab = raw_table(g)

    def read(k):
        return g.read('gMarioState.' + k)

    center = -16384 if balanced else -16068
    per_yaw = max(4,width//4) if balanced else max(3,width//3)
    active = [(g.save_state(), [])]
    best = (0, [])
    count = 0
    floors = Counter()
    for n in range(first, first+length):
        choices = {}
        for state, path in active:
            g.load_state(state)
            cam = read('area.camera.yaw')
            yaw = read('slideYaw')
            vx, vz = read('slideVelX'), read('slideVelZ')
            dirs = list(range(-32768, 32768, 4096))
            for dx in [-.16,-.1,-.06,-.04,-.02,-.01,-.003,.001,.01,.02,
                       .03,.04,.049,.053,.057,.06,.065,.069,.071,.08,.09,.12,.16]:
                dirs.append(round(10430*math.asin(max(-1,min(1,20*(dx-vx)/vz)))))
            options = [pads.get(n,(0,0,0)), (0,0,0)]
            options.extend(aim(tab,0,cam,yaw+d) for d in dirs)
            for pad in dict.fromkeys(options):
                g.load_state(state)
                tick(g, pad, True)
                count += 1
                x, y, z = read('pos')
                floors[s.get(read('floor'))] += 1
                if read('action') != action or y!=read('floorHeight') or read('vel[1]')!=0:
                    print('interruption', n, row(g,s,n), path+[pad], flush=True)
                    raise AssertionError
                if -z>best[0]:
                    best = -z,path+[pad]
                dz = read('slideVelZ')
                if dz>=0:
                    continue
                dx = read('slideVelX')
                f = read('faceAngle[1]')
                dist = x+6869+min(z+1778,0)*28/1019
                score = -z-.95*dz-1.8*abs(dist-50)-weight*abs(f-center)
                key = (f,round(dx*30),round(dz*3),round((dist-50)*24))
                if key not in choices or score>choices[key][0]:
                    choices[key] = score,state,path+[pad]
        if not choices:
            break
        active = []
        seen = Counter()
        for k,(v,state,path) in sorted(choices.items(),key=lambda r:-r[1][0]):
            if seen[k[0]] >= per_yaw:
                continue
            seen[k[0]] += 1
            g.load_state(state)
            tick(g,path[-1],True)
            active.append((g.save_state(),path))
            if len(active)>=width:
                break
        if (n-first)%20==0:
            print(n, count, len(active), best[0], list(seen), flush=True)
    print('search', first, count, floors, best[0], 'peak', first+len(best[1])-1)
    print('best sticks', [(x,y) for b,x,y in best[1]],flush=True)


def entries(movie):
    # Start from the four previously observed entries, including both
    # actions. Change the buttons before the bend and during the turn.
    g,s=start(movie,True)
    read,steer,straight=steering(g,raw_table(g))
    for n,pad in history().items():
        if n>4437:
            break
        tick(g,pad,True)
    base=g.save_state()
    for setup in [(-16589,0,0,-.041),(-16559,0,0,-.041),
                  (-16372,1,.008,-.055),(-16355,1,.006,-.055)]:
        g.load_state(base)
        for n,pad in enumerate(straight(*setup),4438):
            tick(g,pad,True)
        assert read('pos[2]')<-1773
        label=row(g,s,n)['action']
        assert label in ('stomach slide','butt slide')
        ref=read('action')
        floors=Counter()
        peak=read('pos[1]')
        for j in range(32):
            pad=steer(-.2 if j<2 else (0,.03)[j%2])
            before=g.save_state()
            tick(g,pad,True)
            expected=observation(g,s)
            compare(g,s,before,pad,expected)
            if j<6:
                sequence(g,s,before,ref)
            g.load_state(before)
            tick(g,pad,True)
            assert observation(g,s)==expected
            assert read('vel[1]')==0 and read('pos[1]')==read('floorHeight')
            assert read('input') & 8 and read('action')==ref
            floors[s[read('floor')]]+=1
            peak=max(peak,read('pos[1]'))
        print(setup[0],label,n,peak,floors,flush=True)


def observe_route(g, s, pads, label, controls):
    log = []
    best = None
    trials = Counter()
    for n,pad in pads.items():
        if controls and n>=6703:
            state = g.save_state()
            tick(g,pad,True)
            ref = observation(g,s)
            compare(g,s,state,pad,ref)
            trials['buttons'] += 15
            trials['sequences'] += sequence(g,s,state,ref[0])
            if n in (6710,6711):
                print(label, n, sweep(g,s,state,ref[0]),flush=True)
                trials['stick'] += 65536
            g.load_state(state)
        tick(g,pad,True)
        if n<6703:
            continue
        r=row(g,s,n)
        assert r['action']=='stomach slide' and 'child' in r['events']
        assert r['floor'] in (1417,1408) and 'pickup' not in r['events']
        assert g.read('gMarioState.vel[1]')==0 and r['y']==g.read('gMarioState.floorHeight')
        if best is None or r['z']<best['z']:
            best=r
        events=[e for e in g.frame_log() if e['type']=='FLT_WALL_PUSH']
        for j,e in enumerate(events):
            x,y,z=e['from']
            a,b,c=e['to']
            wall=s[g.address(f"sSurfacePool[{e['surface']}]")]
            assert wall in (772,785) and b==y
            log.append(dict(route=label,sample=n,push=j+1,wall=wall,
                            x=x,y=y,z=z,afterX=a,afterZ=c))
    print(label, 'checks', trials, 'pushes',len(log),'peak',best,flush=True)
    return log


def measure(movie, args):
    g,s=start(movie,True)
    pads=history()
    log=observe_route(g,s,pads,'original',args.controls)
    g,s=start(movie,True)
    alternative=[(89,52),(36,77),(71,34),(36,77),(71,34),(36,77),(66,48),
                 (77,54),(71,21),(111,32),(70,23),(69,24),(78,28),(77,29),
                 (67,27),(72,30),(74,32),(78,35),(70,33),(74,36),(77,39),
                 (74,39),(85,46),(78,44),(68,40),(74,46),(78,52),(67,36),(66,41)]
    pads.update({n:(0,x,y) for n,(x,y) in enumerate(alternative,6705)})
    log+=observe_route(g,s,pads,'alternative',False)
    dst=HERE/'west_bend_pushes.csv'
    if args.record:
        write(dst,log)
    with dst.open(newline='') as f:
        assert list(csv.DictReader(f))==[{k:str(v) for k,v in row.items()} for row in log]


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('movie', type=Path)
    p.add_argument('--search', type=int)
    p.add_argument('--length', type=int,default=60)
    p.add_argument('--width', type=int,default=24)
    p.add_argument('--weight', type=float, default=.0009)
    p.add_argument('--balanced',action='store_true')
    p.add_argument('--entries',action='store_true')
    p.add_argument('--controls',action='store_true')
    p.add_argument('--record',action='store_true')
    args=p.parse_args()
    if args.entries:
        entries(args.movie)
        sys.exit(0)
    if args.search is None:
        measure(args.movie,args)
        sys.exit(0)
    pads=history()
    g,s=start(args.movie,True)
    for n,pad in pads.items():
        if n==args.search:
            action=g.read('gMarioState.action')
            search(g,s,pads,n,args.length,args.width,args.weight,action,args.balanced)
            break
        tick(g,pad,True)

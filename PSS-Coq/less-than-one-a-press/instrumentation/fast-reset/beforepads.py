"""Check controller-only JP returns selected by beforepair982.cpp.
Run from the workspace root with the project Wafel Python and fast44 opening.
"""
from pathlib import Path
import csv
import sys
import runpy
from math import tau,sin,cos
from collections import Counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from pin_land_jp import S, OPEN, frame, CENTER
from controller_starts import tick
from controller_transitions import alternatives
from aimboxes_check import f32
from aimboxes_jp import FIELDS
from highLip import controls, ROOT

BUILD = HERE.parents[1]/'build'
PADS = HERE/'beforepads.csv'
PRIORITY = ('down.height.alt88','down.facing.alt88','near.range.neither',
            'height.alt94','high.positive.alt94','floor.1512','floor.1513')
FIRST = 3585

def charge():
    return runpy.run_path(str(HERE.parent/'bypass-1192/charge-downhill.py'))

def kick(seq):
    # Save the adaptive kick-return.py inputs once, replay them fixed.
    g,s=S['start'](OPEN,True)
    pads=seq[:22]+[(0,-9,-100)]
    for p in pads:tick(g,p,True)
    a=g.read('gMarioState.faceAngle[1]')
    for j in range(11):
        theta=tau*(a+32768-g.read('gMarioState.area.camera.yaw'))/65536
        p=(0x4008 if j==0 else 0,round(112*sin(theta)),round(-112*cos(theta)))
        tick(g,p,True)
        pads.append(p)
    return pads+[CENTER]*3+[(0,-127,0)]*3+[(8,-127,0),(0,0,-120)]

def export():
    with (BUILD/'beforepair982.csv').open() as f:
        data=list(csv.DictReader(f))
    basic=S['paths']()
    air=(ROOT/'air1044/starts').read_text().splitlines()
    cache={}
    with PADS.open('w',newline='') as out:
        w=csv.writer(out,lineterminator='\n')
        w.writerow(['test','bank','batch','id','sample',*FIELDS,'first','inputs'])
        for r in data:
            b,i,k,t=(int(r[h]) for h in ('bank','batch','id','sample'))
            key=b,i,k
            first=3583 if b==0 and i==3 else FIRST
            if key not in cache:
                if b==0 and i==3:
                    assert k==1492
                    seq=charge()['pads'](-21,26,-94,8,20,23,-59,-50)
                elif b==0 and i==8:
                    assert k==874
                    seq=kick(basic['fast44'])
                elif b==i==0:
                    args=air[k-1].split()
                    n,x,y,u,v=map(int,args[2:7])
                    seq=list(basic[args[1]])
                    seq[n-FIRST]=(seq[n-FIRST][0],x,y)
                    seq[-2]=(8,u,v)
                else:
                    assert b or i>=10
                    seq=controls(b,i,k)
                assert all(not (p[0]&0x8000) for p in seq)
                cache[key]=' '.join(str(a) for p in seq for a in p)
            w.writerow([r['test'],b,i,k,t,*(r[h] for h in ('x','y','z','speed','facing','floor')),first,cache[key]])

def archive():
    with PADS.open() as f:
        for r in csv.DictReader(f):
            pads=iter(map(int,r['inputs'].split()))
            yield r['test'],int(r['sample']),tuple(f32(r[k]) for k in FIELDS),dict(enumerate(zip(pads,pads,pads),int(r['first'])))

def replay():
    for held in True,False:
        standard,s=S['start'](OPEN,held)
        root=standard.save_state()
        early=charge()['early'](OPEN,held)
        early_root=early.save_state()
        floors={early.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094)) for i in range(1126)}
        count=Counter()
        for name,t,xyz,seq in archive():
            if min(seq)==3583:
                g,table=early,floors
                g.load_state(early_root)
            else:
                g,table=standard,s
                g.load_state(root)
            walls=[]
            for n in range(min(seq),t+1):
                p=frame(g,table,seq.get(n,CENTER),held)
                if p is None: break
                if name=='drop.range.orig' and n==3608:
                    print('kick control',held,n,p['action'],p['speed'],flush=True)
                if n>max(seq) and p['speed']*previous<0:
                    walls.append((n,p['pushes'][-1] if p['pushes'] else None))
                previous=p['speed']
            actual=tuple(p[k] for k in FIELDS) if p else None
            count['matched' if xyz==actual else 'miss']+=1
            if actual!=xyz:
                print('miss',name,t,xyz,actual,flush=True)
            assert (actual!=xyz)==(name=='drop.range.orig' and not held)
            if p:
                count[(p['action'],p['first'],p['request'])]+=1
                if name in PRIORITY:
                    print(held,name,t,actual,p['action'],max(seq)-1,walls,flush=True)
        assert count['matched']==40+int(held)
        print('replay',held,count,flush=True)

def vary():
    """Short changes around C-up and before the last high turns."""
    for held in True,False:
        g,s=S['start'](OPEN,held)
        root=g.save_state()
        for name,t,xyz,seq in archive():
            if name not in PRIORITY:continue
            g.load_state(root)
            base={}
            for n in range(FIRST,t+7):
                p=frame(g,s,seq.get(n,CENTER),held)
                base[n]=p
            assert tuple(base[t][k] for k in FIELDS)==xyz
            g.load_state(root)
            total={'early':Counter(),'late':Counter()}
            for n in range(FIRST,t+1):
                pad=seq.get(n,CENTER)
                if n<3601 or max(seq)<n<3660:
                    tick(g,pad,held)
                    continue
                tag='early' if n<=max(seq) else 'late'
                saved=g.save_state()
                count=total[tag]
                for family,variant,pads in alternatives(pad):
                    g.load_state(saved)
                    seen={'tests'}
                    for i in range(n,t+7):
                        tick(g,pads[i-n] if i-n<len(pads) else seq.get(i,CENTER),held)
                        if g.read('gCurrLevelNum')!=27 or g.read('gCurrentArea').is_null():break
                        if n+5<=i<3660:continue
                        v=g.read('gMarioState.forwardVel')
                        yaw=g.read('gMarioState.faceAngle[1]')
                        if i<n+5 and abs(v)>=291.264 and yaw!=base[i]['yaw']:
                            seen.add('fast_heading_change')
                        if v<291.264:continue
                        act=g.read('gMarioState.action')
                        if act==0x0300088E:seen.add('fast_air_slide')
                        if i<3660:continue
                        x,y,z=g.read('gMarioState.pos')
                        if 1050<=x<=2350 and -3600<=z<=-2300:
                            seen.add('near')
                            if -24240<=yaw<=-23209:seen.add('near_aim')
                            if act in (0x00840452,0x0300088E):seen.add('near_slide')
                        if 1588<=x<=1593 and -2696<=z<=-2694:seen.add('target_xz')
                        if (act==0x0300088E or 'near_aim' in seen) and 'reported' not in seen:
                            print('candidate',held,name,n,family,variant,i,x,y,z,v,yaw,act,flush=True)
                            seen.add('reported')
                    count.update(seen)
                g.load_state(saved)
                tick(g,pad,held)
            print('branches',held,name,total,flush=True)

if __name__=='__main__':
    if '--export' in sys.argv:export()
    if '--vary' in sys.argv:vary()
    else:replay()

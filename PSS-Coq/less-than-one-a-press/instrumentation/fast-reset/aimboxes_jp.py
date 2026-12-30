"""JP check of earlier changes from the one supplied 1601 start.
Use the saved pads for verification. --plan reads the calculator table.
Run in the workspace with the existing JP project runtime.
"""
from pathlib import Path
import sys
import csv
from collections import Counter
sys.path.insert(0, str(Path(__file__).resolve().parent))
from spent1541_jp import S, OPEN, setup, raw_table, aim, frame, CENTER

HERE = Path(__file__).resolve().parent
LOG = HERE.parents[1] / 'build' / 'aimboxes-turn.log'
EXPECTED = (-6819., -4155.064453125, -497.40478515625, 259.492950439453125, -4384, 1585)
FIELDS = ('x','y','z','speed','yaw','floor')

def cell(f,x,z):
    if f==1541:
        return 1476<=x<1477 and -2788-3116/4096<=z<=-2783
    return f==1220 and 1470<=x<1473 and -2788+2*(int(x)-1470)<z<=-2783

def plans(f):
    with LOG.open() as src:
        for line in src:
            a=line.split()
            if a[:2]!=['hit','1'] or len(a)!=23 or int(a[21])!=f:
                continue
            keys=list(map(int,a[2:6]))
            yield dict(zip(keys,map(int,a[6:10])))

def trial(g,s,start,table,f,changes=None,pads=None,verbose=False):
    g.load_state(start)
    inputs=[]
    events={}
    for i in range(-32,183):
        camera=g.read('gMarioState.area.camera.yaw')
        if pads is not None:
            pad=pads[i+32]
        elif i<66:
            base=g.read('gMarioState.'+('slideYaw' if i==0 else 'faceAngle[1]'))
            cam=g.read('gMarioState.area.camera.yaw')
            if i<0:
                d=changes.get(i+32,4112 if i==-25 else 4096 if i< -11 else 16384)
            else:
                d=-3376 if i==0 else 13344 if i<=18 else 11760 if i<=40 else 7904 if i<=56 else 12240
            pad=aim(table,base,cam,d)
        else:
            pad=(8192,0,0) if i==66 else CENTER
        inputs.append(pad)
        p=frame(g,s,pad,True)
        if p is None:
            return i, None
        xyz=tuple(p[k] for k in FIELDS)
        if verbose and (i in (-2,-1,0,40,56,57,65,66,182) or (0<i<40 and p['pushes'])):
            print(i,xyz,p['action'],p['vy'],p['slide'],camera,p['intend'],p['pushes'])
        if i==-1 and not (p['action']=='butt slide' and cell(f,p['x'],p['z']) and
                          p['floor']==f and p['speed']==291.264739990234375 and
                          -23216<=p['yaw']<=-23201):
            return i,None
        if i==0 and not (p['action']=='butt slide air' and p['speed']==291.579803466796875 and p['yaw']==-23408):
            return i,None
        if i==40 and not (xyz==EXPECTED and p['vy']==37.5 and
                          g.read('gMarioState.actionTimer')==40 and g.read('gMarioState.actionState')==1):
            return i,None
        for k in ('box','child','pickup'):
            if k in p['events']:
                events.setdefault(k,i)
    if events!={'box':70,'child':79,'pickup':182}:
        return 182,None
    assert [(i,b) for i,(b,x,y) in enumerate(inputs,-32) if b]==[(66,8192)]
    return events, inputs

def main():
    g,s=S['start'](OPEN,True)
    root=g.save_state()
    setup(g,s,root)
    start=g.save_state()
    table=raw_table(g)
    for name,f in (('1541',1541),('1220',1220),('near',1541)):
        path=HERE/f'aimboxes{name}.csv'
        if '--plan' in sys.argv:
            fail=Counter()
            for changes in plans(f):
                if name=='near' and changes!={0:6160,10:1568,20:4880,22:15760}:
                    continue
                status,pads=trial(g,s,start,table,f,changes)
                if pads:
                    print('plan',f,changes,'earlier misses',fail)
                    with path.open('w',newline='') as out:
                        w=csv.writer(out,lineterminator='\n')
                        w.writerow(('update','buttons_without_a','x','y'))
                        w.writerows((i,*p) for i,p in enumerate(pads,-32))
                    break
                fail[status]+=1
            else:
                print('no result',f,fail)
                raise AssertionError(f'No exact match for {name}')
        rows=[tuple(map(int,r.split(','))) for r in path.read_text().splitlines()[1:]]
        assert [r[0] for r in rows]==list(range(-32,183))
        status,verify=trial(g,s,start,table,f,pads=[r[1:] for r in rows],verbose=True)
        assert verify
        print('verified',f,status)
if __name__=='__main__':
    main()

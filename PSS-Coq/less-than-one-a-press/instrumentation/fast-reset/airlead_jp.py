"""Replay fixed pads from a supplied first rebound. No inference of entry."""
import csv
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from aimboxes_check import f32
from aimboxes_jp import S,OPEN,frame,aim,raw_table,CENTER,EXPECTED,FIELDS
from spent1541_jp import initial,AIR

def start(g,s,root,row):
    _,j,n,f,x,y,z,v,a,*_=row
    initial(g,root,s,(x,y,z,v,a))
    vx,vz=[f32(v*g.read(f'gSineTable[{(yaw%65536)//16}]')) for yaw in (a,a+16384)]
    floor=next(address for address,i in s.items() if i==f)
    for k,val in [('action',AIR),('prevAction',0x00840452),('actionTimer',j),
                  ('actionState',1),('floor',floor),('peakHeight',y+2*j*(j-1)),
                  ('vel[0]',vx),('vel[1]',2.*j),('vel[2]',vz),('slideVelX',vx),('slideVelZ',vz)]:
        g.write('gMarioState.'+k,val)
    g.write('gCameraMovementFlags',0)

goals=[(1592.4071044921875,-2694.60791015625,-23728,1541),
       (1588.1951904296875,-2694.32763671875,-23727,1220),
       (1592.3231201171875,-2695.185791015625,-23721,1541)]

def play(g,s,root,row,aims,pads=None):
    start(g,s,root,row)
    t,j,n,f,x,y,z,v,a,k,d,e,Y=row
    levels={}
    inputs=[]
    for m in range(n+184):
        i=m-n-1
        if pads is not None:
            pad=pads[m]
        elif i<66:
            base=g.read('gMarioState.'+('slideYaw' if i==0 else 'faceAngle[1]'))
            cam=g.read('gMarioState.area.camera.yaw')
            rel=(d if m<k else e if m<n else 16384 if i<0 else -3376 if i==0 else
                 13344 if i<=18 else 11760 if i<=40 else 7904 if i<=56 else 12240)
            pad=aim(aims,base,cam,rel)
        else:
            pad=(8192,0,0) if i==66 else CENTER
        inputs.append(pad)
        p=frame(g,s,pad,True)
        if p is None:
            return None
        if i in (-2,-1,0,40,65):
            point=tuple(p[h] for h in FIELDS)
            if pads is not None:
                print(i,point,p['action'],p['vy'],p['slide'])
            if i==-2 and ((p['x'],p['z'],p['yaw'])!=goals[t][:3] or p['y']!=Y or
                          p['speed']!=292.61474609375 or p['vy']!=-75 or p['action']!='butt slide air'):
                return None
            if i==-1 and (p['floor']!=goals[t][3] or p['action']!='butt slide'):
                return None
            if i==0 and (p['action']!='butt slide air' or p['yaw']!=-23408):
                return None
            if i==40 and (point!=EXPECTED or p['vy']!=37.5):
                return None
        for key in ('box','child','pickup'):
            if key in p['events']:
                levels.setdefault(key,i)
    if levels!={'box':70,'child':79,'pickup':182}:
        return None
    assert [(m-n-1,b) for m,(b,x,y) in enumerate(inputs) if b]==[(66,8192)]
    return inputs

def decode(data):
    return tuple(f32(v) if i in (4,5,6,7,12) else int(v) for i,v in enumerate(data))

def main():
    g,s=S['start'](OPEN,True)
    root=g.save_state()
    table=raw_table(g)
    path=HERE/'airlead_jp.csv'
    if '--plan' in sys.argv:
        todo={1599,1602,1606}
        with path.open('w',newline='') as out:
            w=csv.writer(out,lineterminator='\n')
            w.writerow(('target','age','moves','floor','x','y','z','speed','yaw','split','early','late','target_y','pads_without_a'))
            for line in (HERE.parents[1]/'build/airsticks.log').read_text().splitlines():
                if not line.startswith('result '):
                    continue
                row=decode(line.split()[1:])
                if row[3] not in todo:
                    continue
                seq=play(g,s,root,row,table)
                if seq:
                    todo.remove(row[3])
                    print('selected',row)
                    w.writerow((*row,' '.join(str(x) for p in seq for x in p)))
        print('no exact match for',sorted(todo))
    with path.open() as src:
        rows=list(csv.reader(src))[1:]
        assert rows
        for record in rows:
            row=decode(record[:-1])
            nums=iter(map(int,record[-1].split()))
            pads=list(zip(nums,nums,nums))
            assert play(g,s,root,row,table,pads)==pads
            print('verified',row[3],'pickup 182')

if __name__=='__main__':
    main()

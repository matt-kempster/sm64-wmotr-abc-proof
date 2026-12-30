"""Conditional JP entry using a selected slope with feet below its plane."""
import csv
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from leadremote_jp import S, OPEN, raw_table, initial, f32, aim, play, FREEFALL_LAND
from leadremote_jp import frame, LAUNCH, FIELDS
from leadact_jp import ACTIONS

cases = {
    "turn": (5399.89062,6165.94385,331.452911,29936,-274.083099,-16384),
    "depth": (5366.50684,6143.9541,333.531403,23744,-290.845337,None),
}
Y=-352.
FACE=-25301

def start(g,s,root,case,act,variant='given'):
    x,z,v,a,h,rel=cases[case]
    x,z,v,h=map(f32,(x,z,v,h))
    y=h if variant=='snap' else Y
    if variant=='aligned':
        a=FACE
    initial(g,root,s,(x,y,z,v,FACE))
    floor=next(p for p,i in s.items() if i==1600)
    vx,vz=[f32(v*g.read(f'gSineTable[{(t%65536)//16}]')) for t in (a,a+16384)]
    for k,b in [('action',act),('prevAction',0x0100088c),('floor',floor),('floorHeight',h),
                ('peakHeight',y),('slideYaw',a),('vel[0]',vx),('vel[1]',0.),('vel[2]',vz),
                ('slideVelX',vx),('slideVelZ',vz)]:
        g.write('gMarioState.'+k,b)
    g.write('gCameraMovementFlags',0)

def main():
    g,s=S['start'](OPEN,True)
    root=g.save_state()
    table=raw_table(g)
    path=Path(__file__).with_suffix('.csv')
    if '--plan' in sys.argv:
        sequences={}
        for key,(_,_,_,a,h,rel) in cases.items():
            start(g,s,root,key,FREEFALL_LAND)
            pad=(0,0,0) if rel is None else aim(table,a,g.read('gMarioState.area.camera.yaw'),rel)
            sequences[key]=play(g,s,table,FREEFALL_LAND,None,Y,pad)
        with path.open('w',newline='') as out:
            w=csv.writer(out,lineterminator='\n')
            w.writerow(('case','update','buttons_without_inherited_a','x','y'))
            for k,seq in sequences.items():
                w.writerows((k,i,*p) for i,p in enumerate(seq,-35))
    with path.open() as src:
        saved=list(csv.reader(src))[1:]
    for key in cases:
        seq=[tuple(map(int,r[1:])) for r in saved if r[0]==key]
        assert [p[0] for p in seq]==list(range(-35,183))
        pads=[p[1:] for p in seq]
        for variant in ('given','snap','aligned'):
            joins=[]
            others=[]
            for label,act in ACTIONS.items():
                start(g,s,root,key,act,variant)
                p=frame(g,s,pads[0],True)
                assert p is not None
                if (p['action']=='butt slide air' and
                    tuple(p[k] for k in FIELDS)==(LAUNCH[0],Y,*LAUNCH[2:])):
                    start(g,s,root,key,act,variant)
                    play(g,s,table,act,pads,Y,pads[0])
                    joins.append(label)
                else:
                    # Keep playing the same inputs even if the first
                    # quarter missed. An alternate ending matters too.
                    events=set()
                    for pad in pads[1:]:
                        p=frame(g,s,pad,True)
                        if p is None:
                            break
                        events.update(p['events'])
                    if events.intersection({'box','child','pickup'}):
                        others.append((label,events))
            print('complete pickups',key,variant,joins)
            print('other box or star events',others)
            assert not others
            expected={'butt_slide','crouch_slide','walking','decelerating',
                      'moving_punch','braking','freefall_land'}
            assert set(joins)==(expected if variant=='given' else set())
if __name__=='__main__':
    main()

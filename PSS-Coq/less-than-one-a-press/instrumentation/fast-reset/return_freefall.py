"""Unedited JP return from the box break and 1412 climb. Fresh branches
restore only checkpoints obtained from the same controller prefix."""
import argparse
import csv
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from return1412 import HERE,MOVES,start,tick,observe,pads,raw_table,aim,test,write,B,CENTER
from controller_observe import _objects

FALL, POUND = 0x100088C,0x8008A9
STAR = {0x1302,0x1303,0x1904,0x1307}
Z = 0x2000


def replay(movie,record):
    g,s=start(movie,True)
    table=raw_table(g)
    def rd(key):
        return g.read('gMarioState.'+key)
    def steer(yaw,button=0):
        return button,*aim(table,0,rd('area.camera.yaw'),yaw)[1:]
    with MOVES.open(newline='') as f:
        path={int(r['sample']):tuple(int(r[k]) for k in ('buttonsWithoutA','stickX','stickY'))
              for r in csv.DictReader(f) if r['route']=='backward'}
    climb=pads()
    for i in range(4411,6705):
        tick(g,climb[i],True)
    peak=g.save_state()
    obs=_objects(g)
    child=obs.child_hint
    assert child and tuple(g.read(child+'.'+k) for k in
        ('oPosX','oPosY','oPosZ','oIntangibleTimer'))==(-6385,-4165,5770,0)
    def live():
        assert obs.star(g,child,None) and g.read(child+'.oIntangibleTimer')==0
    def prefix(last):
        g.load_state(peak)
        for i in range(6705,last+1):
            tick(g,path[i],True)
        live()

    trace,results=[],[]
    def track(branch,i,pad,held=True):
        tick(g,pad,held)
        p=observe(g,s)
        assert p['act'] not in STAR and 'child' in p['events']
        live()
        r={k:p[k] for k in ('action','floor','x','y','z','speed','vy','yaw')}
        check=test(*rd('pos'))
        assert not check['overlap']
        trace.append(dict(branch=branch,sample=i,heldA=int(held),buttonsWithoutA=pad[0],
             stickX=pad[1],stickY=pad[2],**r,distance=check['distance'],inSquare=check['square']))
        return p

    # Do not take the backward rollout. Carry the dive slide beyond the deck.
    prefix(7092)
    for i in range(7093,7125):
        p=track('edge',i,steer(0))
    assert p['act']==FALL and p['y']==-4484 and p['vy']==0
    edge=g.save_state()
    for delay in range(9):
        g.load_state(edge)
        for i in range(7125,7149):
            pressed=i==7125+delay and delay!=8
            p=track('inward' if delay==8 else 'Z+'+str(delay),i,
                    steer(-32768,Z if pressed else 0))
            if pressed:
                assert p['act']==POUND
        group=trace[-24:]
        print(group[0]['branch'],max(t['y'] for t in group),min(t['distance'] for t in group))

    # Walk, crawl, punch, kick or turn around after the stair interrupts B.
    # All branches preserve A or release it once after the rising landing.
    prefix(7058)
    entries=[]
    for i in range(7059,7084):
        old=g.save_state()
        tick(g,steer(0,B),True)
        if rd('action')==0xC000232 and rd('vel')[1]==26:
            entries.append(i)
            g.load_state(old)
            track('stair',i,steer(0,B))
            land=g.save_state()
            for held in (True,False):
                outcomes=Counter()
                for mask,yaw in product(range(8),[None]+list(range(-32768,32768,2048))):
                    g.load_state(land)
                    key=(B if mask&1 else 0)|(Z if mask&2 else 0)|(8 if mask&4 else 0)
                    pad=(key,0,0) if yaw is None else steer(yaw,key)
                    tick(g,pad,held)
                    a=rd('action')
                    outcomes[obs.names.get(a,str(a)),rd('vel')[1]]+=1
                    assert a not in STAR and a!=FALL
                for (act,vy),count in sorted(outcomes.items()):
                    results.append(dict(landing=i,heldA=int(held),nextAction=act,vy=vy,count=count))
        g.load_state(old)
        tick(g,path[i],True)
    print('rising landings',entries,'next actions',sorted({(r['nextAction'],r['vy']) for r in results}))
    assert entries==[7067,7070,7072,7075]

    # Try clipping the upper stair at each side, then punch with A up.
    # Never re-press A. On the control branch keep it held for the kick.
    prefix(7029)
    turn=g.save_state()
    corners=[]
    for side in (-1,1):
        for shift in range(1808,2465,16):
            g.load_state(turn)
            for i in range(7030,7075):
                tick(g,steer(side*shift),True)
            for i in range(7075,7079):
                save=g.save_state()
                for lateral in (-1,0,1):
                    g.load_state(save)
                    tick(g,steer(16384*lateral,B),True)
                    if rd('action')!=0xC000232 or rd('pos')[1]!=-4484 or rd('vel')[1]!=26:
                        continue
                    x,_,z=rd('pos')
                    tick(g,CENTER,False)
                    tick(g,(B,0,0),False)
                    a=rd('action')
                    for j in range(1,11):
                        tick(g,CENTER,False)
                        if rd('action')!=a:break
                    live()
                    corners.append(dict(approach=side*shift,roll=i,lateral=lateral,x=x,z=z,
                                        punch=obs.names[a],wait=j,nextAction=obs.names[rd('action')],
                                        y=rd('pos')[1],vy=rd('vel')[1]))
                g.load_state(save)
                tick(g,steer(side*shift),True)
    rising=[t for t in corners if t['nextAction']=='freefall' and t['vy']>0]
    print('corner attempts',2*len(range(1808,2465,16))*4*3,'stored',len(corners),
          'rising',len(rising),Counter(t['x']<-6385 for t in rising))
    assert rising
    for release in (True,False):
        prefix(7029)
        for i in range(7030,7076):
            track('west-'+str(release),i,steer(-2256))
        track('west-'+str(release),7076,steer(-16384,B))
        branch='punch' if release else 'kick'
        track(branch,7077,CENTER,not release)
        track(branch,7078,(B,0,0),not release)
        for i in range(7079,7108):
            q=track(branch,i,(Z if i==7085 else 0,0,0),not release)
            if i==7084:
                print(branch,'before Z',q['x'],q['y'],q['z'],q['vy'],q['action'],trace[-1]['distance'])
            if i==7085 and release:
                assert q['act']==POUND
        print(branch,'peak',max(t['y'] for t in trace if t['branch']==branch))

    # Test fresh Z after 3..11 completed rising/freefall movements,
    # each from its own unedited input history. On a parallel branch
    # try a dive on that input, allowing for its extra forward speed.
    shots=[]
    for entry in rising:
        g.load_state(turn)
        for i in range(7030,entry['roll']):
            tick(g,steer(entry['approach']),True)
        tick(g,steer(16384*entry['lateral'],B),True)
        tick(g,CENTER,False)
        tick(g,(B,0,0),False)
        launch=g.save_state()
        for yaw in range(-32768,32768,1024):
            g.load_state(launch)
            for n in range(1,12):
                tick(g,steer(yaw),False)
                if rd('action')!=FALL:
                    break
                if n<3:continue
                x,y,z=rd('pos')
                if y< -4435:continue
                before=g.save_state()
                tick(g,(Z,0,0),False)
                assert rd('action')==POUND
                top=rd('pos')[1]
                for _ in range(9):
                    tick(g,CENTER,False)
                    assert rd('action')==POUND
                    top=max(top,rd('pos')[1])
                    assert not test(*rd('pos'))['overlap']
                live()
                g.load_state(before)
                dive=y
                for k in range(12):
                    tick(g,steer(yaw,B if k==0 else 0),False)
                    assert rd('action') not in STAR
                    dive=max(dive,rd('pos')[1])
                    assert not test(*rd('pos'))['overlap']
                live()
                shots.append(dict(approach=entry['approach'],yaw=yaw,n=n,x=x,y=y,z=z,
                                  distance=test(x,y,z)['distance'],top=top,dive=dive))
                g.load_state(before)
    print('Z and dive pairs',len(shots),'nearest',min(shots,key=lambda q:q['distance']),
          'max dive Y',max(t['dive'] for t in shots))
    # Store the closest pre-Z poll per approach and timing.
    short=[]
    for approach,n in sorted({(t['approach'],t['n']) for t in shots}):
        part=[t for t in shots if t['approach']==approach and t['n']==n]
        short.append(dict(**min(part,key=lambda t:t['distance']),tested=len(part),
                          bestDive=max(t['dive'] for t in part)))

    # Vary approach, turn through 1585 and change timing on the stairs.
    # Use raw, full-strength controller directions. Count air before the
    # first visit to deck height in the finish room separately.
    overall=[]
    for a,b,c in product(range(-8192,8193,2048),range(-8192,8193,2048),
                         (0,-8192,8192,-16384,16384,32768)):
        g.load_state(peak)
        deck=air=fall=over=0
        high=best=None
        for i in range(6705,6905):
            tick(g,steer(a if i<6760 else b if i<6816 else c),True)
            x,y,z=rd('pos')
            act=rd('action')
            if act in STAR:
                raise AssertionError((i,a,b,c,act,rd('usedObj')==g.address(child)))
            if not deck and z>=5320 and y==-4484:
                deck=i
            if not air and act&0x800:
                air=i
            if not fall and act==FALL:
                fall=i
            if abs(x+6385)<118 and abs(z-5770)<118:
                check=test(x,y,z)
                assert not check['overlap']
                if check['distance']<117:
                    high=y if high is None else max(y,high)
                    if act==FALL:
                        best=y if best is None else max(y,best)
                    over+=1
        live()
        overall.append(dict(firstYaw=a,secondYaw=b,finalYaw=c,deck=deck,air=air,freefall=fall,
                            inDisk=over,highestY=high,highestFreefall=best))
    print('plans',len(overall),'visited deck',sum(bool(t['deck']) for t in overall),
          'air before deck',sum(bool(t['air'] and (not t['deck'] or t['air']<t['deck'])) for t in overall),
          'air anywhere',sum(bool(t['air']) for t in overall),
          'freefall',sum(bool(t['freefall']) for t in overall),
          'disk',sum(bool(t['inDisk']) for t in overall),
          'disk heights',set(r['highestY'] for r in overall),'freefall in disk',set(r['highestFreefall'] for r in overall))
    for name,rows in [('edge',trace),('stairs',results),('steering',overall),
                      ('corners',corners),('shots',short)]:
        f=HERE/('return_freefall_'+name+'.csv')
        if record:
            write(f,rows)
        with f.open(newline='') as source:
            assert list(csv.DictReader(source))==[{k:'' if v is None else str(v) for k,v in r.items()} for r in rows]


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie',type=Path)
    parser.add_argument('--record',action='store_true')
    args=parser.parse_args()
    replay(args.movie,args.record)

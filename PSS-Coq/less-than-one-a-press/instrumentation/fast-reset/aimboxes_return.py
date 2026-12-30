"""Replay the earlier 982 projection independently of the supplied 1601 line."""
from pathlib import Path
from collections import Counter
import csv
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from pin_land_jp import S, OPEN, frame, CENTER
from controller_starts import tick, MOVE, UP
from controller_transitions import alternatives, MOTION
from aimboxes_check import f32
from aimboxes_jp import cell, FIELDS

def archive():
    raw=Path('build/pss-tyler')
    prefix=(raw/'drop-direction/paths').read_text().splitlines()
    early=(raw/'air1044/starts').read_text().splitlines()
    basic=S['paths']()
    with (HERE/'aimfast.csv').open() as f:
        for r in csv.DictReader(f):
            b,k,t=map(int,(r['batch'],r['id'],r['sample']))
            if b:
                a=list(map(int,prefix[b-13].split()[1:]))
                seq=[tuple(a[i:i+3]) for i in range(0,len(a),3)]
                seq.extend([(UP,k//256-128,k%256-128),MOVE])
            else:
                a=early[k-1].split()
                n,x,y,u,v=map(int,a[2:7])
                seq=list(basic[a[1]])
                seq[n-3585]=(seq[n-3585][0],x,y)
                seq[-2]=(UP,u,v)
            explicit=dict(enumerate(seq,3585))
            yield b,k,t,explicit,tuple(f32(r[name]) for name in FIELDS)

def route(g,s,root,held,seq,t,verbose):
    g.load_state(root)
    history={}
    old=0
    for n in range(3585,t+3):
        p=frame(g,s,seq.get(n,CENTER),held)
        if p is None:
            break
        history[n]=p
        if verbose and (n in (3613,3614) or p['speed']*old<0 or n>=t-1):
            print(n,p['action'],tuple(p[k] for k in FIELDS),p['pushes'],p['first'],p['request'],flush=True)
        old=p['speed']
    return history

def test_line(g,s,root,held,seq,t,target):
    hist=route(g,s,root,held,seq,t,True)
    p=hist[t]
    print('nearest exact',tuple(p[k] for k in FIELDS)==target)
    g.load_state(root)
    count=Counter()
    for n in range(3585,t+1):
        pad=seq.get(n,CENTER)
        if n>=3601:
            point=g.save_state()
            for _,_,variation in alternatives(pad):
                g.load_state(point)
                tag='early' if n<=3614 else 'late'
                count[tag,'trials']+=1
                changes=set()
                # Keep the untouched suffix. Follow the alternative into
                # the corner, including the two polls after the near pass.
                for m in range(n,t+3):
                    q=variation[m-n] if m-n<len(variation) else seq.get(m,CENTER)
                    state=frame(g,s,q,held)
                    if state is None:
                        break
                    if m<n+5 and any(state[k]!=hist[m][k] for k in MOTION):
                        changes.add('motion')
                    if m<n+5 and state['yaw']!=hist[m]['yaw'] and abs(state['speed'])>=291.264:
                        changes.add('fast_yaw')
                    if m<n+5 and state['action']!=hist[m]['action']:
                        changes.add('action')
                    if state['floor'] in (1220,1541) and state['speed']>=291.264:
                        changes.add('fast_road')
                        if -23920<=state['yaw']<=-22896:
                            changes.add('aimed_on_road')
                        if cell(state['floor'],state['x'],state['z']):
                            changes.add('fast_in_box')
                            if state['action']=='butt slide':
                                changes.add('slide_in_box')
                    if 'pickup' in state['events']:
                        changes.add('pickup')
                for event in changes:
                    count[tag,event]+=1
            g.load_state(point)
        tick(g,pad,held)
    print('alternatives',sorted(count.items()),flush=True)

def representatives(rows):
    # One controller line per archive batch, including the closest pair.
    for b in sorted({v[0] for v in rows}):
        yield next(v for v in rows if v[0]==b and (b!=350 or v[1]==35678))

def prefixes(rows):
    with (HERE/'aimboxes982.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(('batch','id','arrival','sample','buttons_without_a','x','y'))
        for b,k,t,seq,_ in representatives(rows):
            for n,pad in seq.items():
                w.writerow((b,k,t,n,*pad))

def early(g,s,root,held):
    groups={}
    with (HERE/'aimboxes982.csv').open() as f:
        for row in list(csv.reader(f))[1:]:
            b,k,t,n,*p=map(int,row)
            groups.setdefault((b,k,t),{})[n]=tuple(p)
    assert len(groups)==6
    for (b,k,t),seq in groups.items():
        # Vary each update from the end of the charge through the C-up poll.
        cut=max(seq)-1
        assert seq[cut][0]==UP and seq[cut+1]==MOVE
        hist=route(g,s,root,held,seq,t,False)
        assert hist[t]['yaw']==-4196 and hist[t]['action']=='decelerating'
        g.load_state(root)
        count=Counter()
        for n in range(3585,cut+1):
            point=g.save_state()
            for family,name,pads in alternatives(seq[n]):
                g.load_state(point)
                count['trials']+=1
                seen=set()
                for m in range(n,t+3):
                    pad=pads[m-n] if m-n<len(pads) else seq.get(m,CENTER)
                    tick(g,pad,held)
                    if g.read('gCurrLevelNum')!=27 or g.read('gCurrentArea').is_null():
                        seen.add('left_level')
                        break
                    if n+5<=m<3668:
                        continue
                    speed=g.read('gMarioState.forwardVel')
                    yaw=g.read('gMarioState.faceAngle[1]')
                    if m<n+5 and abs(speed)>=291.264 and yaw!=hist[m]['yaw']:
                        seen.add('turned')
                    if m<3668 or speed<291.264:
                        continue
                    floor=s.get(g.read('gMarioState.floor'))
                    if floor not in (1541,1220):
                        continue
                    seen.add('road')
                    x,y,z=g.read('gMarioState.pos')
                    if cell(floor,x,z):
                        seen.add('in_box')
                    act=g.read('gMarioState.action')
                    if -23920<=yaw<=-22896 or act==0x00840452:  # ACT_BUTT_SLIDE
                        print('candidate',b,k,n,family,name,m,(x,y,z,speed,yaw,floor),act,flush=True)
                        seen.add('aim_or_slide')
                count.update(seen)
            g.load_state(point)
            tick(g,seq[n],held)
        print('early',held,b,k,cut,count,flush=True)

def main():
    if '--export' in sys.argv:
        prefixes(list(archive()))
        return
    if '--early' in sys.argv:
        for held in (True,False):
            g,s=S['start'](OPEN,held)
            early(g,s,g.save_state(),held)
        return
    rows=list(archive())
    assert len(rows)==855
    test=next(v for v in rows if v[:2]==(350,35678))
    for held in (True,False):
        g,s=S['start'](OPEN,held)
        root=g.save_state()
        print('held',held,flush=True)
        _,_,t,seq,goal=test
        test_line(g,s,root,held,seq,t,goal)
        if '--all' not in sys.argv:
            continue
        summary=Counter()
        unique=set()
        speeds=[]
        for b,k,t,seq,goal in rows:
            g.load_state(root)
            for n in range(3585,t-9):
                tick(g,seq.get(n,CENTER),held)
            exit_state=frame(g,s,CENTER,held)
            assert exit_state['yaw']==-4196 and 1188 in exit_state['pushes']
            speeds.append(exit_state['speed'])
            for n in range(t-8,t):
                tick(g,CENTER,held)
            p=frame(g,s,seq.get(t,CENTER),held)
            if p is None:
                summary['absent']+=1
                continue
            actual=tuple(p[f] for f in FIELDS)
            summary['matched' if actual==goal else 'different']+=1
            if cell(p['floor'],p['x'],p['z']):
                summary[p['action'],p['yaw'],p['first'],p['request']]+=1
                unique.add(actual[:3])
        print('archive',held,summary,len(unique),flush=True)
        print('1188 speeds',min(speeds),max(speeds),flush=True)
        assert summary['matched']==855 and len(unique)==316
        assert summary['decelerating',-4196,True,True]==855
if __name__=='__main__':
    main()

"""Controller flight schedules after positive-speed 982 drops.

Replay extrema of previously archived prefixes from the PSS window with
Kieran's opening. Only controller inputs change in the level. Keep A held.
"""
from collections import Counter, defaultdict
import json
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from fresh_fall import arrive,course,tick,check_a,B,Z,CENTER,MOVE,_driver,plans
from late1509 import schedule
from controller_observe import observe
from bidirectional_forward import run_suffix

BASE=Path('build/pss-tyler')
SOURCES={'fast1001/rows','angled-downhill/gen.starts','angled-downhill/all.starts',
         'access1181/fresh','join1041/fresh','walk1205/aim','walk1205/other','side1026/walk'}

def selections():
    groups=defaultdict(list)
    rows=json.loads((BASE/'highLipLand/screen.json').read_bytes())['drops']
    for i,d in enumerate(rows):
        if d['start']['speed']>303 and d['file'] in SOURCES:
            groups[d['old'],d['wall']].append(i)
    for group,items in sorted(groups.items()):
        picked=sorted({op(items,key=lambda i:rows[i]['start'][k]) for k in ('x','y','z','yaw','speed')
                       for op in (min,max)})
        print(group,'available',len(items),'picked',picked,flush=True)
        for i in picked:
            yield group,i,rows[i]

def controls(d):
    if d['file']=='fast1001/rows':
        name,_,index=d['seed']
        with (BASE/(name+'.jsonl')).open() as f:
            data=next(line for i,line in enumerate(f) if i==int(index))
        return list(map(tuple,json.loads(data)))+[MOVE]
    if d['file']=='side1026/walk':
        cam,x,y,u,v=map(int,d['seed'][2:7])
        pads=_driver()['S']['paths']()['fast44'][:40]+[(0,x,y),(8,u,v),MOVE]
        if cam:pads[cam-3585]=(2,*pads[cam-3585][1:])
        return pads
    return list(schedule(d))

def control(movie):
    key,n,pads=next(r for r in plans() if r[0]=="7380")
    g,s,p=arrive(movie,pads,n)
    assert p['action']=='freefall'
    for i in range(29):
        tick(g,course(g,32768 if i<3 else 49152),True)
        check_a(g,True)
    p=observe(g,s)
    assert p['action']=='freefall land' and p['floor']==984
    cp=g.save_state()
    rows=list(run_suffix(g,s,True,n+30,[CENTER,CENTER],True))
    q=rows[0]
    assert q['slide']['fresh'] and q['slide']['launch'] and not q['slide']['reset']
    assert q['speed']==225.54135131835938
    turns=[]
    for angle in (49152,16384):
        g.load_state(cp)
        tick(g,CENTER,True)
        check_a(g,True)
        tick(g,course(g,angle),True)
        check_a(g,True)
        r=observe(g,s)
        turns.append((r['action'],r['yaw'],r['speed']))
    assert all(a=='butt slide air' for a,_,_ in turns) and turns[0][1]!=turns[1][1]
    print('control',key,q['speed'],q['yaw'],turns,flush=True)

def survey(movie,width):
    control(movie)
    assert 0<width<=65536 and 65536%width==0
    angles=[-1]+list(range(0,65536,65536//width))
    stats=defaultdict(Counter)
    highest={}
    for group,index,d in selections():
        g,s,p=arrive(movie,controls(d),d['sample'])
        assert p['action']=='freefall' and all(p[k]==v for k,v in d['start'].items()),(index,p,d)
        cp=g.save_state()
        hist=stats[group]
        hist['prefix']+=1
        trials=[(a,b,0) for a in angles for b in angles]
        trials.extend([(-1,-1,k) for k in (B,Z)])
        for a,b,button in trials:
            g.load_state(cp)
            for t in range(1,50):
                pad=(button,0,0) if button and t==1 else course(g,a if t<=3 else b)
                tick(g,pad,True)
                check_a(g,True)
                m=g.read('gMarioState.action')
                if m!=p['act'] or g.read('gMarioState.pos[1]')<-4590:break
            q=observe(g,s)
            hist[q['action']]+=1
            key=group,q['action']
            if key not in highest or q['speed']>highest[key][0]:
                highest[key]=(q['speed'],index,a,b,t,q['floor'],q['x'],q['y'],q['z'])
            if q['action']=='freefall land':
                ground=g.save_state()
                for r in angles:
                    g.load_state(ground)
                    seq=[course(g,r),CENTER]
                    trace=list(run_suffix(g,s,True,d['sample']+t+1,seq,True))
                    for e in trace:
                        hist['first']+=e['slide']['fresh']
                        if e['action']=='butt slide air':
                            hist['air slide']+=1
                            print('relaunch',index,a,b,t,r,e['speed'],e['floor'],flush=True)
            elif q['action']=='backward air kb':
                tick(g,CENTER,True)
                check_a(g,True)
                hist['next at -16']+=g.read('gMarioState.forwardVel')==-16
        print('checked',index,hist,flush=True)
    for group,h in stats.items():print('summary',group,h)
    for key,r in highest.items():print('peak',key,r)

if __name__=='__main__':
    survey(Path(sys.argv[1]),int(sys.argv[2]))

"""Look for a fresh takeoff after the grounding that ends an earlier bounce.

First run early_skip_family.py, then pass the same movie and output directory.
Append direct to start from first landings that did not bounce.
Compare fixed stick schedules at each landing, keeping the A history intact.
"""
import json
import sys
from collections import Counter
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from early_skip import AIR, SLIDE, prefix, tick, aim, summary, step
from early_skip_family import limit
from controller_transitions import alternatives


def survey(movie,out,direct=False):
    histories = json.loads((out/('direct.json' if direct else 'ground.json')).read_text())
    g,s = prefix(movie,True,-18,-6)
    root = g.save_state()
    records = {}
    turns = Counter()
    top = {}
    totals,counts,origins,targets,byaction = (Counter() for _ in range(5))
    def offer(tag,score):
        if tag not in records or score>records[tag]['score']:
            records[tag]=dict(score=score,first=first,release=release,
                              origin=old,launch=launch,n=n,floor=floor,act=act,
                              state=summary(g),vel=list(g.read('gMarioState.vel')),
                              pads=pads+rest)
    for idx,(first,release,pads) in enumerate(histories):
        g.load_state(root)
        held = release is None
        for n,pad in enumerate(pads,521):
            tick(g,pad,held or n<release)
        act=g.read('gMarioState.action')
        assert act==SLIDE and first==s.get(g.read('gMarioState.floor'))
        cp=g.save_state()
        start=521+len(pads)
        plans=[([],a,b) for a in range(-32768,32768,4096) for b in (8192,-8192)]
        plans.extend((seq,8192,8192) for _,_,seq in alternatives(aim(g,8192)))
        for seq,a,b in plans:
            g.load_state(cp)
            rest=[]
            floor=first
            counts[first]+=1
            totals['trials']+=1
            for n in range(start,start+18):
                old=floor
                j=n-start
                pad=seq[j] if j<len(seq) else aim(g,a if j<5 else b)
                rest.append(pad)
                tick(g,pad,held)
                act=g.read('gMarioState.action')
                floor=s.get(g.read('gMarioState.floor'))
                if act!=SLIDE:break
            byaction[act]+=1
            if act!=AIR:continue
            launch=[n,*summary(g)]
            totals['air']+=1
            origins[first,old,floor]+=1
            v=g.read('gMarioState.forwardVel')
            vx,_,vz=g.read('gMarioState.vel')
            offer('speed',abs(v))
            top[old]=max(top.get(old,0),abs(v))
            if vx<0 and vz>0:
                totals['turned at takeoff']+=1
                offer('launch turn',vz-vx)
            ceiling=limit(launch)
            if ceiling is not None and ceiling<5400:
                totals['short']+=1
            fly=g.save_state()
            ground=rest[:]
            for turn in (-16384,0,8192,16384):
                g.load_state(fly)
                rest=ground[:]
                seen=set()
                for n in range(launch[0]+1,launch[0]+41):
                    pad=aim(g,turn)
                    rest.append(pad)
                    tick(g,pad,held)
                    act=g.read('gMarioState.action')
                    floor=s.get(g.read('gMarioState.floor'))
                    vx,vy,vz=g.read('gMarioState.vel')
                    if act!=AIR:
                        targets[old,act,floor]+=1
                        if act==SLIDE and vx<0 and vz>0:
                            seen.add('useful landing')
                            offer('landing',vz-vx)
                        break
                    if vy>0:
                        seen.add('bounce')
                        offer('bounce',vy)
                    if vx<0 and vz>0:
                        seen.add('air turn')
                        offer('air turn',vz-vx)
                        offer('downhill',vz)
                else:
                    seen.add('unfinished')
                totals.update(seen)
                turns.update((old,t) for t in seen)
        if idx%32==0:print('progress',idx,len(histories),dict(totals),flush=True)
    print('trials',dict(counts),'outcomes',dict(byaction))
    print('fresh from',dict(origins))
    print('landing',dict(targets))
    print('turns by origin',dict(turns),'top',top)
    print('total',dict(totals))
    (out/('direct-returns.json' if direct else 'returns.json')).write_text(json.dumps(records))
    for tag,t in records.items():
        print('winner',tag,{k:v for k,v in t.items() if k!='pads'})
        g.load_state(root)
        for n,pad in enumerate(t['pads'],521):
            p=step(g,s,pad,t['release'] is None or n<t['release'])
            assert p and 894 not in p['pushes']
            if n>=t['launch'][0]-5:
                print(n,p['action'],p['floor'],summary(g),p['pushes'])
        assert n==t['n'] and summary(g)==t['state'] and p['floor']==t['floor']


if __name__=='__main__':
    survey(Path(sys.argv[1]),Path(sys.argv[2]),'direct' in sys.argv)

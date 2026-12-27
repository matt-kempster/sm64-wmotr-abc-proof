"""Rerun fixed JP ground approaches and measure wall push sums over every air leg."""
import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0, str(Path(__file__).resolve().parent))
from walls_skip import line, aim, step, tick, FLY, SLIDE, LINES, parse, checks, SIZE, ADD, ZERO, summary

def departures(movie):
    g,s=line(movie,True)
    root=g.save_state()
    wall={i:s.get(g.address(f'sSurfacePool[{i}]')) for i in range(1126)}
    for name,n in [('western',564),('fast',562),('lift',561),('close',556),('launch',556)]:
        g.load_state(root)
        for i,d in enumerate(LINES[name][:n-525],525):
            tick(g,aim(g,d),True)
        assert i==n-1 and g.read('gMarioState.action')==SLIDE
        cp=g.save_state()
        stats=Counter()
        touched=Counter()
        winners={}
        for ground in range(-32768,32768,1024):
            g.load_state(cp)
            p=step(g,s,aim(g,ground),True)
            if p['act']!=FLY:
                stats['did not take off']+=1
                continue
            st=g.save_state()
            certified=checks(p)
            stats['inside' if certified else 'outside']+=1
            for turn in range(-32768,32768,1024):
                g.load_state(st)
                contact=set()
                net=ZERO
                dx=dz=0
                for k in range(1,26):
                    tick(g,aim(g,turn),True)
                    act=g.read('gMarioState.action')
                    kind,q,groups=parse(g,wall)
                    assert kind==1
                    vx,vy,vz=g.read('gMarioState.vel')
                    dx+=q*vx/4
                    dz+=q*vz/4
                    for _,chain in groups:
                        for j,v in chain:
                            contact.add(j)
                            net=ADD(net,v)
                    if act!=FLY or vy>0:
                        floor=s.get(g.read('gMarioState.floor'))
                        stats[(act,floor,vy>0)]+=1
                        stats['flights']+=1
                        touched.update(contact)
                        if contact:stats['contact']+=1
                        x,y,z=g.read('gMarioState.pos')
                        deviation=(x-p['x']-dx,z-p['z']-dz)
                        if act in (FLY,SLIDE):
                            assert SIZE((net[0]-deviation[0],net[1]-deviation[1]))<.1,(name,n,net,deviation)
                            for label,d in [('net',net),('deviation',deviation)]:
                                if SIZE(d)>30:stats[label+' >30']+=1
                                if label not in winners or SIZE(d)>winners[label][0]:
                                    winners[label]=SIZE(d),ground,turn,k,sorted(contact),d
                        break
                else:
                    stats['unfinished']+=1
        print('RESULT',name,n,stats,'contact wall counts',touched,'maxima',winners,flush=True)

if __name__=='__main__':
    departures(Path(sys.argv[1]))

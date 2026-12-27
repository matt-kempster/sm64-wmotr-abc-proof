"""Large corrections near 903, from each branch to the first action change.

Following the 530 bounce, all three prefixes share (+44.565,-0.256)
of correction on 1050 and 1048 in 531..533. Count only later pushes here.
The second aim starts at 547. End each comparison with neutral stick.
"""
import sys
from collections import Counter, defaultdict
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from walls_skip import LINES, ZERO, ADD, SIZE, FLY, SLIDE, parse, line, aim, tick, step


def survey(movie):
    g,s=line(movie,True)
    wall={i:s.get(g.address(f'sSurfacePool[{i}]')) for i in range(1126)}
    root=g.save_state()
    stats=Counter()
    walls=Counter()
    best={}
    for n in (533,539,544):
        g.load_state(root)
        prefix=[]
        for i,d in enumerate(LINES['outside'][:n-524],525):
            cmd=aim(g,d)
            prefix.append(cmd)
            tick(g,cmd,True)
            if i>533:
                assert not parse(g,wall)[2]
        assert g.read('gMarioState.action')==FLY
        st=g.save_state()
        for d in range(-32768,32768,2048):
            for e in range(-32768,32768,2048):
                g.load_state(st)
                ledger=defaultdict(lambda: ZERO)
                net=ZERO
                pads=prefix[:]
                large=set()
                linked=set()
                def offer(label,measure):
                    if label not in best or measure>best[label][0]:
                        best[label]=(measure,n,d,e,k,dict(ledger),net,pads[:])
                for k in range(n+1,571):
                    cmd=aim(g,d if k<547 else e)
                    pads.append(cmd)
                    tick(g,cmd,True)
                    act=g.read('gMarioState.action')
                    kind,q,groups=parse(g,wall)
                    if kind!=1:
                        stats['other']+=1
                        break
                    for _,chain in groups:
                        query=ZERO
                        for j,v in chain:
                            net=ADD(net,v)
                            query=ADD(query,v)
                            ledger[j]=ADD(ledger[j],v)
                            if SIZE(v)>30:large.add(j)
                            offer('single',SIZE(v))
                        if SIZE(query)>30:linked.add(tuple(j for j,_ in chain))
                        offer('query',SIZE(query))
                    if act!=FLY:
                        stats['finished']+=1
                        stats[hex(act)]+=1
                        stats.update(('single >30',j) for j in large)
                        stats.update(('query >30',js) for js in linked)
                        if SIZE(net)>30:
                            stats['over30']+=1
                            walls.update(j for j,v in ledger.items() if SIZE(v)>30)
                            if act==SLIDE:
                                stats['survive30']+=1
                                offer('survive30',SIZE(net))
                        if 903 in ledger:
                            stats['903']+=1
                            if SIZE(ledger[903])>30:
                                stats['903 over30']+=1
                                stats['903 over30',hex(act)]+=1
                                offer('903 '+hex(act),SIZE(ledger[903]))
                                if act==SLIDE:
                                    stats['903 survive30']+=1
                                    offer('903 survive30',SIZE(ledger[903]))
                                    offer('903 land '+str(s.get(g.read('gMarioState.floor'))),SIZE(net))
                            offer('903',SIZE(ledger[903]))
                        break
                else:stats['unfinished']+=1
        print('series',n,stats,walls,flush=True)
    for tag,info in best.items():
        print('best',tag,info[:-1],flush=True)
    return best


def follow(movie,best):
    for held in (True,False):
        g,s=line(movie,held)
        root=g.save_state()
        for tag,info in best.items():
            if tag.startswith('903 land'):continue
            g.load_state(root)
            pads=info[-1]
            events=set()
            for n in range(525,625):
                cmd=pads[n-525] if n-525<len(pads) else (0,0,0)
                p=step(g,s,cmd,held)
                if p is None:break
                events.update(set(p['events'])&{'box','child','pair','pickup'})
                if n in (info[4],info[4]+10,info[4]+25):
                    print('replay',tag,held,n,p['action'],p['floor'],p['speed'],p['x'],p['y'],p['z'],p['pushes'])
                if tag=='single' and n==info[4]:
                    print('movement walls',[(ev['surface'],ev['from'],ev['to'])
                          for ev in g.frame_log() if ev['type']=='FLT_WALL_PUSH'])
            print('events',tag,held,n,events)


if __name__=='__main__':
    movie=Path(sys.argv[1])
    follow(movie,survey(movie))

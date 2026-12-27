"""Check one-bounce travel and compare release timing across all early bounces.

Use fast44.m64 and an existing output directory. The controller comparisons
share the same raw post-bounce sticks for every A history per approach.
"""
import json
import sys
from fractions import Fraction as Q
from collections import Counter
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from early_skip import AIR, SLIDE, LINE, prefix, tick, aim, summary, search, step


def limit(state):
    """SkipDistance.short: upper Z, including a 500-unit correction."""
    _, x, y, z, yaw, v, vy = map(Q, state)
    if vy or v < 40 or y < -7315:
        return None
    t = (y+7315)/75
    return z + 500 + v*t + Q(2,25)*t*(t+1)


def survey(movie, out, count):
    lifts, bounces = [], []
    direct = {}
    ground_counts = Counter()
    def store(event, i, orig, launch, info):
        if event == 'launch':
            lifts.append((i,orig,launch))
        elif event == 'landing':
            end,floor,plan,(x,y,z,yaw,v,vy) = info
            ground_counts[floor]+=1
            for metric,score in enumerate((x,-x,y,z,-z,abs(v),yaw,-yaw)):
                key=(floor,metric)
                if key not in direct or score>direct[key][0]:
                    direct[key]=(score,(floor,tuple(plan)))
        else:
            bounces.append((i,orig,launch,info))
    search(movie,count,out/'clean.json',True,store)
    rows = [(limit(l),i,f,l) for i,f,l in lifts]
    accepted = [row for row in rows if row[0] is not None and row[0] < 5400]
    print('bounds',len(accepted),'of',len(rows),'unique launch states',len(set(l for _,_,l in lifts)))
    # Holding each position fixed, what speed would saturate this bound?
    needs=[]
    for ceiling,i,f,state in accepted:
        t=(Q(state[2])+7315)/75
        if t>0:
            delta=(5400-ceiling)/t
            needs.append((Q(state[5])+delta,delta,i,f))
    if needs:
        for metric,idx in [('minimum threshold',0),('minimum deficit',1)]:
            v,d,i,f=min(needs,key=lambda item:item[idx])
            print(metric,'required',float(v),'deficit',float(d),'trial',i,'origin',f)
    for floor in sorted(set(f for _,f,_ in lifts)):
        r = [t for t in accepted if t[2]==floor]
        if r:
            ceiling,i,_,state = max(r)
            print('bound',floor,len(r),'upper Z',float(ceiling),'trial',i,state)
    print('bounces',Counter(t[3][1] for t in bounces),flush=True)
    g,s = prefix(movie,True,-18,-6)
    root = g.save_state()
    # First contacts with no rebound. Take independent extremes per floor.
    initial = {}
    for first,plan in dict.fromkeys(t[1] for t in direct.values()):
        g.load_state(root)
        pads = []
        for n,d in enumerate(plan,521):
            pad = LINE[n-521] if n<=524 else aim(g,d)
            tick(g,pad,True)
            pads.append(tuple(pad))
        assert s[g.read('gMarioState.floor')]==first and g.read('gMarioState.action')==SLIDE
        initial[tuple(pads)]=(first,None,pads)
    print('first landings',ground_counts,'representatives',len(initial))
    (out/'direct.json').write_text(json.dumps(list(initial.values())))
    # Many search plans become identical before the bounce.
    by_pads = {}
    for i,f,l,(end,b,plan) in bounces:
        g.load_state(root)
        pads = []
        for n,d in enumerate(plan,521):
            pad = LINE[n-521] if n<=524 else aim(g,d)
            tick(g,pad,True)
            pads.append(tuple(pad))
        assert n==end and s[g.read('gMarioState.floor')]==b and summary(g)[5]>0
        by_pads.setdefault(tuple(pads),(i,f,l,b))
    print('distinct raw histories',len(by_pads),flush=True)
    counts,landings,best = Counter(),Counter(),{}
    reps = {}
    fresh = Counter()
    def offer(tag,score):
        if tag not in best or score>best[tag]['score']:
            best[tag]=dict(score=score,trial=i,origin=f,launch=l,bounce=b,end=end,
                           release=release,heading=d,sample=n,state=summary(g),
                           floor=floor,vel=[vx,vy,vz],pads=pads+tuple(after[:k]))
    for pads,(i,f,l,b) in by_pads.items():
        g.load_state(root)
        for pad in pads:
            tick(g,pad,True)
        cp = g.save_state()
        end = 520+len(pads)
        for d in (8192,12288,16384,20480):
            # Record the held line until first landing/exit, use that exact
            # stick sequence on the released line then a fixed last stick.
            after = []
            for lag in (None,1,2,3,4):
                release = end+lag if lag else None
                g.load_state(cp)
                seen = set()
                for k in range(1,41):
                    n=end+k
                    if lag is None:
                        after.append(aim(g,d))
                    elif k>len(after):
                        after.append(after[-1])
                    tick(g,after[k-1],release is None or n<release)
                    act=g.read('gMarioState.action')
                    floor=s.get(g.read('gMarioState.floor'))
                    vx,vy,vz=g.read('gMarioState.vel')
                    useful = vx<0 and vz>0
                    if act==AIR:
                        if useful:
                            seen.add('air turn')
                            offer('air',vz-vx)
                        continue
                    if act!=SLIDE:
                        seen.add('exit')
                        break
                    seen.add('land')
                    landings[lag,floor]+=1
                    first = floor
                    if lag in (None,1):
                        x,y,z,_,v,_=summary(g)
                        for metric,score in enumerate((x,-x,y,z,-z,abs(v),vz-vx)):
                            key=(floor,lag,metric)
                            if key not in reps or score>reps[key][0]:
                                reps[key]=(score,(floor,release,pads+tuple(after[:k])))
                    if useful:
                        seen.add('land turn')
                        offer('land',vz-vx)
                    # Give a grounded turn up to four more updates, using
                    # the same recorded tail (constant once it runs out).
                    for j in range(4):
                        prev=floor
                        k+=1
                        n=end+k
                        if k>len(after):
                            after.append(after[-1])
                        tick(g,after[k-1],release is None or n<release)
                        floor=s.get(g.read('gMarioState.floor'))
                        vx,vy,vz=g.read('gMarioState.vel')
                        act=g.read('gMarioState.action')
                        if act==AIR:
                            fresh[lag,first,prev,floor]+=1
                            seen.add('relaunch')
                            offer('relaunch',vz-vx)
                            break
                        if act!=SLIDE:
                            break
                        if vx<0 and vz>0:
                            seen.add('ground turn')
                            offer('ground',vz-vx)
                    break
                counts.update((lag,x) for x in seen)
    print('fresh',dict(fresh))
    unique = list(dict.fromkeys(t[1] for t in reps.values()))
    print('ground histories',len(unique))
    (out/'ground.json').write_text(json.dumps(unique))
    print('release windows',dict(counts),flush=True)
    print('landings',dict(landings))
    (out/'family.json').write_text(json.dumps(best))
    for tag,t in best.items():
        g.load_state(root)
        for n,pad in enumerate(t['pads'],521):
            p=step(g,s,pad,t['release'] is None or n<t['release'])
            assert p and 894 not in p['pushes']
        assert n==t['sample'] and t['state']==summary(g) and p['floor']==t['floor']
        print('winner',tag,{k:v for k,v in t.items() if k!='pads'})


if __name__=='__main__':
    survey(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]) if len(sys.argv)>3 else 12288)

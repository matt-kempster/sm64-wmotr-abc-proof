"""Branch a fresh Z poll at each high point of both JP return1412 rolls."""
import argparse
import csv
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from return1412 import HERE, MOVES, climb, pads, start, tick, observe, test, write

OUT = HERE/'rollout_exit.csv'


def replay(movie, record=False):
    g,s = start(movie, True)
    root = g.save_state()
    with MOVES.open(newline='') as f:
        steps = {(r['route'],int(r['sample'])):
                 tuple(int(r[k]) for k in ('buttonsWithoutA','stickX','stickY'))
                 for r in csv.DictReader(f)}
    rows = []
    for name, prefix, end, launch, act in [
            ('backward',pads(),6704,7093,16779437),
            ('forward',dict(enumerate(climb(),4411)),6569,6712,16779430)]:
        g.load_state(root)
        for i in range(4411,launch+14):
            tick(g,prefix[i] if i<=end else steps[name,i],True)
            n = i-launch+1
            if n<2:
                continue
            p = observe(g,s)
            x,y,z = (p[k] for k in 'xyz')
            assert 'child' in p['events'] and 'pickup' not in p['events']
            assert g.read('gMarioState.action')==act and y==-4484+n*(32-2*n)
            near = test(x,y,z)
            state = g.save_state()
            seen = off = kept = 0
            # Z plus subsets of B, R, C up/down/left/right. A stays held.
            for b,cam,sx,sy in product((0,0x4000),range(32),(-80,0,80),(-80,0,80)):
                g.load_state(state)
                tick(g,(0x2000|b|cam,sx,sy),True)
                flags = g.read('gMarioState.input')
                seen += bool(flags & 0x8000)
                off += bool(flags & 4)
                kept += g.read('gMarioState.action')==act
            g.load_state(state)
            assert seen==kept==576 and off==(576 if 5<=n<=11 else 0), (name,i,seen,off,kept)
            rows.append(dict(route=name,completed=n,positionSample=i,testSample=i+1,
                             x=x,y=y,z=z,distance=near['distance'],
                             inStartSquare=near['square'] and -4435<=y<=-4096,
                             inStartDisk=near['distance']<117 and -4435<=y<=-4096,
                             zPressed=seen,offFloor=off,sameAction=kept))
        part=[r for r in rows if r['route']==name]
        print(name, {k:sum(r[k] for r in part) for k in
                     ('inStartSquare','inStartDisk','zPressed','offFloor','sameAction')})
    if record:
        write(OUT,rows)
    with OUT.open(newline='') as f:
        assert list(csv.DictReader(f))==[{k:str(v) for k,v in r.items()} for r in rows]


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie',type=Path)
    ap.add_argument('--record',action='store_true')
    args=ap.parse_args()
    replay(args.movie,args.record)

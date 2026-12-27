"""Check the +22 bounce on 1502 with identical JP pads and three A histories.

Supply fast44.m64 and optionally the JSON written by early_skip_verify.py.
The 16 by 16 grid varies the stick only after the confirmed grounded turn.
"""
from pathlib import Path
import json
import sys
from collections import Counter
sys.path.insert(0, str(Path(__file__).resolve().parent))
from early_skip_verify import AIR, SLIDE, prefix, step, tick, aim, sample
from carry544 import LINE

# Raw sticks 525 through 571 of the "bounce1502_exit" witness.
STICKS = [
    (31,118), (28,119), (26,119), (58,108), (59,108), (-94,80),
    (-120,-18), (-110,55), (-101,71), (-101,72), (-103,68), (-88,87),
    (-96,78), (-96,78), (12,121), (16,121), (19,120), (-12,121),
    (-22,120), (-18,120), (-17,120), (-17,120), (-18,120), (-17,120),
    (-29,119), (-29,119), (-17,120), (-17,120), (-17,120), (-17,120),
    (-60,107), (-112,-51), (-111,-54), (-109,-56), (-108,-59), (-107,-61),
    (-106,-63), (-105,-64), (-104,-66), (-103,-67), (-102,-69), (-103,-68),
    (-105,-65), (-117,37), (-116,39), (-116,40), (-115,42)]

def run(movie, pads):
    assert len(pads)==51
    g,s=prefix(movie,True,-18,-6)
    root=g.save_state()
    for release in (572,561,560):
        g.load_state(root)
        for n,cmd in enumerate(pads,521):
            p=step(g,s,cmd,n<release)
            assert 894 not in p['pushes']
            if n==559:
                assert (p['floor'],p['vy'])==(1502,22)
            if n==560:
                assert p['vy']==(5.5 if release==560 else 18)
            if n==567 and release==560:
                assert 1194 in p['pushes'] and p['vz']>0 and p['vx']<0
            if n in (559,560,566,567,571):
                print('release',release,n,sample(p),p['pushes'])
        if release==560:
            assert p['floor']==1490 and p['vx']<0 and p['vz']>0
        else:
            assert p['action']=='backward air kb'
    turn=g.save_state()
    found=Counter()
    winners={}
    for a in range(-32768,32768,4096):
        for b in range(-32768,32768,4096):
            g.load_state(turn)
            seen=set()
            for n in range(572,611):
                pad=aim(g,a if n<584 else b)
                tick(g,pad,False)
                floor=s.get(g.read('gMarioState.floor'))
                act=g.read('gMarioState.action')
                v=g.read('gMarioState.forwardVel')
                if act==AIR or floor==1476:
                    key=('launch' if act==AIR else '1476')
                    seen.add(key)
                    if key not in winners or winners[key][0]<v:
                        winners[key]=(v,a,b,n)
                if act!=SLIDE:
                    seen.add('exit')
                    break
            found.update(seen)
    print('turn sweep',found,winners)
    for key,(_,a,b,end) in winners.items():
        g.load_state(turn)
        for n in range(572,end+1):
            p=step(g,s,aim(g,a if n<584 else b),False)
        print('winner',key,a,b,end,sample(p))
        if key=='1476':
            assert p['act']==SLIDE and p['floor']==1476 and p['speed']>101.75

if __name__=='__main__':
    pads=LINE+[(0,x,y) for x,y in STICKS]
    if len(sys.argv)>2:
        assert list(map(list,pads))==json.loads(Path(sys.argv[2]).read_text())['bounce1502_exit']
    run(Path(sys.argv[1]),pads)

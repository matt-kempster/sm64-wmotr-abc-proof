"""Controller search with a two-poll early release at floor 982."""
import argparse
from pathlib import Path
from random import Random
import runpy

S = runpy.run_path(str(Path(__file__).resolve().parents[1]/'air-1044/starts.py'))
E, TICK = S['E'], S['tick']
N = S['N']
PADS = S['paths']()['via1136']


def early(movie, held):
    g = E['STAGE']['enter_slide'](held)
    for n, p in E['inputs'](E['pads'](movie)[:3580], held):
        E['advance'](g, held, p)
    assert n == 3580
    for p in [(0, -8, -128), (0, 8, -128)]:
        TICK(g, p, held)
    assert g.read('gMarioState.forwardVel') == -400.993011474609375
    return g


def pads(x, a, b, u, v, j=23, q=-59, w=-50):
    path = list(PADS)
    path[:14] = [(0, x, -120)] * 14
    path[18] = (0, a, b)
    path[j-1] = (0, q, w)
    path[27] = (8, u, v)
    return path


def generate(movie, out):
    g = early(movie, True)
    start = g.save_state()
    seen = set()
    with out.open('w') as f:
        for batch, samples in enumerate((480, 1250, 1100)):
            rng = Random(9821192)
            for x in range(-18,-31 if batch==2 else -46,-1):
                g.load_state(start)
                for p in pads(x, 0, 0, 0, 0)[:18]:
                    TICK(g,p)
                pre = g.save_state()
                for i in range(samples):
                    g.load_state(pre)
                    if batch == 2:
                        a,b = rng.randrange(-95,128), rng.randrange(23,65)
                    else:
                        a,b = (rng.randrange(-128,128) for _ in range(2)) if i else (100,41)
                    u,v = (rng.randrange(-128,128) for _ in range(2)) if i%3 else (62,-78)
                    if batch == 2:
                        j,q,w = 26, rng.randrange(6,128), rng.randrange(-90,80)
                    elif batch == 1:
                        j = rng.randrange(23,28)
                        q,w = (rng.randrange(-128,128) for _ in range(2))
                    else:
                        j,q,w = 23,-59,-50
                    for p in pads(x, a, b, u, v, j, q, w)[18:]:
                        TICK(g,p)
                    if g.read('gMarioState.action') != E['DECEL'] or g.read('gMarioState.faceAngle[1]'):
                        continue
                    pos = g.read('gMarioState.pos')
                    speed = g.read('gMarioState.forwardVel')
                    if speed > -365 or pos[1] != -4587:
                        continue
                    key = tuple(pos) + (speed,)
                    if key not in seen:
                        seen.add(key)
                        print(x,a,b,u,v,*key,j,q,w,file=f)
            f.flush()
            print('batch',batch,'cumulative distinct starts',len(seen),flush=True)


def replay(movie, held):
    g = early(movie, held)
    base = g.save_state()
    for p in PADS[:18]:
        TICK(g,p,held)
    assert g.read('gMarioState.forwardVel') == -3.6994893550872803
    g.load_state(base)
    inputs = pads(-30, -86, 36, 86, -2, 26, 56, 49)
    turns = []
    for k in range(3583,3706):
        before = g.read('gMarioState.forwardVel')
        TICK(g,inputs[k-3583] if k-3583 < len(inputs) else N,held)
        assert not S['ENTRY']['pair'](g)
        speed = g.read('gMarioState.forwardVel')
        yaw = g.read('gMarioState.faceAngle[1]')
        pos = g.read('gMarioState.pos')
        walls = [p['surface']+683 for p in S['ENTRY']['pushes'](g)]
        if k >= 3611 and speed*before<0:
            turns.append((k,walls[-1]))
        if k == 3611:
            assert pos[0] == -6805.31689453125 and speed == -374.982818603515625 and yaw == 0
        if k in (3611,3670,3674,3677,3679,3680):
            print(held,k,*pos,speed,yaw,walls)
        if k == 3677:
            assert (pos[0],pos[2]) == (1662.9798583984375,-6202.55712890625)
            assert yaw == 20476 and speed == -308.982818603515625
        if k == 3679:
            x0,_,z0 = pos
        if k == 3680:
            x1,_,z1 = pos
            cross = z0 + (993-x0)/(x1-x0)*(z1-z0)
            assert not walls and x0 > 993 > x1 and abs(cross + 5926.245335354552) < 1e-8
            assert speed == -305.982818603515625 and yaw == 20476
            print('crossing', cross)
    assert turns[3:6] == [(3670,1192),(3674,1038),(3677,1190)]


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie',type=Path)
    parser.add_argument('--out',type=Path)
    args = parser.parse_args()
    if args.out:
        generate(args.movie, args.out)
    else:
        for held in (True,False):
            replay(args.movie,held)

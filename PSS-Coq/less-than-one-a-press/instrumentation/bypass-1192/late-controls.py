"""JP tests for changing direction after 1190 or 1191 on a fast floor 982 return."""
import argparse
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE / 'charge-downhill.py'))
C = runpy.run_path(str(HERE.parent / 'fast-reset/controls.py'))
S, E, N, TICK = (P[k] for k in ('S', 'E', 'N', 'TICK'))
MASKS = C['MASKS']
CASES = {
    1190: (-20, -128, 83, 62, -78, 27, 85, 110),
    1191: (-25, 92, 42, -97, 111, 26, 99, -45),
}



def distance(point, speed):
    # Aim at the entire quadrant X<=919 and Z>=-5600.44, before any T11 push.
    x, _, z = map(F, point)
    assert x > 919 and z < F(-560044,100)
    d2 = (x-919)**2 + (z+F(560044,100))**2
    # A per-update horizontal travel allowance of the speed plus 0.01.
    # That allowance is an assumption and covers the four rounding errors.
    for loss, ticks in ((1,2),(1,3),(0,3)):
        length = sum(F(abs(speed))-loss*i+F(1,100) for i in range(1,ticks+1))
        lo = 0
        hi = 1000000
        while hi-lo > 1:
            mid = (lo+hi)//2
            if (length+F(mid,1000))**2 < d2:
                lo=mid
            else:
                hi=mid
        assert lo > 0 and (length+F(lo,1000))**2 < d2
        print('loss',loss,'updates',ticks,'extra displacement exceeds',lo/1000)


def replay(movie, held):
    g = P['early'](movie, held)
    r = lambda k: g.read('gMarioState.' + k)
    base = g.save_state()
    floors = {g.address(f'sSurfacePool[{i}]'):683+i+sum(i>=c for c in (968,970,972,974,1094))
              for i in range(1126)}

    def state():
        return (C['movement'](g, floors),tuple(p['surface']+683 for p in S['ENTRY']['pushes'](g)))

    for wall, param in CASES.items():
        g.load_state(base)
        inputs = P['pads'](*param)
        for k in range(3583,3677):
            TICK(g,inputs[k-3583] if k-3583 < len(inputs) else N,held)
            assert not S['ENTRY']['pair'](g)
            if k in (3670,3674):
                assert state()[1][-1] == {3670:1192,3674:1038}[k]
        before, log = {}, {}
        for n in range(3677,3682):
            before[n] = g.save_state()
            TICK(g,N,held)
            log[n] = state()
            assert not S['ENTRY']['pair'](g)
            row, contacts = log[n]
            assert row[4]==E['DECEL'] and row[6:] == (16,0x2000,9)
            expected = {1190:(-308.985321044921875,20476), 1191:(-308.556365966796875,29856)}[wall]
            assert row[2] == expected[0]+n-3677 and row[3] == expected[1]
            if n==3677:
                assert contacts[-1]==wall
                print(held,wall,n,row,contacts,flush=True)
                distance(row[0],row[2])
            if 3678<=n<=3680:
                assert not contacts

        for keep in ([True, False] if held else [False]):
            trials = 0

            def branch(start, pads):
                nonlocal trials
                g.load_state(before[start])
                for n,p in enumerate(pads,start):
                    TICK(g,p,keep)
                    current = state()
                    assert current == log[n],(held,wall,keep,start,pads,n,current,log[n])
                trials += 1

            # All 256 sets of B, Z, L, R and C buttons held, pulsed or
            # alternated with their complements. Start at or after the turn.
            for start in (3677,3678,3679):
                for mask in MASKS:
                    for pattern in (0,1,2):
                        pads=[]
                        for i in range(3682-start):
                            b = mask if i%2==0 or pattern==0 else (0 if pattern==1 else mask^0x603f)
                            x,y = [(0,0),(8,0),(7,0),(-128,127),(127,-128)][(i+pattern*2)%5]
                            pads.append((b,x,y))
                        branch(start, pads)
            # Independently choose each of two masks after the turn.
            subset = [b for b in MASKS if b&3==0]
            assert len(subset) == 64
            for a,b in product(subset,repeat=2):
                branch(3678, [(a,127,127),(b,-128,-128)])
            print('sequences',held,wall,keep,trials,flush=True)
            assert trials == 6400

        # Start pauses after the current movement. Resume with Start alone.
        for n in (3677,3678,3679):
            g.load_state(before[n])
            TICK(g,(0x1000,0,0),held)
            assert state()==log[n] and g.read('sCurrPlayMode')==2
            for i in range(1,18):
                TICK(g,(0x1000 if i==16 else 0,0,0),held)
                assert state()[0]==log[n][0] and g.read('gMenuLineNum')==1
            assert g.read('sCurrPlayMode')==0
            for k in range(n+1,3682):
                TICK(g,N,held)
                assert state()==log[k]
        print('pause checks',held,wall,3,flush=True)


def air(movie, held):
    A = runpy.run_path(str(HERE / 'angled-downhill.py'))
    g, floors = S['start'](movie, held)
    start = g.save_state()
    for name,camera,k0,u,v,x,y,last,speed,yaw,tail,end in A['CASES'][:2]:
        g.load_state(start)
        inputs = A['prefix'](name,camera,3626)+[(8,x,y),A['MOVE']]
        inputs[k0-3585] = (0,u,v)
        before = {}
        log = {}
        turn = 0
        for k in range(3585,last+1):
            if k >= last-7:
                before[k] = g.save_state()
            prev = g.read('gMarioState.forwardVel')
            TICK(g,inputs[k-3585] if k-3585 < len(inputs) else N,held)
            walls = [p['surface']+683 for p in S['ENTRY']['pushes'](g)]
            if walls and prev*g.read('gMarioState.forwardVel')<0:
                turn = k
                surface = walls[-1]
            if k >= last-7:
                log[k] = C['movement'](g,floors)
        expected = {'east':(3705,1191), 'short':(3710,1190)}
        assert (turn,surface) == expected[name]
        assert log[last][4]==E['AIR'] and log[last][6:]==(16,0x2000,9)
        assert tuple(log[last][0][::2]) == end
        print(name,held,turn,last,log[last],flush=True)
        flight = g.save_state()
        for mask in MASKS:
            g.load_state(before[turn+1])
            for k in range(turn+1,last+1):
                pad = (mask,-128,127) if (k-turn)%2 else (mask^0x603f,127,-128)
                TICK(g,pad,held)
                assert C['movement'](g,floors)==log[k]
                assert not S['ENTRY']['pair'](g)
        actions = {}
        sample = {}
        peak = 0
        for b,x,y in product(MASKS,(-128,0,127),(-128,0,127)):
            g.load_state(flight)
            TICK(g,(b,x,y),held)
            m = C['movement'](g,floors)
            assert not S['ENTRY']['pair'](g)
            assert m[6]==0
            actions[m[4]]=actions.get(m[4],0)+1
            peak = max(peak,abs(m[2]))
            if (b,x,y) in (N,(0,127,-128),(0,-128,127),(0x2000,0,0),(0x4000,0,0),(8,0,0)):
                sample[b,x,y]=m
        print(name,held,'first air poll', {hex(a):n for a,n in actions.items()},'peak',peak,flush=True)
        for p,m in sample.items():
            print(p,hex(m[4]),m[1],m[2],m[6:8],flush=True)
        assert sample[0,-128,127][1] != sample[0,127,-128][1]
        assert sample[8,0,0][:6] == sample[N][:6]
        assert sample[8,0,0][7]==0x2000 and sample[N][7]==0
        assert sample[0x2000,0,0][2:5:2] == (0,0x008008a9)
        assert sample[0x4000,0,0][4] == (0x010208b0 if name=='east' else 0x0188088a)
        assert peak == (276.101593017578125 if name=='east' else 272.81756591796875)
        assert actions == {E['AIR']:576,0x008008a9:576,
                           (0x010208b0 if name=='east' else 0x0188088a):1152}


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie',type=Path)
    args = parser.parse_args()
    for held in (True,False):
        replay(args.movie,held)
        air(args.movie,held)

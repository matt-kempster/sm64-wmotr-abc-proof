"""JP replay after the box break. No movement state is supplied in PSS.

Each branch loads a checkpoint made solely by playing its controller prefix.
The west branch reuses only the final buttons/sticks of second_visit.csv.
"""
from pathlib import Path
import argparse
import csv
import math
from struct import pack, unpack
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from uphill import HERE, climb, start, tick, observe, B, CENTER
from uphill_bend import write
from glance1067 import pads
from controller_observe import _objects
from pin_launch_jp import raw_table, aim

MOVES = HERE/'return1412.csv'
TRACE = HERE/'return1412_trace.csv'


def f32(x):
    return unpack('f',pack('f',x))[0]


def test(x,y,z):
    dx,dz = f32(x+6385), f32(z-5770)
    dist = f32(math.sqrt(f32(f32(dx*dx)+f32(dz*dz))))
    inside = -6467<=x<=-6303 and 5688<=z<=5852
    high = -4325<=y<=-4115
    return dict(distance=dist, square=inside, cuboid=inside and high, overlap=dist<117 and high)


def replay(movie, record=False):
    g,s = start(movie,True)
    root = g.save_state()  # 4410
    tab = raw_table(g)

    def read(key):
        return g.read('gMarioState.'+key)

    def stick(a,buttons=0,base=0):
        return buttons,*aim(tab,base,read('area.camera.yaw'),a)[1:]

    def point(x=-6385,z=5770):
        X,_,Z = read('pos')
        return stick(round(math.atan2(x-X,z-Z)*32768/math.pi))

    with (HERE/'second_visit.csv').open(newline='') as f:
        ref = {int(r['step']):r for r in csv.DictReader(f)}
    assert test(*(float(ref[44][k]) for k in 'xyz'))['cuboid']
    assert 'pickup' in ref[45]['events']

    def controller(route,n):
        if route == 'direct':
            return point() if n<=6842 else CENTER
        if route == 'forward':
            if n<=6694: return point()
            if n<=6702: return CENTER
            if n<=6711: return point()
            return stick(35840, B if n==6712 else 0) if n<=6719 else CENTER
        if route == 'backward':
            if n<=6823: return point(-6424)
            if n<=6926:
                if read('action')==0x00840452:
                    return stick(-32768,base=read('slideYaw'))
                return stick(-32768, B if n==6926 else 0)
            if n<=7092: return stick(-32768 if read('forwardVel')>=0 else 0)
            if n<=7100: return stick(44032 if n<=7096 else 23552, B if n==7093 else 0)
            return CENTER
        if n<=6744: return point(-6415)
        if route == 'middle':
            return point(-6470,2950) if n<=6803 else stick(0,base=read('slideYaw'))
        assert route=='west'
        if n==6780: return CENTER
        if n==6801: return 0,40,78
        if n<=6803: return point(-7096,2635)
        if n<=6805: return stick(0,base=read('slideYaw'))
        if n==6806: return 0,25,70
        if n==6807: return 0,-56,122
        if n<=6823:
            r = ref[29+n-6807]
            return tuple(int(r[k]) for k in ('buttonsWithoutA','stickX','stickY'))
        return CENTER

    moves,trace = [],[]
    def check_star():
        child = _objects(g).child_hint
        assert child and tuple(g.read(child+'.'+k) for k in
            ('oPosX','oPosY','oPosZ','oIntangibleTimer'))==(-6385,-4165,5770,0)

    def prefix(seq,stop):
        g.load_state(root)
        for n in range(4411,stop+1):
            tick(g,seq[n],True)
        assert 'child' in observe(g,s)['events']
        check_star()
        return g.save_state()

    peak = prefix(pads(),6704)
    stomach = prefix(dict(enumerate(climb(),4411)),6569)
    expected = {('direct',6840):'butt slide',('forward',6719):'forward rollout',
                ('backward',7100):'backward rollout', ('middle',6808):'butt slide',
                ('west',6807):'butt slide'}
    for route,last in [('direct',6850),('backward',7115),('forward',6736),('middle',6810),('west',6828)]:
        g.load_state(stomach if route=='forward' else peak)
        begin = 6570 if route=='forward' else 6705
        rows = {}
        for n in range(begin,last+1):
            pad=controller(route,n)
            # Test one fresh Z at a time during the rolls, and one fresh
            # B at a time in the direct butt slide over the deck.
            mask=0
            if (route=='forward' and 6713<=n<=6727) or (route=='backward' and 7094<=n<=7108):
                mask=0x2000
            if route=='direct' and 6835<=n<=6842:
                mask=B
            if mask:
                before=g.save_state()
                tick(g,(mask,*pad[1:]),True)
                alt=read('action'),read('pos'),read('vel')
                g.load_state(before)
            tick(g,pad,True)
            if mask: assert alt==(read('action'),read('pos'),read('vel')),(route,n)
            p=observe(g,s)
            assert 'child' in p['events'] and 'pickup' not in p['events']
            check_star()
            moves.append(dict(route=route,sample=n,buttonsWithoutA=pad[0],stickX=pad[1],stickY=pad[2]))
            row=dict(route=route,sample=n,**{k:p[k] for k in
                     ('action','floor','x','y','z','speed','yaw','vy')},
                     slideYaw=read('slideYaw'),**test(p['x'],p['y'],p['z']),events=' '.join(p['events']))
            assert not row['overlap'] and not row['cuboid']
            rows[n]=row
            if (route,n) in expected:
                assert p['action']==expected[route,n]
                print(route,n,p['x'],p['y'],p['z'],p['speed'],p['vy'],row['distance'])
                if route=='west':
                    assert p['floor']==1585
                    assert all(p[k]==float(ref[29][k]) for k in 'xyz')
                elif route=='middle':
                    assert p['floor']==1585 and -6425<=p['x']<=-6345
                    assert -4484<=p['y']<=-4477 and 2920<=p['z']<=2980
                else:
                    assert row['square'] and p['y']==(-4484 if route=='direct' else -4356)
            if ((route,n) in expected or row['distance']<117 or n in (begin,last)
                  or (route=='west' and n>=6806) or (route=='backward' and n in
                  (6870,6890,6926,6987,7004,7072,7092,7093)) or (route=='forward' and n in (6711,6712))):
                trace.append(row)
        if route in ('backward','forward'):
            assert max(r['y'] for r in rows.values() if 'rollout' in r['action'])==-4356
    for file,data in [(MOVES,moves),(TRACE,trace)]:
        if record: write(file,data)
        with file.open(newline='') as f:
            assert list(csv.DictReader(f))==[{k:str(v) for k,v in r.items()} for r in data]


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie',type=Path)
    ap.add_argument('--record',action='store_true')
    args=ap.parse_args()
    replay(args.movie,args.record)

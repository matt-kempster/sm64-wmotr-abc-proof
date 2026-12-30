"""Vary the final button and stick choices individually on the 1412 climb."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from glance1067 import pads, tick, _driver
from itertools import product


def check(movie):
    g,s=_driver()['S']['start'](movie,True)
    controls=pads()
    def result(btn,xy):
        tick(g,(btn,*xy),True)
        return (g.read('gMarioState.action'), s.get(g.read('gMarioState.floor')),
                s.get(g.read('gMarioState.wall')), g.read('gMarioState.pos'),
                g.read('gMarioState.faceAngle[1]'),g.read('gMarioState.slideVelX'),
                g.read('gMarioState.slideVelZ'))
    for n,pad in controls.items():
        if n==6705:break
        if n<6683:
            tick(g,pad,True)
            continue
        base=g.save_state()
        recorded=result(0,pad[1:])
        for buttons in (0x4000,0x2000,8,0x6000,0x4008,0x2008,0x6008):
            g.load_state(base)
            assert result(buttons,pad[1:])==recorded,(n,buttons)
        g.load_state(base)
        tick(g,pad,True)
    print('Single button-mask changes on 6683..6704 preserved observed movement.',flush=True)
    base=g.save_state()
    lo=hi=None
    for x,y in product(range(-128,128),repeat=2):
        g.load_state(base)
        act,floor,wall,pos,yaw,vx,vz=result(0,(x,y))
        assert (act,floor,wall)==(0x00840452,1409,None)
        assert pos[2]>-2620 and vz>0
        item=(vz,x,y,pos)
        if lo is None or item<lo:lo=item
        if hi is None or item>hi:hi=item
    print('All 65536 returned to 1409. Min/max Z speed:',lo,hi)


if __name__=='__main__':
    check(Path(sys.argv[1]))

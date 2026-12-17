"""JP controller checks of two additional 6249 returns from early1194-starts."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE/"early1194-controls.py"))
S,N = C["S"],C["N"]


def verify(movie,held):
    g,floors = S["start"](movie,held)
    def r(k):
        return g.read("gMarioState."+k)
    def tick(pad=N):
        S["tick"](g,pad,held)
    for pad in C["inputs"]()[:22]:
        tick(pad)
    cp = g.save_state()

    def coast(start,end):
        for k in range(start,end+1):
            old = r("forwardVel")
            tick()
            assert r("action")==S["E"]["DECEL"]
            m,w,_ = C["movement"](g,floors)
            assert not any(a==903 and b in (1034,1038) for a,b in zip(w,w[1:]))
            if old*m[2]<0 or k==end:
                print(held,k,*m[0],m[2],m[3],w)
        return m,w

    tick((8,13,-54))
    tick((0,0,-120))
    m,w = coast(3609,3654)
    assert m[2:4]==(-333.55712890625,-6816)
    assert abs(m[0][0]+4429.144)<.001 and abs(m[0][2]+4112.712)<.001

    g.load_state(cp)
    tick((0,9,-46))
    # Replay the same sticks with both A histories, including after they diverge.
    kick = [(-6,112),(-4,112),(-2,112),(1,112),(3,112),(5,112),(8,112),
            (10,112),(12,111),(15,111),(17,111)]
    for j,xy in enumerate(kick):
        tick((0x4008 if j==0 else 0,*xy))
        if j==0:
            assert r("action")== (0x018008ac if held else 0x00800457)
            print("attack",held,hex(r("action")),r("forwardVel"))
    for _ in range(3):
        tick()
    for b in (0,8):
        tick((b,0,127))
    tick((0,0,-120))
    print('after C-up',held,r('forwardVel'))
    if not held:
        assert r('forwardVel')==0
        return
    m,w = coast(3625,3683)
    assert m[2:4]==(-308.992767333984375,-24158)
    assert abs(m[0][0]-578.401)<.001 and abs(m[0][2]+6724.987)<.001
    assert w[-1]==1194


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("movie",type=Path)
    args = p.parse_args()
    for held in (True,False):
        verify(args.movie,held)

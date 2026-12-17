"""Controller-only variations on row 6249 at and before wall 1204."""
import argparse
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE.parent/"fast-reset/controls.py"))
S,N,MASKS = (C[k] for k in ("S","N","MASKS"))


def inputs():
    pads = S["paths"]()["via1135"].copy()
    pads[17] = (pads[17][0],-117,34)
    pads[-2] = (8,8,-29)
    assert len(pads)==24
    return pads


def movement(g,floors):
    walls = tuple(e["surface"]+683 for e in S["ENTRY"]["pushes"](g))
    return C["movement"](g,floors),walls,g.read("gMarioState.slideYaw")


def replay(movie,held,full):
    g,floors = S["start"](movie,held)
    pads = inputs()
    before,log = {},{}
    for k in range(3585,3657):
        if k>=3649:
            before[k] = g.save_state()
        S["tick"](g,pads[k-3585] if k<=3608 else N,held)
        if k>=3608:
            m,w,slide = log[k] = movement(g,floors)
            assert m[4]==S["E"]["DECEL"] and m[6:]==(16,0x2000,9)
            if k>=3649:
                print("controller",held,k,m,w,slide,flush=True)
    assert log[3652][1][-1]==1007 and log[3655][1][-1]==1204
    assert log[3654][0][2:4]==(-333.55712890625,9468)

    def poll(k,pad,keep):
        S["tick"](g,pad,keep)
        current = movement(g,floors)
        assert current==log[k],(held,keep,k,pad,current,log[k])

    for keep in ([True,False] if held else [False]):
        trials = 0
        for start,mask,pattern in product(before,MASKS,range(3)):
            g.load_state(before[start])
            for j in range(3657-start):
                b = mask if pattern==0 or j%2==0 else (0 if pattern==1 else mask^0x603f)
                xy = ((0,0),(7,0),(8,0),(-128,127),(127,-128))[(j+2*pattern)%5]
                poll(start+j,(b,*xy),keep)
            trials += 1
        assert trials==6144
        print("sequences",held,keep,trials,flush=True)

    for start in before:
        g.load_state(before[start])
        poll(start,(0x1000,0,0),held)
        assert g.read("sCurrPlayMode")==2
        for j in range(1,18):
            S["tick"](g,(0x1000 if j==16 else 0,0,0),held)
            assert C["movement"](g,floors)==log[start][0] and g.read("gMenuLineNum")==1
        assert g.read("sCurrPlayMode")==0
        for k in range(start+1,3657):
            poll(k,N,held)
    print("pauses",held,len(before),flush=True)

    if held and full:
        for start in (3654,3655):
            for x,y in product(range(-128,128),repeat=2):
                g.load_state(before[start])
                poll(start,(0,x,y),held)
            print("sticks",start,65536,flush=True)
        for a in MASKS:
            g.load_state(before[3654])
            poll(3654,(a,-128,127),held)
            cp = g.save_state()
            for b in MASKS:
                g.load_state(cp)
                poll(3655,(b,127,-128),held)
        print("button pairs",65536,flush=True)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("movie",type=Path)
    p.add_argument("--full",action="store_true")
    args = p.parse_args()
    for held in (True,False):
        replay(args.movie,held,args.full)

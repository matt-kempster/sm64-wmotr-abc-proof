"""JP controller replays from the PSS window. See upperfast.md."""
from pathlib import Path
import argparse
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from rory_upper import A, E, B, Z, CENTER, tick, advance, crossing, summary


def pad(n,line):
    if line=="fast":
        if n<=490:return 0,40,63
        if n<=507:return 0,-113,61
        if n<=518:return (B if n==508 else 0),123,9
        if n==519:return Z,-10,-34
        if n<=526:return 0,47,16
        if n<=536:return 0,15,124
        if n==537:return 0,-45,124
        return (B,0,127) if n==538 else CENTER
    if line=="corner":
        if n==519:return Z,19,-89
        if 535<=n<=536:return 0,57,21
        if n==537:return 0,-104,34
        return crossing(n)
    if n<505:return crossing(n)
    if n<=518:return (B if n==505 else Z if n==518 else 0),0,127
    if line=="rail":
        if n<=535:return 0,40,127
        return 0,124 if n<=540 else -40,127
    return (B if n==537 else 0),0,127


def run(movie,held):
    g=E["STAGE"]["enter_slide"](held)
    floors={g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
            for i in range(1126)}
    for n,(b,x,y) in E["inputs"](E["pads"](movie)[:476],held):
        tick(g,(b&~A,x,y),held)
    assert n==476
    cp=g.save_state()
    for line in ("fast","corner","air","rail"):
        g.load_state(cp)
        for n in range(477,565 if line=="rail" else 540):
            p=advance(g,floors,pad(n,line),held)
            if n in (518,519,535,536,537,538,539,545,556,557,560,564):
                print(line,held,n,summary(p))
            if n==537 and line in ("fast","corner"):
                assert (p["action"],p["floor"])==("freefall land",1541)
                assert abs(p["speed"]-(68.083473 if line=="fast" else 53.354156))<.00001
            if n==538 and line=="corner":assert p["action"]=="butt slide air"
            if n==537 and line=="air":
                assert p["action"]=="butt slide air" and abs(p["speed"]-100.210464)<.00001
            if n==556:
                assert p["floor"]==1023 and abs(p["speed"]-102.33474)<.00001


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    for held in (True,False):
        run(ap.parse_args().movie,held)

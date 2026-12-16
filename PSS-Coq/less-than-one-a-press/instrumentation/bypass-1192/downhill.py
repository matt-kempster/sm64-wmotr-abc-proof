"""JP controller changes before 1192. Generate the initial ground samples or replay."""
import argparse
from ctypes import c_float
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
VIA = S["paths"]()["via1136"]
UP = [(62,-78),(0,-118),(-12,-121),(-9,-124),(-5,-118),(-18,-120)]


def generate(movie, out, full):
    g, ids = S["start"](movie, True)
    tick = lambda pad: S["tick"](g, pad, True)
    r = lambda k: g.read("gMarioState."+k)
    for pad in VIA[:18]:
        tick(pad)
    initial = g.save_state()
    seen, positions = set(), set()
    landing = [(67,28)] if full else [(x,y) for x in range(60,128) for y in range(15,70)]
    walk = ([(u,v) for u in range(-128,128) for v in range(-128,128)]
            if full else [(u,-105) for u in range(-64,-35,2)])
    count = accepted = 0
    with out.open("w") as f:
        for x,y in landing:
            g.load_state(initial)
            tick((0,x,y))
            speed = -r("forwardVel")
            if not 382.53 <= speed <= 382.63:
                continue
            count += 1
            key = (tuple(r("vel")),speed)
            if key in seen:
                continue
            seen.add(key)
            for pad in VIA[19:25]:
                tick(pad)
            before_walk = g.save_state()
            for u,v in walk:
                g.load_state(before_walk)
                tick((0,u,v))
                tick(VIA[26])
                if r("action") != 0x4000440:
                    continue
                before_camera = g.save_state()
                for a,b in (UP[:1] if full else UP):
                    g.load_state(before_camera)
                    tick((8,a,b))
                    if r("action") != 0x4000440 or r("actionState") != 1 or r("actionArg") != 0:
                        continue
                    state = (tuple(r("pos")),r("forwardVel"),r("faceAngle[1]"))
                    if state in positions or not -6930 <= state[0][0] <= -6720:
                        continue
                    positions.add(state)
                    tick(VIA[-1])
                    if r("action") != S["E"]["DECEL"] or r("faceAngle[1]") != 0:
                        continue
                    accepted += 1
                    print(accepted,x,y,u,v,a,b,*r("pos"),r("forwardVel"),r("faceAngle[1]"),
                          ids[r("floor")],file=f)
    print("landing filter",count,"representatives",len(seen),"retained",accepted)


def replay(movie, held):
    g, ids = S["start"](movie, held)
    base = g.save_state()
    r = lambda k: g.read("gMarioState."+k)
    for x,y,u,v in [(100,41,-55,-105),(67,28,-36,-105),(67,28,-35,-105),(67,28,-40,-119)]:
        pads = list(VIA)
        pads[18], pads[25], pads[27] = (0,x,y),(0,u,v),(8,62,-78)
        g.load_state(base)
        turns = []
        print("held",held,"sticks",x,y,u,v)
        for k in range(3585,3731):
            speed = r("forwardVel")
            px,_,pz = r("pos")
            S["tick"](g,pads[k-3585] if k<=3613 else S["N"],held)
            assert not S["ENTRY"]["pair"](g)
            if k < 3613:
                continue
            walls = [p["surface"]+683 for p in S["ENTRY"]["pushes"](g)]
            reversal = speed*r("forwardVel") < 0
            if reversal and walls:
                turns.append((k,walls[-1]))
            if k in (3613,3671,3675,3676,3682) or (reversal and k<=3692):
                print(k,*r("pos"),r("forwardVel"),r("faceAngle[1]"),ids.get(r("floor")),walls)
            if k == 3672 and x == 67:
                assert r("forwardVel") == -315.95648193359375 and r("faceAngle[1]") == 31702
                if u in (-36,-35):
                    assert r("pos[0]") == (1006.28741455078125 if u != -35 else 1006.29400634765625)
            if k == 3676 and x == 67:
                # Lower and upper wall checks use different radii. The
                # last two logged pushes can both be in the lower check.
                pushes = S["ENTRY"]["pushes"](g)
                assert walls == [1038]*6 + ([1038,1038] if u != -35 else [1037,1038])
                x0,y0,z0 = pushes[-2]["from"]
                nx,ny,nz = (g.read("sSurfacePool[354].normal."+i) for i in "xyz")
                offset = g.read("sSurfacePool[354].originOffset")
                f = lambda t: c_float(t).value
                assert ny == 0
                distance = f(f(f(nx*x0)+f(nz*z0))+offset)
                print("fourth quarter",x0,y0,z0,"distance to 1037",distance)
                if u in (-36,-35):
                    assert distance == (-24.00048828125 if u != -35 else -23.99755859375)
                assert (pushes[-1]["from"][1]-y0) == (30 if u != -35 else 0)
            if k == 3682 and u != -35:
                xx,_,zz = r("pos")
                assert not walls and px >= 993 > xx and r("faceAngle[1]") == 20476
                z = pz+(993-px)*(zz-pz)/(xx-px)
                print("cross",z)
                assert abs(z-{-55:-5926.345694,-36:-5926.249853,-40:-5926.248524}[u]) < .00001
        print(turns[:9])
        assert turns[3] == (3672,1192)
        assert [w for _,w in turns[4:6]] == ([1037,1188] if u==-35 else [1038,1190])


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    choices = ap.add_mutually_exclusive_group()
    choices.add_argument("--grid",type=Path)
    choices.add_argument("--walk",type=Path)
    args = ap.parse_args()
    if args.grid or args.walk:
        generate(args.movie,args.grid or args.walk,args.walk is not None)
    else:
        for held in (True,False):
            replay(args.movie,held)

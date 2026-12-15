"""Prepared JP landing tests on the line through X=1802, A held throughout.

Start freefall one airborne quarter before each point. Positions, action
and motion are supplied for diagnosis. The landing and all later actions
are performed by the game. This does not show these starts are reachable.
The optional sweep varies the first stick after a positive-speed freefall
landing, holding all other inputs and the inherited slideYaw fixed.
"""
import argparse
from collections import Counter
from itertools import product
from math import hypot
from pathlib import Path
import runpy

B = runpy.run_path(str(Path(__file__).resolve().parents[1]/"bend-1802/reverse.py"))
V,EAST,ENTRY,FINISH = (B[k] for k in ("V","EAST","ENTRY","FINISH"))
floor_y,f32,DX,DZ,SPEED,YAW = (B[k] for k in ("floor_y","f32","DX","DZ","SPEED","YAW"))
BUTT, STOMACH, DIVE = 0x00840452, 0x008C0453, 0x00880456
CASES = {12:min(B["PREVIOUS"]),13:B["TARGET"],14:(1500.087890625,-4261.45751953125)}
MODES = {"freefall":BUTT, "reverse":STOMACH, "reverse_dive":DIVE, "dive":DIVE}


def run(movie,sweep):
    g = B["PRIOR"]["game"]

    def read(field):
        return g.read("gMarioState."+field)

    def put(field,value):
        g.write("gMarioState."+field,value)

    def step(pad=V["NEUTRAL"]):
        b,x,y = pad
        assert not b & V["A"]
        EAST["advance"](g, True, (b|V["A"],x,y))

    def walls():
        return [p["surface"]+683 for p in ENTRY["pushes"](g)]

    def stored():
        return hypot(read("slideVelX"),read("slideVelZ"))

    # Reuse the prepared upper route for timing and camera history.
    for _,pad in EAST["inputs"](EAST["pads"](movie)[:3584],True):
        EAST["advance"](g,True,pad)
    assert read("forwardVel")==EAST["PEAK"]
    for pad in FINISH["REAR"]+[V["NEUTRAL"]]*(30-len(FINISH["REAR"])):
        step(pad)
    for i,v in enumerate((2225.,-1919.6986083984375,-2556.415283203125)):
        put(f"pos[{i}]",v)
    put("floor",g.address("sSurfacePool[858]"))
    put("floorHeight",read("pos[1]"))
    put("faceAngle[1]",-20330)
    put("forwardVel",337.2113)
    points = {}
    for n in range(1,14):
        step()
        if n>=11:
            points[n]=g.save_state()

    # Positive control. One uninterrupted ground history supplies all
    # three comparison points, reflects on 1044 and reaches the pair.
    g.load_state(points[12])
    x,z = CASES[12]
    y = floor_y(x,z)
    for i,v in enumerate((x,y,z)):
        put(f"pos[{i}]",v)
    put("floorHeight",y)
    for n,(x,z) in CASES.items():
        assert read("pos")==[x,floor_y(x,z),z] and read("action")==V["DECEL"]
        assert read("forwardVel")==SPEED+13-n and read("faceAngle[1]")==YAW
        step()
    assert walls()[-1]==1044 and read("forwardVel")==2-SPEED and read("faceAngle[1]")==-11646
    for _ in range(13):
        step()
    assert ENTRY["pair"](g) and read("action")==V["AIR"]

    def landing(n,mode):
        # Vertical speed and small clearance put contact on quarter one.
        # Neutral air updates subtract 1.35 at positive speed or add 2.35
        # at large negative speed. Starting a dive adds 15 and caps at +48.
        g.load_state(points[n-1])
        x,z = CASES[n]
        s = SPEED+13-n
        reverse = mode.startswith("reverse")
        dive = mode.endswith("dive")
        a,b = f32(x-f32(DX*s)/4),f32(z-f32(DZ*s)/4)
        floor = 1583 if n==12 else 1518
        y = floor_y(a,b,floor)
        for j,k in enumerate((a,y+3,b)):
            put(f"pos[{j}]",k)
        put("floorHeight",y)
        put("floor",g.address(f"sSurfacePool[{floor-683}]"))
        put("forwardVel",-s-2.35-(15 if dive else 0) if reverse else s+1.35)
        put("action",V["AIR"])
        put("faceAngle[1]",YAW+(32768 if reverse else 0))
        put("actionArg",0)
        put("actionTimer",0)
        put("actionState",0)
        put("vel[1]",-50.)
        put("peakHeight",y+4)
        step((0x4000 if dive else 0,0,0))
        assert read("action")== (DIVE if dive else V["LAND"])
        assert read("slideYaw")==32483 and not walls()
        if mode=="dive":
            assert 46.64<read("forwardVel")<46.66 and read("pos[0]")!=x
        else:
            assert read("pos")==[x,floor_y(x,z),z]
            assert read("forwardVel")==(-s if reverse else s)
            assert read("faceAngle[1]")==YAW+(32768 if reverse else 0)
        return g.save_state()

    def first(n,mode,pad):
        step(pad)
        assert read("input") & 8 and read("action")==MODES[mode]
        speed = read("forwardVel")
        magnitude = stored()
        assert magnitude<=100.001
        if n==14 and mode!="dive":
            assert walls()[-1]==1044 and 89.999<magnitude<90.001
        return speed,magnitude

    for n in (14,13,12):
        for mode in MODES:
            cp = landing(n,mode)
            v0 = read("forwardVel")
            v1,s1 = first(n,mode,V["NEUTRAL"])
            step()
            v2 = read("forwardVel")
            assert abs(v2)<102
            print("Updates before 1044",15-n,mode,"landing",v0,
                  "next forward/stored",v1,s1,"second forward/stored",v2,stored())
            for _ in range(28-n-2):
                step()
                assert not ENTRY["pair"](g)

            # All B, Z and C-up combinations at nine raw stick choices.
            for b,x,y in product((0,8,0x2000,0x2008,0x4000,0x4008,0x6000,0x6008),
                                  (-100,0,100),(-100,0,100)):
                g.load_state(cp)
                first(n,mode,(b,x,y))

            if sweep and mode=="freefall":
                best = Counter()
                for x,y in product(range(-128,128),repeat=2):
                    g.load_state(cp)
                    f,s = first(n,mode,(0,x,y))
                    best["forward"] = max(best["forward"],f)
                    best["stored"] = max(best["stored"],s)
                print(n,"65536 stick maxima",dict(best),flush=True)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--sticks",action="store_true")
    args = parser.parse_args()
    run(args.movie,args.sticks)

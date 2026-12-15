"""Isolated rail 888 drop, JP input branches and a conditional static check.

Start from prepared positions, without assuming controller access. The first
ground movement stops after the quarter off 888. All subsequent motion is
input-only with a fixed A history. No Rocq claim.
"""
import argparse
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE.parent / "bend-1802/reverse.py"))
V, E, FINISH, ENTRY = (R[k] for k in ("V", "EAST", "FINISH", "ENTRY"))
S = R["SPEED"]
A, B, Z = V["A"], 0x4000, 0x2000
AIR, DIVE, POUND = V["AIR"], 0x0188088A, 0x008008A9
NEUTRAL = V["NEUTRAL"]
EXAMPLE = (2332.990234375, -3966.319580078125)
Y = -1986.3138427734375
# Sideways for two updates, dive on the third, then steer forward.
BOUNCE = [(0,-11,121),(0,13,121),(B,-120,24),(0,-117,35),
          (0,-114,46),(0,-110,56),(0,-104,66)]


def envelope():
    """Bound the first 16 air quarters of the high-speed branches only.

    Assume standard freefall, or the backwards dive after entering with
    negative speed, and ordinary update_air_without_turn. No other speed
    source, action, dynamic collider, wind or displacement. Absolute speed
    starts at S+1. Allow a one-time reduction of 15 on a backwards dive.
    Drag and forward input give changes in magnitude from -2.85 to +0.15
    for positive speed and -3.85 to -0.85 for negative speed. Grant the
    wider range [-3.86, 0.16] each update, sideways speed up to 10 and
    0.01 coordinate error per quarter. Gravity starts at zero vertical
    speed and costs 4 per update. Wall projection and plane tolerances
    follow bend-1802. Use one unit of floor-height tolerance.
    """
    mesh = runpy.run_path(str(HERE.parent / "into-1185/budget.py"))["read"](R["PRIOR"]["dump"])
    x0,x1,z0,z1 = map(Q, (2256,2257,-3994,-3992))
    dx,dz = Q(R["DX"]),Q(R["DZ"])
    assert dx<0 and dz<0 and R["PRIOR"]["dyaw"](12846,-1)==(float(dx),float(dz))
    y = Q(Y)
    boxes = []
    for q in range(17):
        t = (q+3)//4
        if q:
            lo,hi = Q(S+1)-15-t*Q('3.86'), Q(S+1)+t*Q('.16')
            x0 += (hi*dx-10*abs(dz))/4-Q('.01')
            x1 += (lo*dx+10*abs(dz))/4+Q('.01')
            z0 += (hi*dz-10*abs(dx))/4-Q('.01')
            z1 += (lo*dz+10*abs(dx))/4+Q('.01')
            y -= t-1
        # Includes pre-movement queries and both air probes. With no
        # possible first wall, the order of the queries does not matter.
        box = (x0,x1,z0,z1)
        assert not any(R["contact_box"](box,i,(y+29,y+151)) for i in R["WALLS"])
        xs,zs = (int(x0),int(x1)), (int(z0),int(z1))
        assert all(R["contains"](mesh[1653][1],x,z) for x,z in product(xs,zs))
        assert mesh[1653][0]==(0,1,0,8191)
        floors = []
        for (a,b,c,d),vs in mesh.values():
            if (abs(b)<=Q('.01') or min(p[0] for p in vs)>xs[1] or max(p[0] for p in vs)<xs[0]
                    or min(p[2] for p in vs)>zs[1] or max(p[2] for p in vs)<zs[0]):
                continue
            assert b>0  # no overlapping static ceiling
            floors.extend(-(a*x+c*z+d)/b for x,z in product(xs,zs))
        assert y-max(floors)>26
        boxes.append((*map(float,box),float(y)))
    assert x1<1138 and max(floors)==-8191
    print("Bound after four high-speed air updates",boxes[-1])
    return boxes


def replay(movie,held,rail,boxes,descent=False):
    g = E["STAGE"]["enter_slide"](held)

    def read(key):
        return g.read("gMarioState."+key)

    def put(key,value):
        g.write("gMarioState."+key,value)

    def walls():
        return [e["surface"]+683 for e in ENTRY["pushes"](g)]

    def step(b=0,x=0,y=0):
        assert not b&A
        E["advance"](g,held,(b|(A if held else 0),x,y))

    def state():
        return (read("action"),*read("pos"),*read("vel"),read("forwardVel"),
                read("faceAngle[1]"),read("floorHeight"),walls())

    def check_air(t):
        x0,x1,z0,z1,y = boxes[t*4]
        x,h,z = read("pos")
        assert x0<=x<=x1 and z0<=z<=z1 and h==y and not walls()
        assert read("vel[1]")==-4*t
        if t==4:
            assert read("floorHeight")==-8191

    # Same prepared upper history as bend-1802/reverse.py.
    for _,pad in E["inputs"](E["pads"](movie)[:3584],held):
        E["advance"](g,held,pad)
    assert read("forwardVel")==E["PEAK"]
    for pad in FINISH["REAR"]+[NEUTRAL]*(30-len(FINISH["REAR"])):
        step(*pad)
    for i,v in enumerate((2225.,-1919.6986083984375,-2556.415283203125)):
        put(f"pos[{i}]",v)
    put("floor",g.address("sSurfacePool[858]"))
    put("floorHeight",read("pos[1]"))
    put("faceAngle[1]",-20330)
    put("forwardVel",337.2113)
    for _ in range(12):
        step()
    assert walls()[-1]==1185 and read("forwardVel")==S+1
    before = g.save_state()

    def depart(point,sign=1):
        # The reversed point falls inside an update. Start an isolated
        # ground update here with one extra speed unit, as in reverse.py.
        g.load_state(before)
        x,z = point
        assert R["floor_y"](x,z,888)==Y
        for i,v in enumerate((x,Y,z)):
            put(f"pos[{i}]",v)
        put("floor",g.address("sSurfacePool[205]"))
        put("floorHeight",Y)
        put("forwardVel",sign*(S+2))
        put("faceAngle[1]",-19922 if sign>0 else 12846)
        step()
        assert read("action")==AIR and read("forwardVel")==sign*(S+1)
        check_air(0)

    if descent:
        # The actual drop has zero vertical speed. Vary just this field
        # after departure to test a possible earlier fall at the same X/Z.
        counts = Counter()
        for sign in (1,-1):
            depart(EXAMPLE,sign)
            cp=g.save_state()
            for vy,button,x,z in product(range(0,-76,-1),(0,B),(-110,0,110),(-110,0,110)):
                g.load_state(cp)
                put("vel[1]",float(vy))
                first=None
                simultaneous=False
                reached=False
                counts["trials"]+=1
                for j in range(1,19):
                    was_air=bool(read("action") & 0x800)
                    step(button if j==1 else 0,x,z)
                    assert not ENTRY["pair"](g)
                    vx,_,vz=read("vel")
                    effective=vx*vx+vz*vz>=300**2
                    if first is not None and not reached and 1186 in walls():
                        reached=True
                        counts["later 1186"]+=1
                        if effective:
                            counts["at 1186 with 300"]+=1
                    if j<=8 and first is None and {1044,1049}.intersection(walls()):
                        first=j
                        counts["hit"]+=1
                        q=0
                        last=-1
                        for ev in g.frame_log():
                            if ev["type"]=="FLT_BEGIN_MOVEMENT_STEP":
                                q+=1
                            elif ev["type"]=="FLT_WALL_PUSH" and ev["surface"]+683 in (1044,1049):
                                last=q
                        simultaneous=was_air and read("action") in (V["LAND"],0x00880456) and last==q
                        if simultaneous:
                            counts["simultaneous landing"]+=1
                        if read("faceAngle[1]")==-11646:
                            counts["required facing"]+=1
                    if first is not None and j<=first+2 and effective and vx>0:
                        counts["fast reflected updates"]+=1
                    if first and j==first+2:
                        fast=abs(read("forwardVel"))>=300
                        if fast:
                            counts["large forward field"]+=1
                            if vx>0:
                                counts["large forward field and positive vx"]+=1
                                if effective:
                                    counts["still fast east"]+=1
                        if simultaneous:
                            assert not fast
                    if vy==-47 and sign==1 and not button and not x and not z and 3<=j<=5:
                        print("Downward speed 47",j,state())
        print("Descent comparison",counts)
        assert counts=={"trials":2736,"hit":1420,"later 1186":476,"large forward field":409,
                        "simultaneous landing":195,"large forward field and positive vx":152}
        return

    trace = []
    for sign in (1,-1):
        depart(EXAMPLE,sign)
        air = g.save_state()
        # First airborne poll. All combinations of B, Z, L, R and C-buttons.
        for i,x,y in product(range(256),(-120,0,120),(-120,0,120)):
            g.load_state(air)
            b = (i&63)|((i&192)<<7)
            step(b,x,y)
            assert read("action")== (DIVE if b&B else POUND if b&Z else AIR)
            if b&B and sign>0:
                assert 45.14<read("forwardVel")<48.16
            elif b&Z and not b&B:
                assert read("forwardVel")==0
            else:
                check_air(1)
            trace.append(state())
        # Steer with each fixed stick. Press B or Z once on air update 1..4.
        for button,delay in [(0,0)]+list(product((B,Z),range(1,5))):
            fast = not button or (sign<0 and button==B)
            for x,y in product((-120,0,120),repeat=2):
                g.load_state(air)
                for t in range(1,5 if fast else 30):
                    step(button if t==delay else 0,x,y)
                    assert not ENTRY["pair"](g)
                    if fast or t<delay:
                        check_air(t)
                    elif t==delay:
                        assert read("action")== (DIVE if button==B else POUND)
                    if not fast and t>=delay:
                        assert abs(read("forwardVel"))<52
                    trace.append(state())
                    if not read("action")&0x800:
                        break
    print("A held",held,"4608 button and 162 timed branches")

    assert EXAMPLE in rail
    fastest = 0
    for point in sorted(rail):
        depart(point)
        air = g.save_state()
        for t in range(1,5):
            step()
            check_air(t)
            assert read("action")==AIR
            if point==EXAMPLE and t==3:
                print("Neutral 3",state())
        g.load_state(air)
        for t,pad in enumerate(BOUNCE+[NEUTRAL]*13,1):
            step(*pad)
            assert not ENTRY["pair"](g)
            if t<=2:
                check_air(t)
            if 3<=t<=6:
                assert read("action")==DIVE and not walls()
            if t==7:
                assert 1044 in walls() and read("faceAngle[1]")==-11646
                assert read("action")==0x010208B0 and -48.751<read("forwardVel")<-48.749
                if point==EXAMPLE:
                    print("Dive 7",state())
            if t in (8,9,10):
                assert read("forwardVel")==-16 and read("faceAngle[1]")==-11646
                assert bool(read("action")&0x800)==(t<10)
            if t>=10:
                fastest = max(fastest,abs(read("forwardVel")))
    print(len(rail),"neutral passes and delayed dive turns at 1044, max after landing",fastest)
    assert fastest<25
    return trace


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--descent",action="store_true")
    args = ap.parse_args()
    boxes = envelope()
    if args.descent:
        replay(args.movie,True,None,boxes,True)
        raise SystemExit
    rail = R["deck_strip"]()
    up = replay(args.movie,False,rail,boxes)
    held = replay(args.movie,True,rail,boxes)
    assert up==held
    print("Matching sampled motion on",len(up),"observations per A history")

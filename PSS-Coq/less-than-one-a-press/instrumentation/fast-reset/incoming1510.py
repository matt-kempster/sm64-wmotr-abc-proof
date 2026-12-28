"""Controller replay controls and local tests of the T11 descent.

The optional initializations below are diagnostics, not a normal entry.
A stays held. The game's JP build handles every subsequent update.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from relaunch_t11 import start, incoming, ref, SIN, CENTER, advance, check_a, same_query
from relaunch_local import AIR

# Re-aim the old stick directions in the camera reached by five neutral
# airborne moves. These are raw X/Y pairs starting on the first relaunch.
HIGH = [
    (-28,55),(34,-89),(21,-88),(-72,41),(-102,113),(-41,61),(-43,76),(-44,94),
    (-30,104),(-31,67),(-17,85),(-125,81),(-88,26),(-114,59),(-113,33),(-128,57),
    (-85,34),(-100,33),(-105,52),(-125,45),(-123,43),(-128,55),(-125,45),
    (-58,62),(-61,74),(-96,109),(-96,109),(-79,95),(-96,109),(-58,62),
    (-101,107),(-62,58),(-54,49),(-106,84),(-94,80),(-118,67),(-99,60),
    (-85,68),(-117,97),(-100,35),(-47,-105),(-35,-66),(-57,-120),(-62,-125),
    (-57,-120),(-50,-125),(-66,-59),(-110,-81),(-110,-81),(-59,-66),(-87,-89),
    (-109,-95),(-116,-99),(-69,-58),(-103,-92),(-66,-60),(-109,-95),(-75,-64),
    (-56,-47),(-126,-103)
]


def initial(g, cp, age, y, stored, face, extra):
    incoming(g, cp, 0)
    a = face%65536//16
    dx, dz = SIN[a], SIN[(a+1024)%4096]
    base = 310.3404846191406
    travel = extra*base + 1.35*extra*(extra-1)/2
    speed = base + 1.35*extra
    x,_,z = g.read("gMarioState.pos")
    pos = (x-dx*travel, y+2*extra*(2*age-extra-1), z-dz*travel)
    vel = (dx*speed,-4*(age-extra),dz*speed)
    for i,u in enumerate(pos):
        g.write(f"gMarioState.pos[{i}]",u)
        g.write(f"gMarioObject.header.gfx.pos[{i}]",u)
        g.write(f"gMarioState.vel[{i}]",vel[i])
    g.write("gMarioState.faceAngle[1]",face)
    g.write("gMarioState.slideYaw",stored)
    g.write("gMarioState.actionTimer",age-extra)
    g.write("gMarioState.forwardVel",speed)
    g.write("gMarioState.slideVelX",vel[0])
    g.write("gMarioState.slideVelZ",vel[2])
    g.write("gMarioState.peakHeight",y+2*age*(age-1))


def replay(g, s, cp, case=None, extra=0, report=False, success=True):
    g.load_state(cp)
    if case:
        initial(g,cp,*case,extra)
    sticks = HIGH if extra else [(9,60)]+list(ref["STICKS"])
    pads = [CENTER]*(2+extra)+[(0,x,y) for x,y in sticks]
    pads += list(ref["LOW"]["TAILS"]["delayed"])[59:174]
    assert len(pads) == 177+extra
    events = {}
    for i,m in enumerate(pads,-2-extra):
        p = advance(g,s,m,True)
        if not p:
            break
        check_a(g,True)
        if report and i<=3:
            print(i,*(p[k] for k in ("floor","action","speed","yaw","x","y","z","pushes")))
        if success:
            if i<-1:
                assert p["act"]==AIR and g.read("gMarioState.slideYaw")==case[2]
            if i in (-1,2):
                assert p["action"]=="butt slide" and p["floor"]=={ -1:1510, 2:1033 }[i]
            if i in (0,3):
                assert p["act"]==AIR and p["floor"]==1653 and p["speed"]>300
                assert g.read("gMarioState.actionTimer")==g.read("gMarioState.actionState")==0
            if i==0:
                assert same_query(g,s)==(1,"1:903/1034")
        for e in {"box","child","pickup"}.intersection(p["events"]):
            events.setdefault(e,i)
    print("supplied",case,"earlier by",extra,"events",events)
    assert events == ({"box":62,"child":71,"pickup":174} if success else {})


if __name__=="__main__":
    game, surfaces, state = start(True)
    for extra in (0,3):
        replay(game,surfaces,state,extra=extra,success=False)
    for stored in (-14225,-14216):
        replay(game,surfaces,state,(12,-2270.000244140625,stored,-14224))
    for age,y in [(10,-2285.5),(11,-2279),(12,-2270.000244140625),
                  (13,-2264),(14,-2256),(15,-2248),(16,-2240),(17,-2232),(18,-2224)]:
        for angle in (-14216,-14225):
            replay(game,surfaces,state,(age,y,angle,angle),success=angle==-14216)
    replay(game,surfaces,state,(18,-2224,-14216,-14216),extra=3,report=True)

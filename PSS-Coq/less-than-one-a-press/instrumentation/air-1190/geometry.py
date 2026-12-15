"""A local no-landing screen for unpushed exits near the 1190 return.

This conditional geometry calculation and prepared JP checks are outside
Rocq. The screen ends on leaving the local window, changing the assumed
direction, changing action, or touching a floor. It allows simultaneous
static pushes. It does not cover a later return to the window.
"""
import argparse
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
START = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
CTRL = runpy.run_path(str(HERE.parent/"air-1044/return.py"))
REV = runpy.run_path(str(HERE.parent/"bend-1802/reverse.py"))
W = REV["WALLS"]
M = runpy.run_path(str(HERE.parent/"into-1185/budget.py"))["read"](REV["PRIOR"]["dump"])
A,_,C,K = W[1034][0]
TOL = F(1,10)


def distance(x,z):
    return A*x+C*z+K


def screen():
    # End a ground quarter at X in [919,993], Z >= -5614, with
    # -2370 <= Y <= -2352 and no wall pushes. Assume ordinary 24 and
    # 50 queries without skipped triangles. The upper query at Y+60
    # falls inside the projected strip of 1034/1038, even allowing
    # one vertical unit of slack on the outer edges. Assume coverage
    # of their shared diagonal. No unpushed point can have d >= -49.9,
    # allowing 0.1 error in the distance test.
    assert W[1038][0] == W[1034][0] and F(".47")<A<F(".5") and C<0
    corners = {(x,y) for i in (1034,1038) for x,y,z in W[i][1]}
    assert corners=={(656,-2459),(656,-2357),(993,-2369),(993,-2267)}
    for x,y in product((919,993),(-2370,-2352)):
        bottom = -2459+F(90*(x-656),337)
        assert bottom+1 < y+60 < bottom+101
        assert distance(x,-5614)<1
    # The next input repeats the same two queries in reverse order
    # at the same position. No movement or wall changes in between.
    # Require that the first air quarter decreases d by at least 24.
    # Later quarters need only preserve that decrease, including all
    # rounding, instead of decreasing it by another 24 each time.
    box = (550,993,-5614,-5340)
    probes = (-2600,-2100)
    possible = {i for i in W if REV["contact_box"](box,i,probes)}
    assert possible=={900,901,903,904,1034,1038,1037,1042}
    limit = -50+TOL-24
    assert limit < -50-TOL
    # Express the other inward plane as r*d + s*x + t with r,s>0.
    # It also lies too far away to act. All remaining walls decrease d.
    assert W[1037][0]==W[1042][0]
    u,_,w,k = W[1037][0]
    r,s,t = w/C,u-w/C*A,k-w/C*K
    assert r>0 and s>0 and r*limit+s*993+t < -50-TOL
    for i in possible-{1034,1038,1037,1042}:
        u,_,w,_ = W[i][0]
        assert A*u+C*w < 0

    # In the positive X, negative Z quadrant, truncation toward zero
    # can only decrease d. The raw floor query must have d at least the
    # minimum on the integer grid below. Assume the height test permits
    # at most 78 units above the integer Y, plus 0.1 plane-height error.
    (a,b,c,k),vs = M[1033]
    assert (min(v[0] for v in vs),max(v[0] for v in vs)) == (656,993)
    assert (min(v[2] for v in vs),max(v[2] for v in vs)) == (-5798,-5544)
    grid = [(distance(x,z),x,z,-(a*x+c*z+k)/b)
            for x,z in product(range(656,994),range(-5798,-5543))
            if REV["contains"](vs,x,z)]
    # With a decrease of 48 even an unrestricted floor test misses 1033.
    whole = min(q[0] for q in grid)
    assert whole > -50+TOL-48
    print("Whole 1033 projection needs d >=",float(whole))
    for y,drop in ((-2367,24),(-2352,40)):
        # Require Y <= y at every landing test. The tighter distance
        # bound still excludes all inward walls on the taller branch.
        bound = -50+TOL-drop
        low,x,z,_ = min(q for q in grid if q[3]<=y+78+TOL)
        assert low>bound
        print("Y <=",y,"floor 1033 needs d >=",float(low),"at",x,z,"air d <=",float(bound))


def heading(game):
    # First freefall update at high positive speed. With no wind, no
    # action change or extra movement, allow 2.86 loss, sideways speed
    # +/-10 and 0.01 error in d per quarter. Check full JP angle bins.
    def sine(i):
        return F(game.read(f"gSineTable[{i%4096}]"))
    def drop(i,s):
        dx,dz=sine(i),sine(i+1024)
        along,side = A*dx+C*dz, A*dz-C*dx
        assert along<0
        return (-(s-F("2.86"))*along-10*abs(side))/4-F(".01")
    for lo,hi,s,threshold in ((-16000,-10500,250,24),(-14000,-9800,260,40),
                               (-12116,-12116,F(272.60260009765625),50)):
        value=min(drop(i,s) for i in range(lo//16,hi//16+1))
        print("Facing",lo,hi,"speed >=",float(s),"first d decrease >=",float(value))
        assert value>threshold


def replay(movie,held):
    game,floors = START["start"](movie,held)
    if held:
        heading(game)
    entry = START["ENTRY"]
    def read(f):
        return game.read("gMarioState."+f)
    def step(pad=START["N"]):
        START["tick"](game,pad,held)
        return [e["surface"]+683 for e in entry["pushes"](game)]
    last,a,b,c,point,speed,yaw,_ = CTRL["ROUTES"]["corner"]
    pads = entry["controls"](HERE.parent/"into-1042/inputs.csv",3585)["fast42"]
    pads[17:19] = [(0,*a),(0,*b)]
    pads[41] = (8,*c)
    for j in range(3585,last):
        step(pads[j-3585] if j-3585<len(pads) else START["N"])
    assert last==3714 and floors[read("floor")]==1510
    x,y,z = read("pos")
    assert (x,y,z)==(1058.12451171875,-2364.39208984375,-5641.46240234375)
    cp = game.save_state()
    for j in range(1025):
        game.load_state(cp)
        # j=0 is the controller route. All others supply only Z at 3713.
        assert int(z-j/2048)==int(z)
        if j:
            game.write("gMarioState.pos[2]",z-j/2048)
        w = step()
        qx,qz = point[0],point[2]-j/2048
        f = REV["f32"]
        d = f(f(f(qx*float(A))+f(qz*float(C)))+float(K))
        assert (d < -50)==(j<=800)
        if j<=800:
            assert not w and read("action")==CTRL["AIR"] and read("floorHeight")==-8191
            assert read("pos[0]")==qx and read("pos[2]")==qz
            assert -2370<=read("pos[1]")<=-2367
            if j==0:
                assert read("pos")==point and read("forwardVel")==speed and read("faceAngle[1]")==yaw
        else:
            p = entry["pushes"](game)[0]["from"]
            assert w[0]==1038 and (p[0],p[2])==(qx,qz)
            assert read("action")==CTRL["DECEL"] and floors[read("floor")]==1511
        if j in (0,800,801):
            print("held",held,"k",j,"ground d",d,"end",read("pos"),"walls",w)
        if j<=800:
            assert step()==[903]
            p,q,h = entry["pushes"](game)[0]["from"]
            assert q==read("pos[1]")+30
            assert distance(qx,qz)-distance(p,h)>52
            assert floors[read("floor")]==1653
    print("801 unpushed freefalls, 224 grounded 1038 contacts")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    args=ap.parse_args()
    screen()
    for held in (False,True):
        replay(args.movie,held)

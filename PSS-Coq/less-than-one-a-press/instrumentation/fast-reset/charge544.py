"""Upper-road gain and release checks. See charge544.md."""
from pathlib import Path
import argparse
from collections import defaultdict
from fractions import Fraction as Q
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_arch_sticks import AIR, SLIDE, EXPECTED
from rory_arch import A, B, E, UP, CENTER, advance, archpad, charged, check_a, enter, tick


def upper_geometry(surfaces):
    """Broad overlap with the upper strip, including clearance for a query."""
    fronts = defaultdict(list)
    faces = {}
    for line in surfaces.read_text().splitlines():
        fields = line.split()
        i = int(fields[0])
        a,b,c,d = map(float,fields[1:5])
        faces[i] = a,b,c,d
        axes = [list(map(int,fields[k::3])) for k in (5,6,7)]
        if abs(b)>.01 or c<=0:
            continue
        if all(min(v)<=hi and max(v)>=lo for v,(lo,hi) in zip(
                axes,[(1200,2550),(-2010,-1050),(-2699,2450)])):
            z, = set(axes[2])
            fronts[z].append(i)
    print("Positive Z wall planes",dict(fronts))
    assert set(fronts)=={1715,83,-1668}
    for i in (1246,1247,1230,1231):
        a,b,c,_ = faces[i]
        assert a==0 and 5.3*abs(c)<.028
    assert faces[1220]==faces[1541]
    a,b,c,_ = faces[1220]
    assert a==0 and 5.3*abs(c)-.4 < .1263
    return b


def direct(movie,grade):
    # Controller reference before (543) and immediately after (544) B.
    g,s = enter(movie,True)
    for n,pad in E["inputs"](E["pads"](movie)[:479],True):
        if n>461:
            tick(g,(pad[0]&~A,*pad[1:]),True)
            check_a(g,True)
    for n in range(480,544):
        if n<=501:
            pad = (B if n==480 else 0,-120,44)
        elif n==502:
            pad = (0,-110,127)
        else:
            pad = (UP,0,0) if n==503 else CENTER
        p = advance(g,s,pad,True)
        check_a(g,True)
    assert p["action"]=="braking" and p["yaw"]==-31412 and p["floor"]==1220
    q = advance(g,s,(B,0,0),True)
    check_a(g,True)
    assert q["action"]=="butt slide air" and q["speed"]==69.65840911865234
    for n,r in [(543,p),(544,q)]:
        print(n,*(r[k] for k in ("x","y","z","speed","yaw","action")))
    k = (p["yaw"]&65535)>>4
    vx,vz = [Q(g.read(f"gSineTable[{j}]")) for j in (k,(k+1024)%4096)]
    assert vx<0 and vz*Q(grade)<Q("-.986")
    x,z = Q(p["x"]),Q(p["z"])
    # Necessary bins only. The right post is a mirrored comparison point,
    # without a claim of access or a way to choose a heading there.
    table = [Q(g.read(f"gSineTable[{j}]")) for j in range(4096)]
    for old_x in (1480,2251):
        bins = []
        for j in range(2048,3072):
            dx,dz = -table[j],-table[(j+1024)%4096]
            if (old_x-x-1)*dz <= (-1644-z+1)*dx and (old_x-x+1)*dz >= (-1644-z-1)*dx:
                bins.append(16*j-65536)
        print("Necessary yaw bin starts from",old_x,-1644,bins)
    for old_z in (-1618,-1644,-1668,-1719,-1769):
        # One total unit of displacement error on each axis.
        prior = x+(old_z-z)*vx/vz
        print("Z",old_z,"ideal X",float(prior))
        assert 1545 < prior-1-vx/vz < prior+1+vx/vz < 1567
    # Assume at most .127 speed gain per full update and positive downhill
    # braking with cumulative Z error <=1 over each tested suffix.
    for v in (Q(p["speed"]),Q(100),Q(200),Q("272.8"),Q("295.8")):
        for n in range(1,20):
            length = Q(".986")*(n*v-Q(".127")*n*(n-1)/2)
            if length > -1618-z+1:
                print("arrival",float(v),"at most",n-1,"updates, start >=",
                      float(v-(n-1)*Q(".127")))
                break
        else:
            raise AssertionError("No length bound")


def releases(movie):
    g,_ = charged(movie,True,2090)
    read = lambda name:g.read("gMarioState."+name)
    for n in range(2090,2104):
        if n in EXPECTED:
            start = g.save_state()
            states = set()
            count = 0
            for x in range(-128,128):
                for y in range(-128,128):
                    g.load_state(start)
                    tick(g,(B,x,y),True)
                    act = read("action")
                    assert act in (AIR,SLIDE)
                    if act==AIR:
                        count += 1
                        assert read("vel[1]") == 0
                        states.add((*read("pos"),read("forwardVel"),read("faceAngle[1]")))
            limits = [(min(v),max(v)) for v in zip(*states)]
            print("B poll",n,"air",count,"XYZ, speed, yaw",limits,flush=True)
            assert (count,limits[3][1]) == EXPECTED[n]
            assert limits[0][1] <= 1480 and limits[2][0] >= -1880
            assert limits[3][0] > 260 and limits[3][1] < 274
            assert limits[4] == (-25080,-24069)
            g.load_state(start)
        tick(g,archpad(n),True)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--launches",action="store_true")
    args = ap.parse_args()
    grade = upper_geometry(Path("build/pss-tyler/corner-study/surfaces"))
    direct(args.movie,grade)
    if args.launches:
        releases(args.movie)

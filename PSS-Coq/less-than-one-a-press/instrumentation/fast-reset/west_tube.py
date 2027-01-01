"""Controller-independent outer cover of the post-reflection motion on 1406.

Run from PSS-Coq/less-than-one-a-press with the normal static calculator
export. This checks a conditional bound, without creating any game states.
The arithmetic in the cuboids matches WestRange.v (outward to millionths).
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import argparse

U = 1_000_000
PEAK = F("-3906.93408203125")
# Each row is the X range followed by the correlated Z range at speed four.
# The actual coverage is checked against every relevant direction-table bin.
SPEEDS = [
    (109000, 150000, -3998525, -3997176),
    (150000, 190000, -3997197, -3995474),
    (190000, 222000, -3995495, -3993824),
    (222000, 255000, -3993845, -3991853),
    (255000, 290000, -3991874, -3989463),
    (290000, 330000, -3989484, -3986354),
    (330000, 380000, -3986375, -3981899),
    (380000, 440000, -3981920, -3975716),
    (440000, 520000, -3975737, -3966045),
    (520000, 640000, -3966066, -3948458),
    (640000, 850000, -3948479, -3908634),
    (850000, 1200000, -3908655, -3815746),
    (1200000, 1700000, -3815767, -3620763),
    (1700000, 2400000, -3620784, -3199990),
    (2400000, 3500000, -3200010, -1936481),
    (3500000, 4000000, -1936502, 230000),
]
X0 = -6794500000, -6794300000
Z0 = -2674584000, -2672000000
CUTS = (-51, -40, -30, -20, -10, 0, 10, 20, 30, 40, 51)
PROBES = list(zip(CUTS, CUTS[1:]))


def single(q):
    """Round an exact rational to binary32, ties to even. Normal range here."""
    if q == 0:
        return F(0)
    q = F(q)
    e = abs(q.numerator).bit_length() - q.denominator.bit_length()
    if abs(q) < F(2)**e:
        e -= 1
    assert -126 <= e < 127
    ulp = F(2)**(e-23)
    return round(q / ulp) * ulp


def dataset(path):
    records = {}
    for line in (path / "surfaces").read_text().splitlines():
        k, *args = line.split()
        coeff = tuple(single(F(a)) for a in args[:4])
        vertices = tuple(zip(*[iter(map(int, args[4:]))]*3))
        assert len(vertices) == 3 and int(k) not in records
        records[int(k)] = coeff, vertices
    assert len(records) == 1126
    text = (path / "trig_tables.inc.c").read_text()
    sine = text.split("{", 1)[1].split("}", 1)[0]
    table = [single(F(x.strip().removesuffix("f"))) for x in sine.split(",")]
    assert len(table) == 5120
    arc = text.split("gArctanTable[] = {", 1)[1].split("}", 1)[0]
    arctan = list(map(int, arc.strip().rstrip(",").split(",")))
    assert len(arctan) == 1025

    def yaw(a, b):
        assert a >= 0 and b > 0
        i = int(single(single(min(a,b)/max(a,b))*1024 + F(1,2)))
        return arctan[i] if a <= b else 16384-arctan[i]

    ax, _, az, _ = records[1130][0]
    assert yaw(ax, az) == 16099
    for idx in (1406,1408):
        ax, _, az, _ = records[idx][0]
        n = yaw(ax, az)//16
        m2 = single(single(ax*ax)+single(az*az))
        # Check the rounded square root using the neighbouring half-ULPs.
        root = F(4426215,33554432) if idx == 1406 else az
        half = F(1,2**27)
        assert F(1,8) < root < F(1,4) and single(root) == root
        assert (root-half)**2 < m2 < (root+half)**2
        gain = single(10*root)
        gx, gz = single(gain*table[n]), single(gain*table[n+1024])
        if idx == 1406:
            assert gx == F(11083818,33554432) and gz == F(10712980,8388608)
            assert F(329323,U) <= gx-F(".001") <= gx+F(".001") <= F(331324,U)
            assert F(1276086,U) <= gz-F(".001") <= gz+F(".001") <= F(1278087,U)
        else:
            assert gx == 0 and gz == single(10*az)
            assert F(1398247,U) <= gz-F(".001") <= gz+F(".001") <= F(1400248,U)
    bounce_z(table, arctan)
    return records, table



def bounce_z(table, arctan):
    """Check the assumed Z inequality for ordinary west reflections.

    p,q are the unmodified attempted components. S is their exact length.
    Handle the usual nonreset case 4 <= S <= 100, before any speed cap.
    For smaller S this screen uses either a reset or an unchanged vector.
    """
    # Ratio division and add-0.5 errors, in units of the lookup index.
    assert F(1024,2**24) + F(1,2**14) < F(".0002")
    # Each of two squares and their sum has magnitude below 16384.
    # Divide the squared error by at least S for the square root error.
    # Four allowances cover sqrt, damping, storage and component rounding.
    assert 3*F(1,2**11)/4 + 4*F(1,2**16) < F(".001")*4
    count = 0
    for i,a in enumerate(arctan):
        for sector,h in enumerate((a,16384-a,16384+a,32768-a,32768+a,
                                    49152-a,49152+a,65536-a)):
            if not 32483 <= h <= 65251:
                continue
            c = table[((64966-h)//16+1024)%4096]
            positive = sector in (0,1,6,7)  # q >= 0
            minor = sector in (1,2,5,6)     # |q| <= |p|
            # Maximize signed q/S over the whole ratio interval.
            hi = min(F(1), (i+F(".5002"))/1024)
            lo = max(F(0), (i-F(".5002"))/1024)
            r = hi if positive == minor else lo
            q2 = (r*r if minor else 1)/(1+r*r)
            target = (F(".9")*c+F(".004"))/(F(".9") if positive else 1)
            # min(q/S, .9 q/S) <= .9 c + .004, using rational squares.
            if positive:
                assert target >= 0 and target*target >= q2
            else:
                assert target >= 0 or target*target <= q2
            count += 1
    assert count == 4101
    print(count, "ordinary reflection angle intervals")

def starts(records, table):
    # WestRange.last and .first use the opposing tests on the shared edge.
    assert records[1408][1] == ((-6841,-3890,-2797),(-6869,-4034,-1778),(-6460,-4034,-1778))
    assert records[1406][1] == ((-6439,-3913,-2723),(-6841,-3890,-2797),(-6460,-4034,-1778))
    assert records[1130][1] == ((-6841,-3890,-2797),(-6841,-3788,-2797),(-6869,-3931,-1778))
    assert F(".991") <= records[1406][0][1] <= F(".992")
    # If the previous 1408 integer Z were <= -2672, X would be <= -6795.
    # If the new 1406 integer Z were >= -2671, X would be >= -6793.
    assert 1019*47 > 381*125 and 1019*47 < 381*126
    assert 1019*74 - 28*894 < 50950 and 1019*75 - 28*894 > 51000
    # With WestRange.shift the displacement on that last update is bounded.
    gz = single(10*records[1408][0][2])
    assert gz >= F("1.399")
    assert (F("-4.001")+gz-F(".001"))*F("1.000002")*F(".992")-F(".001") >= F("-2.584")
    for d, z in product((50950, 51000), Z0):
        x = F(d*U - 28*(z+1778*U), 1019) - 6869*U
        assert X0[0] <= x <= X0[1]
    # Wall normal +16099. Here yaw is the integer slide yaw just before
    # common_slide_action reflects, without inferring it from a supplied pose.
    bins = {(2*16099 + 32768 - yaw) // 16 for yaw in range(32483, 49153)}
    assert bins == set(range(988, 2031))
    counts = Counter()
    for i in bins:
        vx, vz = 4 * table[i] * U, 4 * table[i+1024] * U
        assert vx*vx+vz*vz <= F("16.01")*U**2
        box, = [row for row in SPEEDS if row[0] <= vx <= row[1] and row[2] <= vz <= row[3]]
        counts[box] += 1
    assert len(counts) == len(SPEEDS)
    print(len(bins), "direction bins in", len(counts), "velocity cuboids")
    # Splitting Z preserves enough of the relation with X to rule out
    # the high corner cell at the *second quarter* of the second movement.
    boxes = []
    for z1,z2 in ((Z0[0],-2674000000),(-2674000000,Z0[1])):
        xmin = (50950*U-28*(z2+1778*U))//1019 - 6869*U
        for a,b,c,d in SPEEDS:
            boxes.append(((xmin,X0[1]), (z1,z2), (a,b), (c,d)))
    return boxes


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def mul(a, b, denominator=1000):
    corners = a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]
    return min(corners)//denominator, -((-max(corners))//denominator)


def steer(vx, vz, t, mixed=False, approach=False):
    # First two movements use 10 subranges each. Loss depends on that
    # same lateral input, as in WestRange.friction.
    k = max(0, t[0], -t[1])
    loss = 950000, 1000002-4*k*k
    a = add(vx, mul(vz, t))
    b = add(vz, mul(a, (-t[1], -t[0])))

    def adjust(p, g):
        q = add(mul(p, (998,1002)), g)
        return mul(mul(q, loss), (1,1))
    if approach:
        return adjust(a, (-1000,1000)), adjust(b, (1398247,1400248))
    if mixed:
        return adjust(a, (-1000,331324)), adjust(b, (1276086,1400248))
    return adjust(a, (329323,331324)), adjust(b, (1276086,1278087))


def move(axis, v, q, mixed=False):
    # Endpoints at q/4 of the full movement. Round outwards in millionths.
    hi = mul(v, ((990 if mixed else 991)*q,992*q), 4000)
    return add(axis, add(hi, (-250*q,250*q)))


def cells(iv):
    assert iv[1] < 0
    return range(-((-iv[0])//U), -((-iv[1])//U)+1)


def plane(c, x, z):
    nx,ny,nz,d = c
    return single(-single(single(single(nx*x)+single(nz*z))+d)/ny)


def covers(triangle, i, j, sign):
    for (x,_,z),(a,_,b) in zip(triangle, triangle[1:]+triangle[:1]):
        if sign*((z-j)*(a-x) - (x-i)*(b-z)) < 0:
            return False
    return True

XW, ZW = (-6795,-6743), (-2679,-2613)
YW = (-3920,-3897)


def make_lookup(records):
    # Filter by vertex box once, then evaluate each integer projection.
    nearby = []
    for idx, (c, v) in records.items():
        if abs(c[1]) > F(".01") and all(
            min(p[k] for p in v) <= a[1] and a[0] <= max(p[k] for p in v)
            for k, a in ((0,XW),(2,ZW))
        ):
            nearby.append((idx,c,v))

    @lru_cache(None)
    def at(i,j,mixed=False):
        assert XW[0] <= i <= XW[1] and ZW[0] <= j <= ZW[1]
        floors = {}
        for idx,c,v in nearby:
            if not covers(v, i, j, 1 if c[1] > 0 else -1):
                continue
            h = plane(c,i,j)
            if c[1] < 0:
                assert h > YW[1]+160, (idx,i,j,h)
            elif idx not in (1652,1653):
                floors[idx] = h
            else:
                assert h == -8191  # PSS kill plane below the road
        expected = {1406,1408} if mixed else {1406}
        assert floors and set(floors) <= expected, (i, j, floors)
        assert all(YW[0] <= h <= YW[1] for h in floors.values())
        assert YW[1]-int(YW[0])+1 < 78 and YW[1]-YW[0] < 100
        return max(floors.values())
    return at


def walls(records):
    # The release has D >= 50950. Given the checked component bounds,
    # each quarter gains at least this much in D.
    dd = (1019*(F(".991")*F(".21")-F(".001")) -
          28*(F(".992")*F("2.8")+F(".001")))/4
    assert dd > 33
    # Conservative absolute offset rounding allowance, including each
    # binary32 multiply/add, for unit normals and origins in the scene.
    for idx,(c,vs) in records.items():
        nx,ny,nz,d = c
        if abs(ny) > F(".01"):
            continue
        ys = [p[1] for p in vs]
        y = YW[0]+30, YW[1]+60
        if min(ys)-5 > y[1] or max(ys)+5 < y[0]:
            continue
        assert abs(nx) <= 1 and abs(nz) <= 1 and abs(d) <= 16384
        vals = [nx*i+ny*j+nz*k+d for i,j,k in product(XW,y,ZW)]
        if min(vals)>F("50.01") or max(vals)<-F("50.01"):
            continue
        if idx in (785,1130):
            assert nx > 0 and ny == 0
            offsets = [nx*((50950+dd-28*(k+1778))/1019-6869)+nz*k+d for k in ZW]
            assert min(offsets) > F("50.01")
            print(idx, "minimum pre-rounding offset", float(min(offsets)))
        else:
            # Two other distant walls have overlapping infinite planes.
            # Their positive Z normals use the (X,Y) projection.
            assert idx in (1400,1401) and nx == 0 and nz == 1
            assert any(min((b-j)*(c-a)-(a-i)*(e-b) for i,j in product(XW,y)) > 1024
                       for (a,b,_),(c,e,_) in zip(vs,vs[1:]+vs[:1]))


def continuous(c,x,z):
    a,b,w,d = c
    return -(a*x+w*z+d)/b


def tail(records):
    """Rational constants for the HillFuel.cost argument in west-tube.md.

    No work credit is taken for damping beyond the HillFuel inequality.
    The calculation includes switching between the two supports and integer
    floor projection, which may disagree near their shared edge.
    """
    c6, c8 = records[1406][0], records[1408][0]
    initial = F("16.01")+20*(continuous(c6,F(X0[0],U),F(Z0[0],U))-PEAK)
    assert initial <= F("8.22")
    for k, other in [(1406,c8),(1408,c6)]:
        c,v = records[k]
        nx,ny,nz,d = c
        ox,oy,oz,_ = other
        gx,gz = (F(11083818,33554432),F(10712980,8388608)) if k == 1406 else (0,single(10*nz))
        # At an integer lookup in a triangle, the gap between two affine
        # functions is at most the largest value at that triangle's vertices.
        assert all(-7000 <= x < 0 and -3000 <= z < 0 for x,_,z in v)
        gap = max(F(0), *(continuous(c,x,z)-continuous(other,x,z) for x,_,z in v))
        assert gap <= F(".0002")
        skew = gap+max(0, nx/ny-ox/oy)+max(0, nz/ny-oz/oy)
        assert skew <= F(".034")
        # Headroom.height uses two products, two adds, one division.
        # Products and their sum have magnitude < 1024, final sum and
        # quotient < 8192, so allow 2^-14 and 2^-12 respectively.
        assert 0 <= 7000*nx+3000*nz < 1023 and nx >= 0 and nz >= 0
        assert F(".99") <= ny <= 1 and abs(d) < 4500
        floor_error = (3*F(1,2**14)+F(1,2**12))/ny + F(1,2**12)
        assert floor_error+gap < F(".001")
        for limit, lo, edge, rate in [(12,".991",False,"1.48"),
                                      (16,".990",True,".736"),
                                      (103,".990",True,".012")]:
            if not edge and k == 1408:
                continue
            scales = F(lo), F(".992")
            def residual(g,n):
                return max(abs(g-10*n*r/ny) for r in scales)
            error = 2*limit*(residual(gx,nx)+residual(gz,nz))+F(".02")*(nx+nz)/ny
            if edge:
                error += 20*F(".034")
            assert gx*gx+gz*gz <= F("1.4")**2
            if limit == 103:
                # Cauchy, using the vector norm R instead of separate
                # component bounds, gives a sharper rate .869-.0059 R.
                assert 4*(residual(gx,nx)**2+residual(gz,nz)**2) <= F(".0059")**2
                assert (F(".95")*(gx*gx+gz*gz)-F(".1")-20*F(".034")
                        -F(".02")*(nx+nz)/ny >= F(".869"))
            pay = F(".95")*(gx*gx+gz*gz)-F(".1")-error
            assert pay >= F(rate)
    e8 = initial-4*(F("1.48")+F(".736"))
    assert e8 <= F("-.649")
    assert F("16.01")-20*F(".82") <= F("-.39")
    assert F("-.39")+20*F(".001") < 0
    print("E start at most",float(initial),"E after eight at most",float(e8))


def late_reset(records):
    """First reset that might undo the energy bound, under stated wall rules."""
    planes = [records[k][0] for k in (1406,1408)]
    def roof(d,z):
        x = (d-28*(z+1778))/1019-6869
        return min(continuous(c,x,z) for c in planes)

    # Along either wall projection H decreases as D or Z increases.
    for nx,ny,nz,_ in planes:
        assert nx >= 0 and nz > nx*F(28,1019) and ny > 0
    assert roof(51000,F("-2677.54")) > PEAK-F(".02")
    assert roof(50950,F("-2671.365")) < PEAK-F(".82")
    assert roof(51000,F("-2671.366")) > PEAK-F(".82")
    assert F("-6794.453") < (50950-28*(F("-2671.365")+1778))/1019-6869
    assert (51000-28*(F("-2677.54")+1778))/1019-6869 < F("-6794.233")

    # The upper limit on either support's X is -6439. With E <= -.39,
    # speed above 22.5 requires a position downhill of Z = -2574.
    for idx in (1406,1408):
        assert max(p[0] for p in records[idx][1]) <= -6439
    for c in planes:
        assert F("22.5")**2+20*(continuous(c,-6439,-2574)-PEAK) > F("-.39")

    # HillFuel.turn: a pre-slope vector of squared speed <= S^2+.04 and
    # a slope of magnitude <= 1.4 cannot break the S+1.41 envelope.
    assert F("4.01")**2 > F("16.01")
    assert F(4)**2+F(".04") < F("4.005")**2
    assert F("1.0000015")*(103+F("1.405")) < 103+F("1.41")
    assert F(".05001")*F("1.002") <= F(".050111")
    # Until a new boost, require nonincreasing response speed and
    # Z response >= min(q,.9q) - .005 R, R the attempted speed.
    # With nonnegative Z speed, no first reversal at speed <= 22.5.
    assert F(".9")*F(".95")*(F("1.276")-F(".050111")*F("22.5")) > F(".005")*F("23.91")

    def horizon(r, energy):
        # Lower bounds on all subsequent negative Z velocities and travel,
        # starting at any first reversal from nonnegative stored Z.
        vz = travel = 0
        for k in range(1,25):
            q = min(0, (F("1.002")*vz - F(".050111")*r + F("1.276")) * F("1.000002"))
            r += F("1.41")
            energy -= F(".869") - F(".0059")*r
            vz = q-F(".005")*r
            travel += F(".992")*q-F(".001")
            if k == 23:
                assert travel > -80
        assert energy < F("-16.4")
        print("Before reset, E by movement 24 <=", float(energy))

    horizon(F("16.5"), F("-.649"))
    horizon(F("4.01"), F("-.39"))
    assert F("-2666.993634")-F(".023") > F("-2671.365")
    assert -2574-80 > F("-2671.365")

    # The last low reset can start uphill. Even granting vz = -4.01,
    # the next five unboosted movements must restore positive Z speed.
    r = F("4.01")
    vz = -r
    travel = 0
    for k in range(1,6):
        a = F("1.002")*min(vz,0) - F(".050111")*r + F("1.276")
        q = min(F("1.000002")*a, F(".95")*a)
        travel += F(".992")*min(q,0)-F(".001")
        r += F("1.41")
        vz = min(q,F(".90")*q)-F(".005")*r
    assert vz > 0 and travel > F("-6.21")
    assert -2665+travel-F(".023") > F("-2671.365")
    print("Minimum Z travel over first five after low reset",float(travel))


def repeat(records, table):
    """Closure of the seam boxes under repeated west-wall resets.

    Additional response hypotheses are listed in west-tube.md. A reset
    completes an update and starts a new segment. The heart of this check
    excludes D <= 51000 AND Z < -2674.584 at the *next* reset.
    """
    def plane8(z):
        return continuous(records[1408][0],0,z)

    def energy(initial, speed, n):
        return initial-sum(F(".869")-F(".0059")*(speed+F("1.41")*k)
                           for k in range(1,n+1))

    # From 1408 at Z > -2672, or a downhill start on 1406 in the gate.
    assert F("16.01")+20*(plane8(-2672)-PEAK) < F("1.405")
    assert F("16.01")+20*(plane8(F("-2674.584"))-PEAK) < F("8.707")
    small = F("4.01")
    assert energy(F("1.405"),small,2) < F("-.26")
    assert energy(F("1.405"),small,3) < F("-.39")
    assert energy(F("1.405"),small,25) < F("-16.4")
    assert energy(F("8.707"),small,12) < F("-.39")
    assert energy(F("8.707"),small,37) < F("-16.4")
    assert energy(F("-.649"),F("16.5"),24) < F("-16.4")
    assert small + 11*F("1.41") <= F("22.5")
    assert F(".95")*(F("1.276")-F(".050111")*F("22.5"))*F(".99")-F(".001") > F(".024")

    # Once E <= -.39, a reset above the low band gives a cumulative
    # steering budget via f <= 1.0000015 - 4*t^2. See HillFuel.pay.
    assert F("1.0000015")*(10201+F(".04")) <= 10201+F(".056")
    assert F("1.002")*F("1.000002") < F("1.00201")
    assert F("1.276")*F(".95")*F(".9")-103*F(".005")-101*F(".00201") > F(".37")
    credit = (F("16.4")-F(".39"))/4
    depth = F("1.003")**2*credit/(4*F(".37"))
    assert depth < F("2.73") and -2574-24*(F(".992")*depth+F(".001")) > F("-2674.584")

    # Eight-update lower bounds starting on 1408 allow a transient rise.
    # Until velocity becomes positive, use the upper normalization bound
    # on a negative Z component of horizontal velocity.
    r, v, z = small, -small, F(-2672)
    for _ in range(8):
        a = v*(F("1.002") if v<=0 else F(".998")*(1-F(".05001")**2))
        a += F("1.276")-F(".050111")*r
        q = min(F("1.000002")*a,F(".95")*a)
        z += min(F(".99")*q,F(".992")*q)-F(".001")
        r += F("1.41")
        v = min(q,F(".9")*q)-F(".005")*r
    assert v > 0 and z-F(".024") > F("-2674.584")

    # Treat both possible starting floors separately on every update.
    def walk(d,z,vx,vz,floor,n):
        a,b = steer(vx,vz,(-51,51),approach=(floor==1408))
        xlow = move((0,0),a,4,True)[0]
        zlow = move((z,z),b,4,True)[0]
        if n==1:
            zlow = max(zlow,z-2584000)  # WestRange.shift
        dl = max(50950*U,d+1019*xlow+28*(zlow-z))
        assert dl > 51000*U or zlow >= Z0[0], (n,dl,zlow,a,b)
        if n==7:
            return 1
        # If the action could reflect without restoring four, conservatively
        # forget X speed and apply the lower Z response inequality.
        if dl<=51000*U and max(p*p for p in a)+max(p*p for p in b)>=16*U*U:
            cap = 4010000+1410000*n
            a = (-cap,cap)
            b = (min(b[0],9*b[0]//10)-cap//200,cap)
        return (1 + walk(dl,zlow,a,b,1406,n+1)
                + walk(dl,max(zlow,-2672*U),a,b,1408,n+1))

    bins = {(64966-yaw)//16 for yaw in range(32483,65252)}
    assert bins == set(range(-18,2031))
    for i in bins:
        p,q = 4*table[i%4096],4*table[(i+1024)%4096]
        assert p*p+q*q < F("16.01")
        if i<=988:
            assert q>=0  # all remaining downhill reflected directions
    total = 0
    for i in range(-18,2031,16):
        def enclosure(off):
            vals = [4*table[(j+off)%4096]*U for j in range(i,min(i+16,2031))]
            return min(vals)//1,-((-max(vals))//1)
        total += walk(50950*U,-2672*U,enclosure(0),enclosure(1024),1408,1)
    print(total, "1408 return boxes in",len(bins),"direction bins, minimum Z on 8", float(z))

def check(path):
    records, table = dataset(path)
    boxes = starts(records, table)
    walls(records)
    height = make_lookup(records)
    assert height(-6793,-2678) == PEAK and height(-6794,-2678) > PEAK
    for x,z,_,_ in boxes:
        for cell in product(cells(x),cells(z)):
            assert height(*cell) <= PEAK
    count = 0
    mid = set()
    levels = set()
    for n in range(1,5):
        follow = []
        for (x,z,vx,vz),t in product(boxes, PROBES if n<=2 else [(-51,51)]):
            a,b = steer(vx,vz,t)
            assert all(-12*U <= v <= 12*U for v in a+b)
            assert a[0] >= 210000 and b[0] >= -2800000
            for q in range(1,5):
                i,j = move(x,a,q),move(z,b,q)
                assert XW[0]*U <= i[0] <= i[1] <= XW[1]*U
                assert ZW[0]*U <= j[0] <= j[1] <= ZW[1]*U
                for cell in product(cells(i),cells(j)):
                    h = height(*cell)
                    assert h <= PEAK, (n,q,cell,h)
                    mid.add(cell)
                    if q == 4:
                        levels.add(cell)
                count += 1
            follow.append((i,j,a,b))
        boxes = follow
        low = min(s[1][0] for s in boxes)
        speed = min(s[3][0] for s in boxes)
        assert low >= -2678999000
        print(n, len(boxes), "boxes, min Z", low/U, "min stored Z speed", speed/U)
    assert speed >= 842000
    assert (-6793,-2678) in levels and max(height(*ij) for ij in levels) == PEAK
    print(count, "quarter boxes,", len(mid), "quarter cells,", len(levels), "endpoint floor cells, highest Y", float(PEAK))
    # After four movements take the hull, allowing either floor.
    x,z,vx,vz = [(min(c[k][0] for c in boxes),max(c[k][1] for c in boxes)) for k in range(4)]
    swept = set()
    for n in range(5,9):
        vx,vz = steer(vx, vz, (-51,51), True)
        assert all(-16*U <= v <= 16*U for v in vx+vz)
        for q in range(1,5):
            i,j = move(x,vx,q,True), move(z,vz,q,True)
            assert XW[0]*U <= i[0] <= i[1] <= XW[1]*U
            assert ZW[0]*U <= j[0] <= j[1] <= ZW[1]*U
            assert 1019*(i[0]+6869*U)+28*(j[0]+1778*U) >= 51000*U
            for cell in product(cells(i),cells(j)):
                assert height(*cell, True) <= PEAK
                swept.add(cell)
        x,z = i,j
        print(n, min(z)/U, min(vz)/U)
    print(len(swept), "mixed floor cells")
    assert sum(max(a*a for a in v) for v in (vx,vz)) <= U**2*F("16.5")**2
    assert vz[0] > 0 and z[0] >= -2666993634
    tail(records)
    late_reset(records)
    repeat(records,table)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path, default=Path("build/t11-static"))
    check(parser.parse_args().directory)

"""Conditional east slide cuboids. Requires the PSS t11-static calculator export.
No replay state is supplied to the game. The CSVs are measurements only.
"""
from csv import DictReader
from functools import lru_cache
from itertools import product
from fractions import Fraction
from math import isqrt
from pathlib import Path
import re
from struct import Struct

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / "build/t11-static"
UNIT = 1_000_000
FLOAT = Struct(">f")


def f32(x):
    return FLOAT.unpack(FLOAT.pack(x))[0]


def enclose(a):
    n,d=a.as_integer_ratio()
    return (n*UNIT//d, -((-n*UNIT)//d))


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def neg(a):
    return -a[1],-a[0]


def mul(a,b):
    v=[x*y for x,y in product(a,b)]
    return min(v)//UNIT, -((-max(v))//UNIT)


def inflate(a,err):
    return a[0]-err,a[1]+err


def inside(a,v):
    n,d=v.as_integer_ratio()
    return a[0]*d <= n*UNIT <= a[1]*d


def union(a,b):
    return min(a[0],b[0]), max(a[1],b[1])


def load():
    faces={}
    for row in (DATA/"surfaces").read_text().splitlines():
        key,*cols=row.split()
        numbers=list(map(float,cols[:4]))
        vertices=list(map(int,cols[4:]))
        if vertices:
            faces[int(key)]=(numbers,[tuple(vertices[i:i+3]) for i in range(0,9,3)])
    text=(DATA/"trig_tables.inc.c").read_text()
    sine=[f32(float(s)) for s in re.findall(r"-?[\d.]+e[+-]\d+(?=f)",text)]
    assert len(sine)>=4096,len(sine)
    arcs=list(map(int,re.findall(r"\d+",text.split("gArctanTable[] = {")[-1])))
    assert len(arcs)==1025 and arcs==sorted(arcs) and len(faces)==1126
    return faces,sine,arcs


MESH,SINE,ARC=load()
WALL=MESH[1067][0]
assert WALL==MESH[1066][0]
NX,NZ,OFF=map(enclose,(WALL[0],WALL[2],WALL[3]))
# CrestReturn.forces, exact JP and US constants.
G={1409:(enclose(-14038405/67108864),enclose(9266932/8388608)),
   1412:(enclose(-9271451/33554432),enclose(12240410/8388608))}
UP=union(*(enclose(MESH[k][0][1]) for k in G))
PEAK=-3940.995849609375


def cells(a):
    assert a[1]<0
    return range(-((-a[0])//UNIT),-((-a[1])//UNIT)+1)


@lru_cache(None)
def floors(i,j):
    ok=[]
    for k in G:
        (a,b,c,d),p=MESH[k]
        if all((q[0]-i)*(r[2]-q[2])-(q[2]-j)*(r[0]-q[0])<=0
               for q,r in zip(p,p[1:]+p[:1])):
            h=f32(-f32(f32(f32(i*a)+f32(j*c))+d)/b)
            ok.append((k,h))
    assert ok,(i,j)
    return ok


@lru_cache(None)
def surface(ix,iz):
    a,b=set(),[]
    for i,j in product(ix,iz):
        for k,h in floors(i,j):
            a.add(k)
            b.append((h,i,j))
    return a,max(b)


def steer(vx,vz,floor,t=(-50010,50010)):
    # A signed lateral choice enters the asymmetric steering twice.
    # The outer disk couples available forward and lateral strength.
    # Hypothesis: (loss-.98)^2 + (.4*t)^2 <= .02001^2, loss in [0,1.001].
    a=min(abs(t[0]),abs(t[1])) if t[0]*t[1]>0 else 0
    u=isqrt(20010**2-((a*2)//5)**2)+5
    loss=(980000-u,980000+u)
    norm=(998000,1002000)
    x=add(vx,mul(t,vz))
    z=add(vz,neg(mul(t,x)))
    def scale(a,b):
        return mul(inflate(add(mul(a,norm),b),1000),loss)
    return tuple(map(scale,(x,z),G[floor]))


def wall_x(z):
    # Signed distance from the plane after a push is 50 +/- .005.
    rhs=add(add((49995000,50005000),neg(OFF)),neg(mul(NZ,z)))
    return mul(rhs,enclose(1/Fraction(WALL[0])))


def box(yaw,z):
    v=[(4*SINE[(a%65536)//16],4*SINE[((a+16384)%65536)//16]) for a in range(yaw[0],yaw[1]+1)]
    vx,vz=[(enclose(min(k))[0],enclose(max(k))[1]) for k in zip(*v)]
    return wall_x(z),z,vx,vz


def travel(x,vx):
    return add(x,inflate(mul(UP,vx),2000))


def parts(a,n):
    return [(a[0]+i*(a[1]-a[0])//n,a[0]+(i+1)*(a[1]-a[0])//n) for i in range(n)]


def adv(z,a,b):
    # Along the tangent of 1067, displacement is unchanged by wall pushes.
    # Reserve .01 in Z for plane-distance changes and numerical error.
    k=(243339,243340) # 137/563
    factor=(944096,944098)
    return add(z,inflate(mul(mul(add(b,neg(mul(k,a))),factor),enclose(MESH[1409][0][1])),10000))


FIRST=(-2611040000,-2610000000)
RELEASES=[(-29794,-16384,-2615500000),(-28500,-16384,-2616150000)]


def before():
    """All three lengths of continued upper wall pressure.

    Stop at the next reflection or at the first downhill movement. At each
    poll, allow the unreflected velocity to persist regardless of facing.
    Overlapping intervals include both raw steering endpoints.
    """
    bins=parts((-50010,50010),8)
    peak=[0]*3
    count=[0]*3
    fourth=10**12
    wallmin=10**12

    # Normal yaw is -18872, equivalent to unsigned 46664. If incoming
    # yaw >= 24819 and <= 32768, the new face stays in [24819,35742].
    # The turn toward that yaw from a face in [24307,35742] is at most
    # 512 and cannot be less than 512 unless the yaw itself is reached.
    # That angle to the wall is in [10922,21845], so no reflection.
    assert -16384-ARC[int(f32(WALL[2]/WALL[0])*1024+.5)]==-18872
    assert 46664-21845==24819 and 46664-10922==35742
    assert 24819-24307==512 and 35742-24819<16384
    assert 32768-24307<16384
    assert -4976-24818==RELEASES[0][0]

    def poll(z,vx,vz,n):
        nonlocal wallmin,fourth
        for t in bins:
            dx,dz=steer(vx,vz,1409,t)
            assert dx[0]>0
            # Multiplying by .9 cannot leave a speed greater than four.
            assert dx[1]**2+max(abs(u) for u in dz)**2 < (4400000)**2
            nz=adv(z,dx,dz)
            wallmin=min(wallmin,-add(mul(NX,dx),mul(NZ,dz))[1])
            peak[n]=min(peak[n],nz[0])
            count[n]+=1
            assert nz[1]<=-2611000000
            assert nz[0]>=RELEASES[int(n==2)][2]
            if n<2:
                assert dz[1]<0  # yaw lies in [16384,32768]
                poll(nz,dx,dz,n+1)
            else:
                # The third incoming yaw is below 23450. For negative
                # Z use atan(|Z|/X) and .51 allowance on the table index.
                assert -81*dx[0]<=100*dz[0] and 100*dz[1]<=27*dx[0]
                assert 81*1024+51<=830*100
                assert 27*1024+51<=277*100
                assert -4976-(16384+ARC[830])>=RELEASES[1][0]
                assert -4976-(16384-ARC[277])<=-16384
                a,b=steer(dx,dz,1409)
                q=adv(nz,a,b)
                assert q[1]<=FIRST[1]
                fourth=min(fourth,adv((0,0),a,b)[0])

    faces,h=surface(cells(wall_x((-2616150000,FIRST[1]))),
                    cells((-2616150000,FIRST[1])))
    assert faces=={1409} and h[0]<PEAK
    for k in range(26688,28160,16):
        _,z,vx,vz=box((k,k+15),FIRST)
        poll(z,vx,vz,0)
    assert fourth>0 and wallmin>0
    print("Pressure cuboids:",count,"lowest Z:",[v/UNIT for v in peak])
    print("Minimum inward speed:",wallmin/UNIT,"fourth projected descent:",fourth/UNIT)


def tube(yaw,z):
    """No subsequent reflection in a six-update ordinary retreat."""
    x,z,vx,vz=box(yaw,z)
    top=(-1e4,)
    d=49980000  # .02 allowance at release
    lowest=10**12
    for j in range(7):
        k,h=surface(cells(x),cells(z))
        top=max(top,(*h,j))
        assert h[0]<=PEAK and x[0]>=-5910000000 and x[1]<=-5870000000
        assert z[0]>=-2624000000 and z[1]<=-2575000000
        if j==6:
            assert k=={1409}
            for a,b in zip((x,z,vx,vz),SIX):
                assert b[0]<=a[0]<=a[1]<=b[1]
            break
        # Hull after each move covers all controller continuations.
        nn=[steer(vx,vz,u,t) for u in k for t in parts((-50010,50010),12)]
        vx,vz=[(min(b[0] for b in a),max(b[1] for b in a)) for a in zip(*nn)]
        assert max(abs(v) for v in vx+vz)<=8*UNIT
        if 1412 in k:
            assert j in (2,3)
            assert max(abs(v) for v in vx)<=3040000
            assert max(abs(v) for v in vz)<=1520000
        # Test distance along the 1066/1067 normal at every quarter.
        cm=mul(UP,add(mul(NX,vx),mul(NZ,vz)))[0]
        for q in range(1,5):
            cut=250000*q
            xx=add(x,inflate(mul((cut,cut),mul(UP,vx)),500*q))
            zz=add(z,inflate(mul((cut,cut),mul(UP,vz)),500*q))
            assert xx[0]>=-5910000000 and xx[1]<=-5870000000
            assert zz[0]>=-2624000000 and zz[1]<=-2575000000
            if zz[1]>=-2610005000:
                # Possible projected contact with the earlier rail.
                for face in (783,784):
                    a,_,c,b=map(enclose,MESH[face][0])
                    assert add(add(mul(a,xx),mul(c,zz)),b)[0]>50005000,(yaw,j,q,xx,zz)
            d+=cm//4-1100
            lowest=min(lowest,d)
            assert d>50005000
        if j==3:
            fourth=vz[0]
            assert fourth>0
        x=travel(x,vx)
        z=travel(z,vz)
    return top,lowest,fourth


def observations(name,start):
    """Read matching controller observations, never setting a state."""
    with (HERE/(name+".csv")).open(newline="") as f:
        rows={int(r["sample"]):r for r in DictReader(f)}
    points=[rows[n] for n in range(start,start+7)]
    for j,row in enumerate(points):
        assert "child" in row["events"] and int(row["buttons"])==32768
        assert row["action"] in ("butt slide","stomach slide")
        x,y,z=map(float,(row["x"],row["y"],row["z"]))
        assert (int(row["floor"]),y) in floors(int(x),int(z))
        if j in (0,2):
            yaw=int(row["slideYaw"])
            assert row["wall"].endswith("1067")
            if j==0:
                assert 26688<=yaw<=28159 and 24307<=int(row["yaw"])%65536<=35742
                assert inside(FIRST,z)
            else:
                assert RELEASES[0][0]<=yaw<=RELEASES[0][1]
                assert RELEASES[0][2]/UNIT<=z<=-2611
            assert inside(wall_x(enclose(z)),x)
            actual=(float(row["slideX"]),float(row["slideZ"]))
            assert all(inside(a,b) for a,b in zip(box((yaw,yaw),enclose(z))[2:],actual))
        if j in (1,2):
            assert row["wall"]=="1067 1067 1067 1067"
            if j==1:
                a,b=(enclose(float(row[k])) for k in ("slideX","slideZ"))
                assert inside(adv(enclose(float(points[0]["z"])),a,b),z)
    assert float(points[5]["y"])==PEAK and float(points[6]["y"])<PEAK
    print(name,start,"through",start+6,"peak",PEAK)


def neighborhood():
    # The ground queries are over a compact rectangle on the JP map.
    # Screen static vertical faces by projected axes and plane distance.
    # Check every integer lookup against projected floors in the height band.
    xs,zs=(-5910,-5870),(-2624,-2575)
    ys=(-3960,-3840)
    walls=[]
    for fid,((a,b,c,d),p) in MESH.items():
        vx,vy,vz=zip(*p)
        if max(vy)+5<ys[0] or min(vy)-5>ys[1]:
            continue
        if abs(b)<=.01:
            v,t=(vz,zs) if abs(a)>.707 else (vx,xs)
            if max(v)<min(t)-1 or min(v)>max(t)+1:
                continue
            vals=[a*x+b*y+c*z+d for x,y,z in product(xs,ys,zs)]
            if min(vals)<=50.01 and max(vals)>=-50.01:
                walls.append(fid)
        if b>.01 and fid not in G:
            for i,j in product(range(max(xs[0],min(vx)),min(xs[1],max(vx))+1),
                               range(max(zs[0],min(vz)),min(zs[1],max(vz))+1)):
                assert any((q[0]-i)*(r[2]-q[2])-(q[2]-j)*(r[0]-q[0])>0
                           for q,r in zip(p,p[1:]+p[:1])),(fid,i,j)
    assert set(walls)=={783,784,1066,1067},walls
    for i,j in product(range(xs[0],xs[1]+1),range(zs[0],zs[1]+1)):
        assert all(-3950<h<-3938 for _,h in floors(i,j))
    print("Static candidates in the road window",walls,"floors",sorted(G))


# Hull at the sixth completed movement following the second reflection.
SIX=((-5903290000,-5879672000),(-2617313000,-2583895000),
     (-6100000,-1450000),(2095000,7820000))


def walls_later():
    # Cover all quarter-step queries from movements 7 through 12. Floor
    # support on the pair of triangles remains a hypothesis throughout.
    xs,zs,ys=(-5960,-5879),(-2618,-2505),(-3960,-3830)
    for fid,((a,b,c,d),vertices) in MESH.items():
        if abs(b)>.01:
            continue
        i,j,k=zip(*vertices)
        if max(j)+5<ys[0] or min(j)-5>ys[1]:
            continue
        v,t=(k,zs) if abs(a)>.707 else (i,xs)
        lo,hi=max(min(v)-1,min(t)),min(max(v)+1,max(t))
        if lo>hi:
            continue
        xlim,zlim=(xs,(lo,hi)) if abs(a)>.707 else ((lo,hi),zs)
        a,b,c,d=map(Fraction,(a,b,c,d))
        vals=[a*x+b*y+c*z+d for x,y,z in product(xlim,ys,zlim)]
        assert min(vals)>Fraction("50.01") or max(vals)<Fraction("-50.01"),fid


def tail():
    """Rational energy check for ordinary continuation on this floor pair.

    Use P9 everywhere. P9 falls below the actual support over much of
    1412, so the landing test must first exclude a transfer onto 1412.
    """
    F=Fraction
    nx,ny,nz,d=map(F,MESH[1409][0])

    def height(x,z):
        return -(nx*x+nz*z+d)/ny

    def energy(s,x,z):
        return s+20*(height(x,z)-F(PEAK))

    # At a real position the plane can be lower than at the truncated
    # coordinates by at most -nx/ny. All vertices have negative X and Z.
    assert nx<0<nz and -nx/ny<F(".021")
    for fid,lo in ((1409,-4035),(1412,F("-3941.001"))):
        for x,_,z in MESH[fid][1]:
            assert -6000<x<0 and -4000<z<0 and height(x,z)>=lo
    # Height evaluation on 1409. Products and first sum are below
    # 1024 in magnitude, final sum and quotient stay below 8192.
    assert -6000*nx+4000*nz<1023 and d<4500 and ny>F(".99")
    error=(3*F(1,2**14)+F(1,2**12))/ny+F(1,2**12)
    assert error<F(".001")
    # E <= -.6 therefore excludes even a first new integer 1412
    # support. On 1409 the maximum readout stays below the record.
    cap=F("-.6")
    assert 20*(F("-3941.001")-F(".021")-F(PEAK))>cap
    assert cap+20*(F(".021")+error)<0

    def pay(fid,px,pz):
        # HillFuel.cost applies at the source. Compare the move to
        # P9 at BOTH ends even when a turn takes place on 1412.
        gx,gz={1409:(F(-14038405,67108864),F(9266932,8388608)),
               1412:(F(-9271451,33554432),F(12240410,8388608))}[fid]
        scales=(F(".9888"),F(".99375"))
        assert all(scales[0]<F(MESH[k][0][1])<scales[1] for k in G)
        def residual(g,n):
            return max(abs(g-10*n*r/ny) for r in scales)
        cost=2*px*residual(gx,nx)+2*pz*residual(gz,nz)
        cost+=20*F(".002")*(abs(nx)+nz)/ny
        assert gx**2+gz**2<=5
        return F(".95")*(gx**2+gz**2)-F(".1")-cost

    # Entries are correlated with distance to the plane. The least
    # favorable corner maximizes X and minimizes Z.
    z=(-2616150000,-2611000000)
    start=energy(F("16.01"),F(wall_x(z)[1],UNIT),F(z[0],UNIT))
    assert start<=F("8.72")
    assert pay(1409,8,8)>=F(".97")
    assert pay(1412,F("3.04"),F("1.52"))>=F(".47")
    six=start-4*F(".97")-2*F(".47")

    # The seventh to twelfth movements have enough descent to remain
    # below 1412 while the remaining kinetic allowance is being spent.
    # Enclose every quarter movement including the wall-test queries.
    x,z,vx,vz=SIX
    for j in range(7,13):
        vx,vz=steer(vx,vz,1409)
        assert max(abs(u) for u in vx+vz)<20*UNIT
        xx,zz=travel(x,vx),travel(z,vz)
        assert -5960*UNIT<=min(x[0],xx[0])-2000
        assert max(x[1],xx[1])+2000<=-5879*UNIT
        assert -2618*UNIT<=min(z[0],zz[0])-2000
        assert max(z[1],zz[1])+2000<=-2505*UNIT
        h=height(F(xx[1],UNIT),F(zz[0],UNIT))
        assert h+F(".021")<F("-3941.001")
        x,z=xx,zz
    walls_later()
    assert pay(1409,20,20)>=F(".79")
    twelve=six-6*F(".79")
    assert twelve<=cap

    # Once E <= cap, all remaining ordinary movements begin on 1409.
    # Its minimum height implies a component bound even after the turn.
    assert cap-20*(F(-4035)-F(".021")-F(PEAK))<44**2
    assert (44**2+F(".04"))<F("44.01")**2
    assert ((F("44.01")+F("1.13"))*F("1.0000015"))<46
    assert F(-14038405,67108864)**2+F(9266932,8388608)**2<F("1.13")**2
    assert pay(1409,46,46)>F(".39")
    # After step twelve a P9 correction up to .019 costs at most .38.
    # A unit push along either earlier wall is favorable, but a push
    # along 1067 has a small adverse component.
    for fid in (783,784,1067):
        u,_,v,_=map(F,MESH[fid][0])
        effect=-(u*nx+v*nz)/ny
        if fid==1067:
            assert 0<effect and 3*effect<=F(".019")
        else:
            assert effect<0

    # Low resets. Correcting to a distance of at least 49.98 on the
    # earlier rail suffices by geometry, as does the start of 1067.
    assert F("16.01")-20*F(".84")<=cap
    for fid,low in ((783,"-2610.01"),(784,"-2610.01"),(1067,"-2611.95")):
        a,b,c,o=map(F,MESH[fid][0])
        assert a<0 and b==0 and c<0
        # Test directly on the plane line. Here the height decreases
        # with increasing Z even after substituting the X bound.
        assert nz-nx*c/a>0
        x=(F("49.98")-o-c*F(low))/a
        assert height(x,F(low))<=F(PEAK)-F(".84")
    print("P9 energy ceilings at second reflection, six, twelve:",
          float(start),float(six),float(twelve))
    print("Later 1409 ordinary cost at least",float(pay(1409,46,46)))


def main():
    if not __debug__:
        raise SystemExit("Assertions are required")
    neighborhood()
    observations("glance1067",6699)
    observations("rail783_trace",6704)
    before()
    for y0,y1,z0 in RELEASES:
        results=[tube((y,min(y1,y+127)),(z0,-2611000000)) for y in range(y0,y1+1,128)]
        print("Second reflection:",y0,y1,z0/UNIT,"yaw groups",len(results))
        print("Best allowed Y,X,Z,delay:",max(r[0] for r in results))
        print("Plane clearance:",(min(r[1] for r in results)-50005000)/UNIT,
              "minimum Z speed at four:",min(r[2] for r in results)/UNIT)


    tail()


if __name__=="__main__":
    main()

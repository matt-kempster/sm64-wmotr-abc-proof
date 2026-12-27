"""Right arch. Local collision geometry and straight airborne projection bounds in JP."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_downhill import E

def mesh(path):
    tris = {}
    for row in path.read_text().splitlines():
        f = row.split()
        tris[int(f[0])] = (tuple(map(float, f[1:5])),
                           [tuple(map(int, f[k:k+3])) for k in (5,8,11)])
    assert len(tris)==1126
    return tris

def geometry(tris):
    # Include every triangle projecting into the arch query box at road height.
    nearby = {i for i,(_,pts) in tris.items() if all(
        min(a)<=hi and max(a)>=lo for a,(lo,hi) in zip(zip(*pts),
          [(2070,2520),(-1920,-1600),(-1860,-1540)]))}
    post = {(1661,1662):(-1,0,0,2275), (1667,1671):(0,0,1,1668),
            (1663,1670):(0,0,-1,-1719), (1675,1676):(1,0,0,-2327)}
    assert nearby=={1182,1302,1220,1541}|{j for pair in post for j in pair}
    for pair,plane in post.items():
        assert all(tris[j][0]==plane for j in pair)
    # The top edge of the road side follows the actual road plane.
    assert tris[1220][0]==tris[1541][0]
    for i in (1182,1302):
        assert tris[i][0]==(1,0,0,-2275)
        assert all(1333*(y+1812)<=133*(z+1477) for _,y,z in tris[i][1])
    local = {i:p for i,(_,p) in tris.items()
             if min(y for x,y,z in p)<=0 and max(y for x,y,z in p)>-8191}
    def bound(score,select):
        return max((score(x,y,z),i) for i,p in local.items() if select(p) for x,y,z in p)
    print("nearby",sorted(nearby),"course vertices",
          bound(lambda x,y,z:x-z, lambda p:True),
          bound(lambda x,y,z:x, lambda p:min(z for x,y,z in p)<-1500))
    assert bound(lambda x,y,z:x-z, lambda p:True)[0]==8095
    assert bound(lambda x,y,z:x, lambda p:min(z for x,y,z in p)<-1500)[0]==2378
    # For the symmetric quarter, the proposal moves +d in X, -d in Z.
    # The lower query hits both inner faces when 24 <= d <= 48.
    return Q(tris[1541][0][1])

def projection(table,v0,x,z,upper):
    # Use the worst component in every reachable bin, even if different
    # components or different times require incompatible sticks.
    x_min, diag_min, penalties = [], [], []
    for t in range(1,31):
        bins = range((24000-t*513)//16,(upper+t*513)//16+1)
        x_min.append(min(table[k] for k in bins))
        diag_min.append(min(table[k]-table[(k+1024)%4096] for k in bins))
        # If not all 513 yaw units were used, Mario heads farther east.
        # Account for up to 15 units quantization of the maximal yaw.
        slope = Q('0.000038') if t>=16 else Q(0)
        assert all(table[k]>=x_min[-1]+slope*(upper+513*t-16*k-15) for k in bins)
        penalties.append(slope*(v0-t*Q('2.86')))
        assert diag_min[-1]>=0 and v0-t*Q('2.86')>=36
        def travel(c):
            # The initial speed and each change in speed multiply a suffix
            # sum. For each change, use the endpoint least favorable to us.
            assert sum(c)>=0
            return v0*sum(c)+sum(min(Q('-2.86')*sum(c[i:]),Q('.16')*sum(c[i:]))
                                 for i in range(len(c)))
        diag=x-z+travel(diag_min)
        east=x+travel(x_min) if sum(x_min)>=0 else None
        # d_i = 513 - signed turn_i. The increment of speed is bounded
        # above both by .16 and 1.16 - (513-d_i)/256. For a negative
        # suffix weight the minimum cost is at d_i = 0 or 257.
        coupled = None
        if east is not None:
            coupled=x+v0*sum(x_min)-15*sum(penalties)
            for i in range(t):
                w=sum(x_min[i:])
                if w>=0:
                    coupled-=Q('2.86')*w
                else:
                    coupled+=min(w*(Q('1.16')-Q(513,256)),
                                 w*Q('.16')+257*sum(penalties[i:]))
            assert coupled>=east-1
        if t in (1,2,3,8,14,15,16,18,20,22,24,25,26,27,28,29,30):
            print("tick",t,"X floor",int(east) if east else None,
                  "X-Z floor",int(diag),"coupled X",int(coupled) if coupled else None)
        if v0>=255:
            if t<=28:
                assert east>2433
            if t>=15:
                assert diag>8275
        elif t>=2:
            assert coupled>2438
    for t in (8,10,14,18,20,21,22,30):
        print("minimum sin-cos through",t,float(min(diag_min[:t])))

if __name__=="__main__":
    grade=geometry(mesh(Path("build/pss-tyler/corner-study/surfaces")))
    g=E["STAGE"]["enter_slide"](True)
    table=[Q(g.read(f"gSineTable[{i}]")) for i in range(4096)]
    sin=table[24579>>4]
    assert sin==-table[(24579>>4)+1024]==-table[(-24568&65535)>>4]
    print("ideal symmetric speed window",float(96/(grade*sin)),float(192/(grade*sin)))
    for v in (Q('272.8720703125'),Q('272.8822021484375')):
        d=v*grade*sin/4
        print("proposed XZ",float(2251+d),float(-1644-d))
        if 48<d<49:
            print("two sides and two ends",float(4602-(2251+d)),float(-3387-(-1644-d)))
    projection(table,255,2298,-1618,25100)
    projection(table,Q('130.5'),2276,-1618,24571)

"""Binary32 reverse check of straight westward returns. See road-west.md."""
import argparse
from functools import lru_cache
from pathlib import Path
import runpy
from struct import pack, unpack

HERE = Path(__file__).resolve().parent
D = runpy.run_path(str(HERE.parent/"direct-1042/interval_screen.py"))
U, exact = D["U"],D["exact"]
STEP = 32768


def f32(v):
    return unpack("f",pack("f",v))[0]


def near(v,k):
    return unpack("f",pack("I",unpack("I",pack("f",v))[0]+k))[0]


@lru_cache(None)
def end(v,d,low):
    # Invert rounded addition, writing both coordinates as positive X, -Z.
    # In each axis the previous coordinate p maps to round32(p-d).
    p = f32(v+d)
    assert 800 < p < 8192
    if low:
        while f32(p-d)<v: p=near(p,1)
        while f32(near(p,-1)-d)>=v: p=near(p,-1)
        assert f32(near(p,-1)-d)<v<=f32(p-d)
    else:
        while f32(p-d)>v: p=near(p,-1)
        while f32(near(p,1)-d)<=v: p=near(p,1)
        assert f32(p-d)<=v<f32(near(p,1)-d)
    return p


def test(path):
    game = D['ENTRY']['enter_slide'](True)
    table = [game.read(f'gSineTable[{i}]') for i in range(4096)]
    data = D["mesh"](path)
    roads = tuple(range(1506,1512))
    low,high = min(data[i][1] for i in roads),max(data[i][1] for i in roads)
    m, _, n, c = data[1189]
    assert m < 0 < n
    same = {int(row[0]):tuple(exact(float(v)) for v in row[1:5])
            for row in (line.split() for line in path.read_text().splitlines())
            if int(row[0]) in (1190,1038)}
    assert same[1190]==data[1189] and same[1038]==data[1034]
    # Enclose X in [916,919], -Z in [5597,5600.44] at the raw query.
    # Allow departure from 1189/1190 with normal distance 50 +/- .002.
    raw = (916.,919.,5597.,near(f32(5600.44),1))
    epsilon = U//500 + 1
    bottom,top = (50*U-epsilon)*U,(50*U+epsilon)*U
    def plane(x,b):
        return m*exact(x)-n*exact(b)+c*U

    @lru_cache(None)
    def support(i,x,X,b,B):
        edges=data[i][-1]
        points=[(a,d) for a in range(x,X+1) for d in range(b,B+1)
                if all(e*a-f*d+g>=0 for e,f,g in edges)]
        if points:
            ax,ab=zip(*points)
            return min(ax),max(ax),min(ab),max(ab)

    def reverse(dx,dz,k,lo,hi):
        x,X,b,B=raw
        for j in range(k):
            extra=(k-1)//4 - (k-1-j)//4
            l,h=lo+extra,hi+extra
            poss=[]
            for i in ((1510,1511) if j==0 else roads):
                grade=data[i][1]/U
                def dist(s,a):
                    return f32(f32(s*a)*grade/4)
                a=end(x,dist(l,dx),True)
                A=end(X,dist(h,dx),False)
                d=end(b,dist(l,dz),True)
                C=end(B,dist(h,dz),False)
                if j==0:
                    a,d=max(993.,a),max(5614.,d)
                if a>A or d>C:continue
                limits=support(i,int(a),int(A),int(d),int(C))
                if limits:
                    u,v,w,r=limits
                    poss.append((max(a,float(u)),min(A,near(float(v+1),-1)),
                                 max(d,float(w)),min(C,near(float(r+1),-1))))
            if not poss:return None
            x=min(p[0] for p in poss)
            X=max(p[1] for p in poss)
            b=min(p[2] for p in poss)
            B=max(p[3] for p in poss)
        if plane(X,B)>top or plane(x,b)<bottom:return None
        return x,X,b,B

    lo,hi = int(305.95*STEP),int(308.692*STEP)+1
    count=0
    results=[]
    for i,s in enumerate(table):
        dx,dz = -s,table[(i+1024)%4096]
        if dx<=0 or dz<=0:continue
        if f32(993-f32(f32(dx*hi/STEP)*high/U/4))>raw[1]:continue
        if f32(5614-f32(f32(dz*hi/STEP)*high/U/4))>raw[3]:continue
        # At most 11 quarters: speed nowhere above launch+2.
        # At least 14 quarters: every speed >= launch. Bound the first
        # fourteen only, since all further normal displacements are >=0.
        def travel(a,d,g):
            return f32(f32(a*d)*g/4)
        x,b=raw[1],raw[3]
        for _ in range(11):
            x=end(x,travel(dx,hi/STEP+2,high/U),False)
            b=end(b,travel(dz,hi/STEP+2,high/U),False)
        assert plane(x,b)>top
        x,b=raw[0],raw[2]
        for _ in range(14):
            x=end(x,travel(dx,lo/STEP,low/U),True)
            b=end(b,travel(dz,lo/STEP,low/U),True)
        assert plane(x,b)<bottom
        count+=1
        for k in (12,13):
            stack=[(lo,hi)]
            while stack:
                l,h=stack.pop()
                rect=reverse(dx,dz,k,l/STEP,h/STEP)
                if rect is None:continue
                if l==h:
                    results.append((l/STEP,i*16-65536,k,rect))
                    break
                mid=(l+h)//2
                stack.extend(((mid+1,h),(l,mid)))
    print('directions',count,'first candidates',sorted(results))
    assert len(results)==1 and results[0][:3]==(308.689971923828125,-14048,13)
    # Check the exit from our JP trial against the same model.
    x,b=1889.3011474609375,5819.1611328125
    assert bottom<=plane(x,b)<=top
    speed=308.691986083984375
    j=(-14033 & 0xffff)//16
    left,right,near_z,far_z=reverse(-table[j],table[(j+1024)%4096],13,speed,speed)
    print('candidate',speed,left,right,near_z,far_z,'plane',plane(x,b)/(U*U))
    assert left<=x<=right and near_z<=b<=far_z

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('surfaces',type=Path)
    test(p.parse_args().surfaces)

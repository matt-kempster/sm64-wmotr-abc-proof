"""Conditional positive-speed lower screen from the fixed -6858 shortcut exit."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE/"road-west-limit.py"))
D,U,STEP,f32,near = (R[k] for k in ("D","U","STEP","f32","near"))
X,B = 1889.0225830078125,5819.63330078125  # X and -Z
LOW,HIGH = int(305.95*STEP),int(335.09375*STEP)
RAW = (916.,919.,5597.,near(f32(5600.44),1))


def test(path):
    game = D["ENTRY"]["enter_slide"](True)
    table = [game.read(f"gSineTable[{i}]") for i in range(4096)]
    data = D["mesh"](path)
    roads = tuple(range(1506,1512))
    low,high = min(data[i][1] for i in roads)/U,max(data[i][1] for i in roads)/U

    def support(i,x,X,b,B):
        # Truncate X and Z toward zero and use the best corner for each edge.
        for a,d,c in data[i][-1]:
            if a*int(X if a>0 else x)-d*int(b if d>0 else B)+c<0:
                return False
        return True

    def move(p,delta,grade):
        return f32(p-f32(delta*grade/4))

    def check(dx,dz,k,l,h):
        x1=x2=X
        b1=b2=B
        for j in range(k):
            if j==k-1:
                x1,b1=max(x1,993.),max(b1,5614.)
            if x1>x2 or b1>b2:
                return False
            grades = [data[i][1]/U for i in ((1510,1511) if j==k-1 else roads)
                      if support(i,x1,x2,b1,b2)]
            if not grades:
                return False
            extra = (k-1)//4 - j//4
            v,w = l/STEP+extra,h/STEP+extra
            x1 = move(x1,f32(w*dx),max(grades))
            x2 = move(x2,f32(v*dx),min(grades))
            b1 = move(b1,f32(w*dz),max(grades))
            b2 = move(b2,f32(v*dz),min(grades))
            if x2<RAW[0] or b2<RAW[2]:
                return False
        return x1<=RAW[1] and b1<=RAW[3]

    results = []
    for i,s in enumerate(table):
        dx,dz = -s,table[(i+1024)%4096]
        if dx<=0 or dz<=0:
            continue
        # Shorter than 12 quarters falls short even straight west.
        x = X
        for _ in range(11):
            x = move(x,f32((HIGH/STEP+2)*dx),high)
        assert x>RAW[1]
        # At least one coordinate has already overshot after 14.
        x,b = X,B
        for _ in range(14):
            x = move(x,f32((LOW/STEP)*dx),low)
            b = move(b,f32((LOW/STEP)*dz),low)
        assert x<RAW[0] or b<RAW[2]
        for k in (12,13):
            todo = [(LOW,HIGH)]
            while todo:
                l,h = todo.pop()
                if not check(dx,dz,k,l,h):
                    continue
                if l==h:
                    results.append((l/STEP,i*16-65536,k))
                    break
                mid = (l+h)//2
                todo.extend(((mid+1,h),(l,mid)))
    print("first survivors",sorted(results))
    assert results==[(335.08819580078125,-14064,12)]


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("surfaces",type=Path)
    test(p.parse_args().surfaces)

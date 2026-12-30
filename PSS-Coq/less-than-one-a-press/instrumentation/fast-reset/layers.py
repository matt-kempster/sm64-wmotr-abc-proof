"""Find separating planes at a fixed horizontal floor query.
All candidate tests use integer vertices. The Rocq checker recomputes
the certificate directly on the two generated meshes.
"""
from pathlib import Path
from collections import Counter
from itertools import product

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def edges(t):
    return [sub(t[k],t[k-1]) for k in range(3)]

def cross(a,b):
    x,y,z=a
    i,j,k=b
    v=y*k-z*j,z*i-x*k,x*j-y*i
    return tuple(-u for u in v) if v[1]<0 else v

def span(t,v):
    r=[sum(x*y for x,y in zip(p,v)) for p in t]
    return min(r),max(r)

def works(a,b,v):
    _,y,_=v
    l,h=span(a,v)
    i,j=span(b,v)
    return (j<=l or i-h>=80*y) if y else (j<l or i>h)

def tests(a,b):
    yield 'y',(0,1,0)
    yield 'x',(1,0,0)
    yield 'z',(0,0,1)
    es,fs=edges(a),edges(b)
    yield 'a',cross(*es[:2])
    yield 'b',cross(*fs[:2])
    for e,f in product(es,fs):
        yield 'pair',cross(e,f)
    for e in es+fs:
        yield 'horiz',cross(e,(0,1,0))

if __name__=='__main__':
    mesh=Path(__file__).resolve().parents[5]/'build/pss-tyler/corner-study/surfaces'
    floors={}
    for r in mesh.read_text().splitlines():
        i,nx,ny,nz,o,*v=r.split()
        if float(ny)>.01:
            floors[int(i)]=[tuple(map(int,v[j:j+3])) for j in range(0,9,3)]
    assert len(floors)==467
    counts=Counter()
    failed=[]
    for i,a in floors.items():
        for j,b in floors.items():
            t=next((k for k,v in tests(a,b) if works(a,b,v)),None)
            counts[t]+=1
            if t is None:
                failed.append((i,j))
    print(counts)
    print('unseparated',len(failed),failed[:60])

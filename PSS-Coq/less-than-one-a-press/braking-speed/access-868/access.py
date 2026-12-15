"""No-new-A control prefix beneath 868, and an optional static XZ survey."""
import argparse
from collections import Counter
from ctypes import c_float
import csv
from math import ceil, dist
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
R = runpy.run_path(str(ROOT / "normal-entry/replay.py"))
F = lambda x: c_float(x).value
TARGET = ((-4057,4137,3312),(-3930,3523,1674),(-3930,4137,1059))


def plane(vertices,normal,offset):
    nx,ny,nz = normal
    edges = [(a,b) for a,b in zip(vertices, vertices[1:]+vertices[:1])]
    def sample(x,z):
        if any((az-z)*(bx-ax)-(ax-x)*(bz-az)<0
               for (ax,_,az),(bx,_,bz) in edges):
            return None
        return F(-F(F(F(x*nx)+F(z*nz))+offset)/ny)
    return sample


def controller(held):
    g = R["enter_slide"](held)
    def read(k):
        return g.read("gMarioState."+k)
    def tick(p):
        b,x,y = p
        assert not b&0x8000
        R["advance"](g,b|(0x8000 if held else 0),x,y)
        assert not g.read("gPlayer1Controller.buttonPressed")&0x8000
    target = "sSurfacePool[185]."
    vertices = tuple(tuple(g.read(target+f"vertex{i}")) for i in (1,2,3))
    assert vertices==TARGET
    normal = g.read(target+"normal")
    top = plane(vertices, [normal[k] for k in "xyz"],g.read(target+"originOffset"))
    with (ROOT/"normal-entry/corner-inputs.csv").open(newline="") as f:
        route = [(b,x,y) for n,b,x,y in (map(int,row) for row in list(csv.reader(f))[1:])
                 for _ in range(n)]
    prefix = route[:244]+[(0,-100,0)]*28+[(0,0,-50)]*4
    for i,p in enumerate(prefix):
        tick(p)
        if i==274:
            # The low corner is the closest point of 868 to these coordinates.
            q = read("pos")
            assert all(sum((u-v)*(w-v) for u,v,w in zip(q,TARGET[1],vertex))<=0
                       for vertex in (TARGET[0],TARGET[2]))
            print(held,"pad",i,"distance",dist(q,TARGET[1]),q)
    x,y,z = read("pos")
    assert (x,y,z)==(-3934.32177734375,3010.647216796875,1724.4610595703125)
    assert read("action")==0x00840452 and read("floor")==g.address("sSurfacePool[888]")
    h = top(int(x),int(z))
    assert h==3543.927490234375
    min_y = ceil(h-78)
    print(held,"pad",len(prefix)-1,"position",x,y,z,"speed",read("forwardVel"),
          "height on 868",h,"gap",h-y,"minimum query Y",min_y)
    assert min_y==3466 and y<min_y


def survey(path):
    # Consider all upward faces covering the integer column, not just
    # the winner of a particular in-game height or grid partition query.
    others = {}
    top = None
    for row in path.read_text().splitlines():
        fields = row.split()
        i = int(fields[0])
        nx,ny,nz,k = map(float,fields[1:5])
        x,y,z = (list(map(int,fields[j::3])) for j in (5,6,7))
        if ny<=0.01 or min(x)>-3930 or max(x)<-4057 or min(z)>3312 or max(z)<1059:
            continue
        vertices = tuple(zip(x,y,z))
        query = plane(vertices,(nx,ny,nz),k)
        if i==868:
            assert vertices==TARGET
            top = query
        else:
            others[i] = query
    assert top and len(others)==13
    counts = Counter()
    closest = {}
    road = (float("inf"),)
    for x in range(-4057,-3929):
        for z in range(1059,3313):
            h = top(x,z)
            if h is None:
                continue
            below = [(q,i) for i,query in others.items()
                     if (q:=query(x,z)) is not None and q<h]
            for q,j in below:
                if j in (819,820,1519,1523,1571,1580,1581):
                    road = min(road,(h-q,x,z,q,h,j))
            v,i = max(below)
            counts[i]+=1
            row = (h-v,x,z,v,h)
            closest[i] = min(row,closest.get(i,row))
    print("projected columns",sum(counts.values()),"support counts",counts)
    print("smallest gap per highest underlying face",closest)
    print("minimum road gap including road under rails",road)
    assert sum(counts.values())==39362
    assert min(closest.values())==(410.001953125,-3930,1674,3113,3523.001953125)
    assert road[:5]==(512.001953125,-3930,1674,3011,3523.001953125)
    assert min(closest[i] for i in (819,820,1571,1580,1581))[0]==517.810546875


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--survey",type=Path,help="JP surfaces dump from late-1042/search")
    args = parser.parse_args()
    for held in (False,True):
        controller(held)
    if args.survey:
        survey(args.survey)

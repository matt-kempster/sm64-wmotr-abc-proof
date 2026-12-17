"""Check the exact input CSV, JP endpoint displacements and projected cuts.
The Rocq statement does not assume the following input search is exhaustive.
"""
import csv
from math import hypot
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
g,floors = S["start"](Path(sys.argv[1]), True)
read = lambda k:g.read("gMarioState."+k)
cuts = [(2,4067,-4600,-4500),(2,-1778,-4500,-3500),(2,-2610,-4500,-3500),
        (2,-3173,-4500,-3500),(0,-5267,-4100,-3200),(0,-4716,-4000,-3200),
        (0,-2003,-3440,-2800),(0,-31,-3200,-2100),(0,308,-3200,-2100),
        (0,620,-3200,-2100)]
faces = []
for line in Path(sys.argv[2]).read_text().splitlines():
    row = line.split()
    if float(row[2]) <= 0:
        continue
    v = [tuple(map(int,row[i:i+3])) for i in (5,8,11)]
    faces.append((int(row[0]),v))

def supports(x,z,lo,hi):
    for fid, vertices in faces:
        if min(p[1] for p in vertices)>hi or max(p[1] for p in vertices)<lo:
            continue
        # Inward projected half-planes on upward triangles.
        if all((b[2]-a[2])*(x-a[0])-(b[0]-a[0])*(z-a[2]) >= 0
               for a,b in zip(vertices,vertices[1:]+vertices[:1])):
            yield fid

def distance(a,b):
    return hypot(a[0]-b[0],a[2]-b[2])

points = []
length = excess = total = 0

def csv_inputs():
    with (HERE/"lip-1189.csv").open() as f:
        for k,row in enumerate(csv.DictReader(f),3585):
            buttons = int(row["buttons_with_inherited_A"],16)
            assert k==int(row["sample"]) and buttons & 0x8000
            yield (buttons^0x8000,int(row["stick_x"]),int(row["stick_y"]))


if "--walk" in sys.argv:
    pads = runpy.run_path(str(HERE/"offset1189.py"))["route"]()
    start,finish,v,h = 3629,3702,359.68353271484375,-13786
    target = (1826.552490234375,-2260.350341796875,-5925.45947265625)
    bound = 15261.134
else:
    pads = csv_inputs()
    start,finish,v,h = 3639,3707,354.725433349609375,-10503
    target = (1889.306640625,-2253.903564453125,-5819.15185546875)
    bound = 15345.494

for k,pad in enumerate(pads,3585):
    a = tuple(read("pos"))
    S["tick"](g,pad,True)
    if k<start:continue
    b = tuple(read("pos"))
    speed = abs(read("forwardVel"))
    assert read("action")==S["E"]["DECEL"] and speed==v-(k-start)
    length += distance(a,b)
    total += speed
    excess += max(0,distance(a,b)-speed)
    while len(points)<len(cuts):
        axis,c,lo,hi = cuts[len(points)]
        if (a[axis]-c)*(b[axis]-c)>0 or b[axis]==a[axis]:break
        t = (c-a[axis])/(b[axis]-a[axis])
        p = tuple(a[i]+t*(b[i]-a[i]) for i in range(3))
        ids = list(supports(p[0],p[2],lo,hi))
        print(k,axis,c,p,ids)
        assert ids
        points.append(p)
assert k==finish and len(points)==len(cuts)
assert floors[read("floor")]==1507 and read("faceAngle[1]")==h
assert b==target
chords=sum(distance(u,v) for u,v in zip(points,points[1:]+[b]))
print("cut path",chords,"total XZ",length,"sum of speeds",total,"excess",excess)
assert bound<chords<=length<=total+excess+1e-5

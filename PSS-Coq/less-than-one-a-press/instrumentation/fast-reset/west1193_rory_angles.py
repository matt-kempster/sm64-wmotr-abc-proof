"""All yaw values under the ordinary reflection guard, using wall-ranges.csv.
The test assumes the specified wall order and ignores position and height.
"""
from pathlib import Path
import csv

def wrap(n):
    return (n+32768)%65536-32768


with (Path(__file__).resolve().parents[2]/"docs/wall-ranges.csv").open() as src:
    normals={int(r['wall']):int(r['normal']) for r in csv.DictReader(src)}

def turn(w,a):
    d=abs(wrap(normals[w]-a))
    if 0x2aaa<=d<=0x5555:return
    return wrap(2*normals[w]-a)
def bounds(u):return (len(u),min(u) if u else None,max(u) if u else None)
def heading(a,s):return wrap((a&~15)+(s<0)*32768)
for sign in (1,-1):
    rows=[]
    for a in range(-32768,32768):
        if not (heading(a,sign)>16384):continue
        b=turn(1193,a)
        if b is None:continue
        c=turn(1188,b)
        if c is None:continue
        rows.append((a,b,c))
    assert len(rows)==1956
    assert all(-5216<=heading(c,sign)<=-3264 for a,b,c in rows)
    print(sign,len(rows),[bounds([heading(r[i],sign*(-1)**i) for r in rows]) for i in range(3)])
    for w in (1045,1049,1048,1050,1185,890,894,881,1690):
        d=[heading(turn(w,c),-sign) for a,b,c in rows if turn(w,c)!=None]
        if w in (1048,1050,890):assert not d
        if w in (881,894,1690):assert len(d)==1956 and all(v<-16384 for v in d)
        if w in (1045,1049,1185):assert all(0<v<16384 for v in d)
        print(w,bounds(d),bounds([v for v in d if v<-16384]))

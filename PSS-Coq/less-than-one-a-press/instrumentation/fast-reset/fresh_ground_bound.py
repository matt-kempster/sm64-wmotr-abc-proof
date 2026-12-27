"""Integer support-plane calculator. Projected height gaps between static
PSS triangles, one ground quarter, no engine reachability claim.

Use the pinned levels/pss/areas/1/collision.inc.c as first argument.
Labels follow that file. Include every triangle with a positive upward
component, even those the game might skip. Ignore camera and partition
filters. A candidate must also satisfy both edge tests in an actual run.
"""
from fractions import Fraction
import re
import sys

RETURNS=(1476,1477,1478,1482,1484,1485,1487)


def floors(path):
    vertices=[]
    faces={}
    count=0
    with open(path,encoding='utf-8') as stream:
        for i,line in enumerate(stream,1):
            m=re.match(r'\s*COL_(VERTEX|TRI)\(([^)]*)\)',line)
            if not m:continue
            values=tuple(map(int,m[2].split(',')))
            if m[1]=='VERTEX':
                vertices.append(values)
            else:
                count+=1
                t=[vertices[j] for j in values]
                (a,b,c),(d,e,f),(g,h,k)=t
                if (f-c)*(g-a)-(d-a)*(k-c)>0:faces[i]=t
    assert len(vertices)==677 and count==1126
    return faces


def bounds(faces,planes):
    # The support functions of a triangle attain their extrema at vertices.
    out={}
    for f,t in faces.items():
        low=[]
        high=[]
        for a,b,c in planes:
            vals=[a*x+b*z+c*y for x,y,z in t]
            low.append(min(vals));high.append(max(vals))
        out[f]=(low,high)
    return out


def check_plane(floor,group,cap,plane):
    """Recheck a compact certificate using one non-axis direction."""
    table=bounds(floor,[(1,0,0),(0,1,0),(0,0,1),plane])
    a,b,c=plane
    checks=0
    margins=[]
    for orig in group:
        L,H=table[orig]
        for target,(lo,hi) in table.items():
            if target in (1652,1653):continue
            checks+=1
            if H[2]-lo[2]<98:continue
            if any(H[j]+cap<lo[j] or L[j]-cap>hi[j] for j in (0,1)):continue
            margins.append((lo[3]-H[3]+98*c-cap*(abs(a)+abs(b)),orig,target))
    print('origin',len(group),'cap',cap,'plane',plane,'checked',checks,
          'after axis checks',len(margins),'least slack',min(margins))
    assert min(margins)[0]>0


def certificate(floor):
    """Verify SkipGround.normals on every non-death pair in the road band."""
    planes=[(-3,0,10),(-1,4,24),(-4,-3,24),(-1,1,6),(-2,-1,8),(-1,-2,20),
            (-1,2,8),(0,1,10),(-1,0,5),(-4,1,2),(0,1,5)]
    table=bounds(floor,[(1,0,0),(0,1,0),(0,0,1)]+planes)
    checks=0
    hits=[0]*len(planes)
    for src in range(1404,1519):
        L,H=table[src]
        for dest,(lo,hi) in table.items():
            if dest in (1652,1653):continue
            checks+=1
            if H[2]-lo[2]<98:continue
            if any(H[j]+200<lo[j] or L[j]-200>hi[j] for j in (0,1)):continue
            for i,(a,b,c) in enumerate(planes):
                if c>=0 and H[3+i]+200*(abs(a)+abs(b))<lo[3+i]+98*c:
                    hits[i]+=1
                    break
            else:
                raise AssertionError((src,dest))
    print('1404-1518 pairs',checks,'after axis checks',sum(hits),'by plane',hits)


def main(path):
    floor=floors(path)
    certificate(floor)
    check_plane(floor,range(1473,1491),200,(-1,2,10))
    check_plane(floor,range(1473,1499),120,(-2,3,16))
    check_plane(floor,RETURNS,200,(-1,2,10))
    # A small reproducible family of integer separating directions.
    planes=[(a,b,c) for c in (0,4,8,10,12,16) for a in range(-4,5) for b in range(-4,5)
            if a or b or c]
    table=bounds(floor,planes)
    totals={}
    for orig in range(1450,1499):
        _,hi=table[orig]
        for target,(lo,_) in table.items():
            gap=max(y for x,y,z in floor[orig])-min(y for x,y,z in floor[target])
            if gap<98:continue
            # For delta = new - old, a*dx+b*dz >= min(new)-max(old)+98*c.
            # If both |dx| and |dz| <= D then a*dx+b*dz <= D*(|a|+|b|).
            best=(0,1,(0,0,0))
            for (a,b,c),l,h in zip(planes,lo,hi):
                norm=abs(a)+abs(b)
                if not norm: continue
                margin=l-h+98*c
                if margin*best[1]>best[0]*norm:best=(margin,norm,(a,b,c))
            totals[orig,target]=Fraction(*best[:2]),best[2]
    print('upward faces',len(floor))
    for group in (RETURNS,range(1450,1499)):
        rows=sorted((r[0],a,b,r[1]) for (a,b),r in totals.items() if a in group)
        ordinary=[r for r in rows if r[2] not in (1652,1653)]
        print('origin',len(group),'positive pairs',len(group)*len(floor),
              'vertical candidates',len(rows),'ordinary lower bounds',ordinary[:8])
        for cap in (40,64,80,96,112,128):
            kept=[r for r in rows if r[0]<=cap]
            print('cap',cap,'pairs',len(kept),'destinations',sorted(set(r[2] for r in kept)))


if __name__=='__main__':
    main(sys.argv[1])

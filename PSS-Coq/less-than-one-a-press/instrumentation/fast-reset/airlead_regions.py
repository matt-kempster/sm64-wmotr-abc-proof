"""Join calculator outputs. All forward examples must survive the inverse."""
import csv
from collections import Counter,defaultdict
from pathlib import Path
import sys

build=Path(__file__).resolve().parents[2]/'build'
def rows(file):
    for line in (build/file).read_text().splitlines():
        yield line.split()

def verify(suffix):
    windows={}
    groups={}
    angles=defaultdict(list)
    for r in rows('airlead'+suffix+'.log'):
        if r[0]!='cell':
            continue
        j,n,f,x,X,z,Z=map(int,r[1:8])
        windows[j,n,f]=(x,X+1,z,Z+1,r[8],r[9],int(r[10]))
    for r in rows('aircone'+suffix+'.log'):
        if r[0]=='group':
            f,j,n,num,ok,total=map(int,r[1:])
            assert windows[j,n,f][-1]==num
            groups[j,n,f]=(ok,total)
        if r[0]=='bin':
            f,j,l,h,n=map(int,r[1:])
            angles[j,n,f].append((l,h))
    assert set(groups)==set(windows)
    def passed(k,yaw):
        return any(l<=yaw+turn<=h for l,h in angles[k] for turn in (-65536,0,65536))
    assert passed((2,31,1601),32573)
    hits=Counter()
    if suffix:
        for r in rows('airsticks.log'):
            if r[0]!='result':
                continue
            j,n,f=map(int,r[2:5])
            k=j,n,f
            assert passed(k,int(r[9])),r
            x,X,z,Z,_,_,_=windows[k]
            assert x<=float(r[5])<X and z<=float(r[7])<Z
            hits[k]+=1
        assert sum(hits.values())==4414
        assert len(groups)==51 and len(angles)==19
    else:
        assert set(angles)=={(1,32,1599),(2,31,1601)}
        lines=list(rows('airjoin.log'))
        assert len(lines)==8 and all(r[7]=='0' for r in lines)
    for k,b in windows.items():
        ok,total=groups[k]
        assert len(angles[k])==ok
        yield ('wide' if suffix else 'exact',*k,*b,ok,total,hits[k] if suffix else '')

if __name__=='__main__':
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow('target,bounce_update,subsequent_moves,floor,x_min,x_exclusive,z_min,z_exclusive,y_min,y_max,cells,retained_yaw_bins,total_yaw_bins,forward_schedules'.split(','))
    for mode in ('','-wide'):
        w.writerows(verify(mode))

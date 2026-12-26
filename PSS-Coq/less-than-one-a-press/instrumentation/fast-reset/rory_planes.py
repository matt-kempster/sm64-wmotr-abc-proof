"""Finite arithmetic check for the air simulations, independent of Rocq."""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"docs"))
from wall_geometry import read_mesh,read_sines


def offset(v):
    _,y,z=v
    return 4825*(y+4034)+456*(z+1778)


def screen():
    floors={i:v for i,(_,ny,_,_,v) in read_mesh().items() if ny>.01}
    for i in (1410,1417,1585):
        assert all(offset(v)==0 for v in floors[i])
    road={i:t for i,t in floors.items() if not all(y==-8191 for x,y,z in t)}
    assert min(offset(v) for t in road.values() for v in t)==-2905
    assert min(y for t in road.values() for x,y,z in t)==-4587
    print("upward",len(floors),"nonvoid",len(road))
    # A linear expression on each triangle is bounded by its three vertices.
    # For any two projected points with the first on one of the three faces,
    # floor drop <= (456*dz+2905)/4825. Allow two vertical units of slack.
    table=read_sines()
    for speed,west in [(248,0),(259,6500)]:
        travel=0
        gaps=[]
        for n in range(1,30):
            # At the bounce, unrestricted yaw for the first case, and
            # [-16384,-6500] for the second. Limit subsequent turns to 512.
            if west and west>512*n:
                lo=(-16384-512*n)//16
                hi=(-west+512*n)//16
                cosine=F(max(table[(k+1024)%4096] for k in range(lo,hi+1)))
            else:
                cosine=1
            travel+=(speed+F(4,25)*n)*cosine
            rise=F(75,2)*n-2*n*(n-1)
            # One extra +Z unit total beyond the speed projection.
            gaps.append(rise+(456*(travel+1)+2905)/4825+2)
        print(speed,west,"max",float(max(gaps)),"on",gaps.index(max(gaps))+1)
        assert max(gaps)<500


if __name__=="__main__":
    screen()

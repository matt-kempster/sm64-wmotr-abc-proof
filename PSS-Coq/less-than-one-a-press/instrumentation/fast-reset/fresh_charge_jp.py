"""Check controller access to the two 1510 walls in JP. No state edits."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from rear_incoming import approaches, opening, run_suffix, CENTER,check_a
from relaunch_local import same_query

def crossing(movie,key):
    _,pads,_=next(v for v in approaches() if v[0]==key)
    g,s=opening(movie,True,"982")
    prior=None
    for p in run_suffix(g,s,True,3585,[pads.get(i,CENTER) for i in range(3585,3679)]):
        check_a(g,True)
        # The next input pass computes floorAngle before the ground step.
        # Use the prior facing at that point, not the post-step facing.
        if prior is not None:
            sample,floor,yaw,vx,vz=prior
            angle=g.read("gMarioState.floorAngle")
            diff=(angle-yaw+32768)%65536-32768
            butt=-16384<diff<16384
            print(key,"after",sample,floor,"face",yaw,"slope",angle,"butt",butt,"slide vector",vx,vz)
            assert angle==-24864 and butt==(sample==3676)
        if p["sample"] in (3676,3677):
            prior=(p["sample"],p["floor"],p["yaw"],g.read("gMarioState.slideVelX"),g.read("gMarioState.slideVelZ"))
            assert prior[1:3]==((1511,31702) if p["sample"]==3676 else (1510,15626))
        if p["sample"] == 3677:
            _,pairs=same_query(g,s)
            print(key,p['sample'],p['floor'],p['x'],p['y'],p['z'],p['yaw'],p['speed'],p['action'],p['pushes'],repr(pairs))
            assert p["floor"]==1510 and p["speed"]>310
            assert {1037,1042}.issubset(p["pushes"]) and pairs==""
        if p["sample"]==3678:
            assert prior[0]==3677
            return
    raise AssertionError("no crossing")

if __name__=="__main__":
    for key in ("6828","44"):
        crossing(Path(sys.argv[1]),key)

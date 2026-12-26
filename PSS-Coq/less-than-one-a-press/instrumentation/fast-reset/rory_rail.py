"""JP controls from the arch to the raised rails and road just outside the tunnel."""
import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_arch import charged, advance, check_a, B, CENTER, compact
from rory_bounces import aim
from rory_arch_model import model_tick, static_floor
from controller_transitions import alternatives

# B poll, stick, inclusive air update / facing-relative target, bounce, quarter.
CASES = {
    1131: (2040,(100,67),[(3,8710),(7,7568),(16,12220),(37,9001)],36,4),
    1133: (2040,(111,46),[(11,8821),(17,13516),(26,10651),(37,11609)],37,2),
    1389: (2040,(118,23),[(4,41),(38,16384)],38,3),
    1404: (2071,(67,100),[(7,29179),(38,16384)],38,3),
}


def replay(movie, mesh, floor):
    n,stick,plan,bounce,quarter = CASES[floor]
    controls = []
    for held in (True,False):
        g,s = charged(movie,held,n)
        p = None
        choices = {}
        peak = 0
        for j in range(75):
            if held:
                if j == 0:
                    controls.append((B,*stick))
                else:
                    angle = next((a for end,a in plan if j<=end),16384 if p['yaw']<0 else 0)
                    controls.append(aim(g,angle))
            if j in (34,35,bounce,bounce+1,bounce+2):
                choices[j] = g.save_state()
            last = p
            p = advance(g,s,controls[j],held)
            check_a(g,held)
            assert not {'box','child','pickup'}.intersection(p['events'])
            if j==34:
                print("checkpoint",floor,held,n+j,compact(p))
                h = p["y"]
                x,z = int(p["x"]),int(p["z"])
                y = static_floor(mesh[p["floor"]],x,z)
                assert -3650<=h<=-3635 and h-505<=y<=h+5
                assert -22000<=p['yaw']<=-8192 and p['vy']==-75
                assert x<=-5599 or z<=-3660 or x+z<=-8700
                dx=dz=0
            if 35<=j<=bounce:
                assert last['vy']==-75 and p['action']=='butt slide air'
                frac = quarter/4 if j==bounce else 1
                dz += frac*model_tick(g,last,p)
                dx += frac*p['speed']*g.read(f"gSineTable[{(p['yaw']&65535)>>4}]")
                assert 175<=p['speed']<=281
                assert abs(int(p['x'])-x-dx)<2 and abs(int(p['z'])-z-dz)<2
            if j==bounce:
                assert p['floor']==floor and p['vy']==37.5
                time = j-35+frac
                Y = static_floor(mesh[floor],int(p['x']),int(p['z']))
                assert -1<=Y-(h-75*time)<=80
                print("rebound",n+j,compact(p),time,dx,dz)
            if j>bounce and p['floor']!=1653:
                peak=max(peak,p["y"]-p["floorHeight"])
            if j>bounce and p['action']!='butt slide air':
                break
        print("exit",n+j,compact(p),"gap",peak,flush=True)
        assert j>=bounce+2 and len(choices)==5
        if floor in (1131,1133):
            assert p["floor"] == 1653 and p["action"] == "freefall" and j == bounce+2
        if floor == 1389:
            assert 767 in p["pushes"] and p["action"] == "backward air kb"
        if floor == 1404:
            assert p["floor"] == 1585 and p["action"] == "butt slide"
            assert peak == (414.3681640625 if held else 165.7939453125)
        counts = Counter()
        for start,point in choices.items():
            for _,_,seq in alternatives(controls[start]):
                g.load_state(point)
                for k in range(12):
                    pad = seq[k] if k<len(seq) else (controls[start+k] if start+k<len(controls) else CENTER)
                    q = advance(g,s,pad,held)
                    if not q:
                        break
                    check_a(g,held)
                    assert not {'box','child','pickup'}.intersection(q['events'])
                    if q['floor'] in (981,982) and q['vy']==37.5:
                        raise AssertionError((floor,start,seq,k,compact(q)))
                counts[q['action'] if q else 'left']+=1
        print("movement",floor,held,counts,flush=True)
        assert sum(counts.values())==150


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie',type=Path)
    ap.add_argument('surfaces',type=Path)
    args=ap.parse_args()
    with args.surfaces.open() as f:
        mesh={int(row[0]): [tuple(map(int,row[i:i+3])) for i in (5,8,11)]
              for row in (line.split() for line in f)}
    assert len(mesh)==1126
    for floor in CASES:
        replay(args.movie,mesh,floor)

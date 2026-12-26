"""Check the numeric hypotheses of the road-bounce proof on the 2090 replay."""
import argparse
from pathlib import Path
import sys
import struct

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_arch import B, charged, advance, check_a
from rory_arch_flight import choose


def f32(value):
    return struct.unpack("<f", struct.pack("<f", value))[0]


def model_tick(g, last, p):
    """Check the numeric steering premises used by RorySteering.tick."""
    v, yaw = last["speed"], last["yaw"]
    mag = g.read("gMarioState.intendedMag") / 32
    rel = ((g.read("gMarioState.intendedYaw") - yaw) & 65535) >> 4
    sin = g.read(f"gSineTable[{rel}]")
    cos = g.read(f"gSineTable[{(rel+1024)%4096}]")
    assert 36 <= v <= 512 and 0 <= mag <= 1
    nxt = f32(f32(f32(v-f32(.35))+f32(f32(1.5*cos)*mag))-1)
    diff = ((p["yaw"]-yaw+32768) & 65535)-32768
    assert p["speed"] == nxt and abs(diff-512*sin*mag) <= 1.01
    assert nxt+abs(diff)/256 <= v+1.16
    k = (p["yaw"] & 65535) >> 4
    return nxt*g.read(f"gSineTable[{(k+1024)%4096}]")


def static_floor(surface, x, z):
    """Use the exact unrounded plane at X,Z, checking its footprint."""
    (a,b,c) = surface
    for (u,_,v),(h,_,k) in ((a,b),(b,c),(c,a)):
        assert (z-v)*(h-u) <= (x-u)*(k-v)
    dx,dy,dz = (b[i]-a[i] for i in range(3))
    ex,ey,ez = (c[i]-a[i] for i in range(3))
    nx,ny,nz = dy*ez-dz*ey,dz*ex-dx*ez,dx*ey-dy*ex
    assert ny > 0
    return a[1] - (nx*(x-a[0])+nz*(z-a[2]))/ny


def verify_flight(movie, held, surfaces, controls):
    # Check every full airborne sample through the last pre-landing one.
    g,s = charged(movie, held, 2090)
    p = advance(g,s,(B,67,100),held)
    assert p['vy'] == 0 and p['y'] <= -1820
    assert 0 <= p['speed'] <= 274 and abs(p['yaw']) >= 24000
    zsum = 0
    max_error = max_extra = 0
    for j in range(1,70):
        if held:
            controls.append(choose(g,p,2090,j))
        pad=controls[j-1]
        last=p
        p=advance(g,s,pad,held)
        check_a(g,held)
        if p["action"]!="butt slide air":
            break
        term=model_tick(g,last,p)
        if j<40:continue
        if j==40:
            assert p["vy"] == 37.5 and p["floor"] == 1585
            zy=p["z"]
            by=static_floor(surfaces[p["floor"]],p["x"],p["z"])
            assert by <= -1820-(75*(j-1)-741)+80
            continue
        zsum+=term
        t=j-40
        h=static_floor(surfaces[p["floor"]],p["x"],p["z"])
        gap=p['y']-p['floorHeight']
        err=p["z"]-zy-zsum
        extra=gap-(37.5*t-2*t*(t-1)+by-h)
        max_error=max(max_error,err)
        max_extra=max(max_extra,extra)
        assert err <= 1 and extra <= 2
    assert j == (69 if held else 59)
    print("checked",held,j,max_error,max_extra)

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("surfaces", type=Path)
    opt = ap.parse_args()
    with opt.surfaces.open() as f:
        mesh = {int(l[0]):[tuple(map(int,l[i:i+3])) for i in (5,8,11)]
                for l in (row.split() for row in f)}
    assert len(mesh)==1126
    controls = []
    for held in (True,False):
        verify_flight(opt.movie,held,mesh,controls)

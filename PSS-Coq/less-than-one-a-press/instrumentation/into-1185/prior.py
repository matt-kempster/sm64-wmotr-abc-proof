"""Static preceding-wall screen under ordinary straight deceleration into 1185."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy

def test(surfaces, game):
    # Reverse 1185 using the JP angle tables. All yaw values in the
    # small neighborhood of -19881 share this incoming direction.
    normal, _ = surfaces[1185]
    a, _, c, _ = normal
    index = int(abs(c / a) * 1024 + F(1, 2))
    wall_yaw = game.read(f'gArctanTable[{index}]') - 16384
    yaws = [2*wall_yaw - yaw for yaw in range(-19887, -19875)]
    assert wall_yaw == -16058
    assert yaws[6] == -12235
    table, = {(y & 65535) >> 4 for y in yaws}
    dx = -F(game.read(f'gSineTable[{table}]'))
    dz = -F(game.read(f'gSineTable[{(table+1024)%4096}]'))
    print('Incoming yaw', yaws, 'direction', float(dx), float(dz))
    assert dx > 0 > dz
    # Final pushes from this stretch oppose X, add <= .032 times the
    # opposing X displacement to Z.
    for i in (890,1183,1185,1186):
        (u,_,w,_), _ = surfaces[i]
        assert u < 0 and 0 <= w <= -u * F('.032')
    # Once X=620 is crossed, Z must gain ~1629. Without a reflection
    # (or a change in motion) the incoming direction cannot do this.
    # On an unpushed prefix from a prior departure at X >= 620, six
    # moves would exceed X=2275 even allowing one unit of X error.
    vmin = F('324.841644287109375')
    vmax = F('324.97589111328125')
    assert 620 + F('.97')*6*vmin*dx - 1 > 2275
    for k in range(1,7):
        # k moves beginning just after the unknown previous turn.
        lo = (vmin + F(k-1,2))*k
        hi = (vmax + F(k-1,2))*k
        xlo, xhi = max(620,2224-dx*hi-1), min(2275,2275-F('.97')*dx*(lo-vmin)+1)
        max_push = xhi + dx*hi - 2224 + 1
        zlo, zhi = -4073-F('.97')*dz*lo-F('.032')*max_push-1, -4072-dz*hi+1
        # Last turn must send Mario outward relative to the wall,
        # reach plane distance [49,51], and be in projected span
        # with up to 9 units of slack after the push.
        choices = []
        for i, ((u,v,w,o), vs) in surfaces.items():
            if u*dx+w*dz <= 0:
                continue
            ys = min(p[1] for p in vs)-5, max(p[1] for p in vs)+5
            d = [u*x+v*y+w*z+o for x,y,z in product((xlo,xhi),ys,(zlo,zhi))]
            if min(d)>51 or max(d)<49:
                continue
            axis, low, high = (2,zlo,zhi) if abs(u)>F('.707') else (0,xlo,xhi)
            if min(p[axis] for p in vs) > high+9 or max(p[axis] for p in vs) < low-9:
                continue
            choices.append(i)
        print(k, 'X', float(xlo), float(xhi), 'Z', float(zlo), float(zhi), choices)
        if k != 3:
            assert not choices
            continue
        assert choices == [1048,1050]
        assert zlo >= -3719 and zhi <= -3692
        for i in choices:
            (u,v,w,o),vs = surfaces[i]
            assert v == 0 and u > 0
            xx = [(distance-o-w*z)/u for distance,z in product((49,51),(zlo,zhi))]
            print(i,'X',float(min(xx)),float(max(xx)))
            assert 1499 < min(xx) and max(xx) < 1502
        # The upper edge of 1050 in (z,y) lies below -2025 throughout
        # this widened span. Therefore only 1048 is possible if the
        # final wall query is at least -2024 (Mario at least -2084).
        vs = surfaces[1050][1]
        assert all((p[1]+2098)*1219 <= 256*(p[2]+4029) for p in vs)
        assert -2098+F(256*(-3692+9+4029),1219) < -2025
        print('With wall-test height >= -2024, exclude 1050')

if __name__ == '__main__':
    p = Path('reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press')
    rev = runpy.run_path(str(p / 'instrumentation/into-1044/reverse.py'))
    entry = runpy.run_path(str(p / 'instrumentation/alternate-1042/verify.py'))
    game = entry['E']['STAGE']['enter_slide'](True)
    test(rev['normals'](Path('build/pss-tyler/corner-study/surfaces')),game)

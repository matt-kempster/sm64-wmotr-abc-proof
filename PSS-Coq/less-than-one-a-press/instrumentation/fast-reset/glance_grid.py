"""Change contact timing and yaw together on the JP climb into 1067."""
import argparse
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from glance1067 import pads, tick, _driver, HERE, write
from pin_launch_jp import aim, raw_table


def grid(movie):
    g, s = _driver()['S']['start'](movie, True)
    tab = raw_table(g)
    def read(field):
        return g.read('gMarioState.'+field)
    def turn(d):
        pad = aim(tab, read('slideYaw'), read('area.camera.yaw'), d)
        tick(g, pad, True)
    def wall():
        return s.get(read('wall')) or 0

    base = pads()
    for i in range(3585, 6551):
        tick(g, base[i], True)
    source = g.save_state()
    vectors = set()
    for light in (6551, 6565, 6575, 6580, 6585, 6590, 6595, 6599, 6603, 6610, 6620):
        g.load_state(source)
        for i in range(6551, 6679):
            tick(g, (0,64,121) if i < light else (0,17,66), True)
        common = g.save_state()
        for count in (0, 14, 15, 16, 17, 18, 19, 20):
            g.load_state(common)
            for i in range(6679, 6699):
                if i >= 6699-count:
                    turn(-20984)
                else:
                    tick(g, (0,17,66), True)
            start = g.save_state()
            r = dict(light=light, turns=count, z6698=read('pos[2]'), face=read('faceAngle[1]'),
                     paths=0, hit=0, triple=0, fourth=0, fifth=0, reached=0, held=0, fourth_reached=0,
                     four_up=0, five_up=0, four_peak=float('-inf'), five_peak=float('-inf'),
                     min_z=float('inf'), peak=float('-inf'))
            for a in (-16384,-14500,-12000,-8000,0,8192,16384):
                g.load_state(start)
                turn(a)
                one = wall()
                first = g.save_state()
                for b in (-16384,-11500,-8500,-4000,0,8000,16000):
                    g.load_state(first)
                    turn(b)
                    two = wall()
                    second = g.save_state()
                    for c in (-16384,-8000,0,8000,12000,16000):
                        g.load_state(second)
                        turn(c)
                        three = wall()
                        r['paths'] += 1
                        r['hit'] += one == 1067
                        r['triple'] += one == two == three == 1067
                        last = arrived = five = False
                        prev = read('pos[2]')
                        for n in range(6702,6709):
                            turn(-13000)
                            if n == 6702:
                                four = one == two == three == wall() == 1067
                                r['fourth'] += four
                                r['four_up'] += four and read('pos[2]') < prev
                            if n == 6703:
                                five = four and wall() == 1067
                                r['fifth'] += five
                                r['five_up'] += five and read('pos[2]') < prev
                            floor = s[read('floor')]
                            if floor == 1412:
                                if not arrived:
                                    r['reached'] += 1
                                    r['fourth_reached'] += four
                                    arrived = True
                                    vx,vz = read('slideVelX'), read('slideVelZ')
                                    assert n == 6704 and count == 16
                                    assert -1.5 <= vx <= -1.2 and -.7 <= vz <= 0
                                    vectors.add((vx,vz))
                                r['held'] += last
                            if last:
                                assert floor == 1409 and read('slideVelZ') > 0
                            last = floor == 1412
                            z = read('pos[2]')
                            prev = z
                            if four:
                                r['four_peak'] = max(r['four_peak'],read('pos[1]'))
                            if five:
                                r['five_peak'] = max(r['five_peak'],read('pos[1]'))
                            r['peak'] = max(r['peak'],read('pos[1]'))
                            if z < r['min_z']:
                                r.update(min_z=z, y=read('pos[1]'), sample=n, floor=floor,
                                         a=a, b=b, c=c, slideZ=read('slideVelZ'))
            for field in ('four_peak','five_peak'):
                if r[field] == float('-inf'):
                    r[field] = ''
            yield r
    print('Distinct 1412 vectors', len(vectors), sorted(vectors))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie', type=Path)
    ap.add_argument('--record', action='store_true')
    args = ap.parse_args()
    rows = list(grid(args.movie))
    print({k:sum(r[k] for r in rows) for k in ('paths','hit','triple','fourth','fifth','reached','held','fourth_reached','four_up','five_up')})
    print('Farthest', min(rows,key=lambda r:r['min_z']))
    for key in ('peak','four_peak','five_peak'):
        print(key, max(r[key] for r in rows if r[key]!=''))
    path = HERE / 'glance_grid.csv'
    if args.record:
        write(path, rows)
    with path.open(newline='') as f:
        assert list(csv.DictReader(f)) == [{k:str(v) for k,v in r.items()} for r in rows]

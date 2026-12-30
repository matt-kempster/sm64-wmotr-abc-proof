"""Join the recorded JP launch families to the pre-1541/1220 finish window.

Run after building the archives in docs/relaunch.md (including the optional
right post from relaunch_jp.py --setup) and docs/timer-routes.md. The left
bank comes from rory-archive/reproduce.py --launches. No state is supplied to the forward
bank. Starts can overlap across archives. A released is a comparison with
the same numerical target, not a known continuation in that A history.

Each launch must begin an airborne butt slide at zero velocity vertically,
with fresh timer and unused bounce. An intervening relaunch changes the
clock: assess that new launch separately. No controller input, wall push,
position or orientation is borrowed from one history for another.
"""
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import io
import json
from math import ceil
from pathlib import Path
import struct
import sys
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
BUILD = HERE.parents[1] / 'build'
PSS = HERE.parents[4] / 'build/pss-tyler'
GOAL_SPEED = 292.61474609375
AIR = 0x0300088e


class Group(NamedTuple):
    floor: int
    j: int
    n: int
    y_low: float
    y_high: float
    flight: bool


def key(row):
    return tuple(int(row[k]) for k in ('floor', 'bounce_update', 'subsequent_moves'))


def groups():
    with (HERE / 'lead19.csv').open() as src:
        ordinary = {key(r): r for r in csv.DictReader(src)}
    boxes = {}
    with (HERE / 'airlead_regions.csv').open() as src:
        for r in csv.DictReader(src):
            if r['target'] != 'wide' or not int(r['retained_yaw_bins']):
                continue
            k = key(r)
            assert k not in boxes and ordinary[k]['cells'] == r['cells']
            boxes[k] = Group(*k, float(r['y_min']), float(r['y_max']),
                             int(ordinary[k]['remaining_flight_bins']) > 0)
    assert boxes.keys() == ordinary.keys() and len(boxes) == 19
    assert sum(g.flight for g in boxes.values()) == 13
    assert all(1 <= g.j <= 4 and g.j + g.n <= 33 for g in boxes.values())
    # Positive controls. These records begin AFTER a supplied bounce,
    # so only check the remaining n movements. Never add them to starts.
    with (HERE / 'airlead_jp.csv').open() as src:
        controls = list(csv.DictReader(src))
    assert len(controls) == 3
    for r in controls:
        g = boxes[int(r['floor']), int(r['age']), int(r['moves'])]
        assert g.flight and g.y_low-.001 <= float(r['y']) <= g.y_high+.001
        assert all(cost(float(r['speed']), int(r['yaw']), g.n))
    return list(boxes.values())


def angle(a):
    return min(abs((a-b+32768) % 65536 - 32768) for b in range(-23728, -23720))


def cost(v, a, t):
    # Necessary only. RorySteering.costs charges steering to the same
    # positive-speed interval [36,512] as acceleration. No speed comes from
    # a bounce. Dipping below 36 cannot help reach the goal in <=33 moves,
    # even granting +4 per update after that point (no wind or new action).
    d = angle(a)
    return (v + .16*t >= GOAL_SPEED, d <= 513*t,
            v + 1.16*t - d/256 >= GOAL_SPEED)


def window(g):
    # Maximum 80 units of lift on an ordinary first contact, and zero
    # initial lift. Drop through j-1 complete updates, then allow any of
    # the four quarters. Widen both ends for rounding and table printing.
    fall = 2*(g.j-1)*(g.j-2)
    return g.y_low+fall+(g.j-1)-80-.1, g.y_high+fall+4*(g.j-1)+.1


def cycle_ceiling():
    """Generous Y gain from one launch to the next immediate relaunch.

    Use ordinary gravity, no wind, no lost quarters or Y changes except
    live floor snaps, |Y| <= 8192. One bounce at most. A held throughout.
    After update 19, descent cannot shrink and lift is already capped.
    A cycle without a rebound has no positive ballistic gain. A landing can
    take place on any quarter, even while still rising. For an upper bound,
    give all positive ascent and ignore any descent after the bounce.
    """
    best = 0
    for j in range(1, 20):
        # The first update has vy = 0. The jth includes at least one
        # quarter of descent at vy = -4*(j-1) before any floor snap.
        prior_drop = sum(4*k for k in range(j-1)) + (j-1)
        lift = min(2*j, 37.5)
        rise = sum(max(0, lift-4*k) for k in range(10))
        best = max(best, rise-prior_drop)
    assert best == 3
    # At most 19 descending updates and 10 rising updates matter here.
    # 0.001 per binary32 addition is generous. Later descending changes
    # are nonpositive. The 80 allowance covers integer floor queries.
    # Count a rebound, final landing and at most THREE grounded snaps:
    # the last ground quarter leaves the floor and copies the current Y.
    return ceil(best + 4*(19+10)*.001 + 5*80)


class Launch(NamedTuple):
    ident: str
    height: float
    speed: float
    yaw: int


def recorded(starts):
    for side, filename, count in [
        ('1220', PSS / 'rory890/arch-launches', 996),
        ('1541', BUILD / 'relaunch_jp_right.txt', 1106),
    ]:
        rows = filename.read_text().splitlines()
        assert len(rows) == count
        for row in rows:
            n, sx, sy, x, y, z, v, yaw, floor, vy = row.split()
            assert float(vy) == 0
            starts['post', 'held', side].append(
                Launch(f'{n}:{sx}:{sy}', float(y), float(v), int(yaw)))
    # relaunch_jp.trial verifies air -> ground -> air with cleared
    # actionTimer, actionState and vy on every retained plan.
    with (BUILD / 'relaunch_jp.csv').open() as src:
        records = list(csv.DictReader(src))
    assert len(records) == 906 and len({r['landing'] for r in records}) == 14
    # Compare the actual grounding update to its immediate next takeoff.
    # These are sample maxima. They are not limits on other inputs.
    for threshold,count,best in [(0,906,1.965240478515625),(250,201,-.229095458984375)]:
        gains=[float(r['speed'])-float(r['incoming']) for r in records
               if float(r['incoming'])>=threshold]
        assert len(gains)==count and max(gains)==best
        print('Landing speed >=',threshold,'samples',count,'largest change',best,file=sys.stderr)
    for i, r in enumerate(records, 1):
        starts['reset', 'held', r['landing']].append(
            Launch(str(i), float(r['offY']), float(r['speed']), int(r['yaw'])))


def pack(pads, held):
    assert all(0 <= b < 32768 for b, x, y in pads)
    return b''.join(struct.pack('>Hbb', b | (32768 if held else 0), x, y)
                    for b, x, y in pads)


def detailed(starts):
    # timer_routes.py called bidirectional_forward.validate on all paths
    # and all branch rows. Recheck the saved input digest. Count repeated
    # prefixes only once within this archive, even across named paths.
    data = json.loads((PSS / 'bidirectional/timers/forward.json').read_text())
    assert data['schema'] == 1
    seen = {}
    stats = Counter()
    for r in data['routes']:
        assert r['controller'] and r['detailed']
        held, h = r['held'], r['history']
        opening = data['openings'][r['opening']]
        assert opening['source'] == r['source'] and opening['held'] == held
        assert opening['first'] + len(opening['pads']) == h['first']
        raw = pack(opening['pads'] + h['pads'], held)
        assert sha256(raw).hexdigest() == r['padSHA256']
        name = ('982' if r['source']=='982' else
                '1040' if r['id'].startswith('timer-cross-') else
                'right' if r['id']=='timer-pillar-held' else 'left')
        histories = [('main', raw, r['rows'])]
        for edge in r['transitions']:
            cut = 4*(edge['sample'] - opening['first'])
            for i, branch in enumerate(edge['branches']):
                histories.append((f"{edge['sample']}b{i}",
                                  raw[:cut]+pack(branch['pads'],held), branch['rows']))
        for tag, pads, rows in histories:
            for p in rows:
                end = 4*(p['sample'] - opening['first']+1)
                assert pads[end-4:end] == pack([p['pad']], held)
                stats['rows'] += 1
                slide = p['slide']
                if (1588 <= p['x'] <= 1593 and -2696 <= p['z'] <= -2694 and
                        -1919.165771484375 <= p['y'] <= -1904.8060302734375):
                    stats['position'] += 1
                    if (p['act'] == AIR and slide['state']==1 and p['vy']==-75 and
                            p['speed']==GOAL_SPEED and angle(p['yaw'])==0):
                        stats['incoming'] += 1
                if not slide['launch']:
                    continue
                assert p['act']==AIR and slide['timer']==slide['state']==p['vy']==0
                stats['launch'] += 1
                prefix = held, sha256(pads[:end]).digest()
                result = tuple(p[k] for k in ('x','y','z','speed','yaw','floor'))
                if prefix in seen:
                    assert seen[prefix] == result
                    continue
                seen[prefix] = result
                kind = 'bank_reset' if slide['reset'] else 'bank_launch'
                starts[kind, 'held' if held else 'up', name].append(
                    Launch(f"{r['id']}:{tag}:{p['sample']}",p['y'],p['speed'],p['yaw']))
    print('Timer archive',len(data['routes']),'paths,',sum(len(r['transitions']) for r in data['routes']),
          'branch windows,',dict(stats),len(seen),'distinct launch prefixes',file=sys.stderr)
    assert not stats['incoming']


def freefall():
    # pinReturn.py checked these drop coordinates within .001 and
    # verified *freefall* under both A histories. Keep them separate.
    drops = []
    for line in (HERE / 'pinReturn.pads').read_text().splitlines():
        fields, controls = line.split('|')
        tag, bank, batch, num, t, x, y, z, v, a, f = fields.split()
        pads = list(map(int, controls.split()))
        assert len(pads)%3 == 0 and all(0 <= b < 32768 for b in pads[::3])
        drops.append((float(y), float(v)))
    assert len(drops)==22 and max(y for y,v in drops)+.001 < -1358
    print('Separate JP freefall drops from 982:',len(drops),
          'highest Y',max(y for y,v in drops),'peak speed',max(v for y,v in drops),
          'only speed passes',sum(v-.001+.16*33>=GOAL_SPEED for y,v in drops),
          file=sys.stderr)


def summary():
    targets = groups()
    cycle = cycle_ceiling()
    starts = defaultdict(list)
    recorded(starts)
    detailed(starts)
    freefall()
    yield ('archive','A','source','n','highest_y','fastest','fastest_id',
           'smallest_yaw_gap','height_pass','speed_pass','turn_pass','speed_turn_pass',
           'all_pass','min_more_resets_19','min_more_resets_13','min_more_resets_1597')
    for label, rows in sorted(starts.items()):
        highest = max(r.height for r in rows)
        fast = max(rows,key=lambda x:x.speed)
        totals = Counter()
        for r in rows:
            # Each predicate must hold for the SAME group and same
            # movement count. Even a surviving intersection would still
            # need contact X/Z, camera, floor order and a complete replay.
            assert 36 <= r.speed <= 512
            options = set()
            for g in targets:
                lo, hi = window(g)
                height = lo <= r.height <= hi
                speed, turn, joint = cost(r.speed,r.yaw,g.j+g.n)
                for k, ok in enumerate((height,speed,turn,speed and turn and joint,
                                         height and speed and turn and joint)):
                    if ok:
                        options.add(k)
            totals.update(options)
        def extra(group):
            # Optimistic lower bound only: prior chains do not have to
            # preserve the final heading, speed, X/Z, or even support.
            return min(max(0,ceil((window(g)[0]-highest)/cycle)) for g in group)
        # Only inherited A has the measured continuation in this check.
        additional = (extra(targets), extra(g for g in targets if g.flight),
                      extra(g for g in targets if g.floor==1597)) if label[1]=='held' else ('','','')
        yield (*label,len(rows),highest,fast.speed,fast.ident,min(angle(r.yaw) for r in rows),
               *(totals[i] for i in range(5)),*additional)
    print('Per-cycle upper bound',cycle,'launch Y lower bounds',
          *(min(window(g)[0] for g in gs) for gs in (targets,
            [g for g in targets if g.flight],[g for g in targets if g.floor==1597])),
          file=sys.stderr)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Require Python assertions')
    buf = io.StringIO()
    csv.writer(buf,lineterminator='\n').writerows(summary())
    output = HERE / 'finish_charge.csv'
    if sys.argv[1:]==['--write']:
        output.write_bytes(buf.getvalue().encode())
    elif sys.argv[1:]==['--check']:
        assert output.read_text()==buf.getvalue()
    elif not sys.argv[1:]:
        sys.stdout.write(buf.getvalue())
    else:
        raise SystemExit('Use no arguments, --write, or --check')

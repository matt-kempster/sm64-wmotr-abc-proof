"""Regenerate the finish-linked list of open first rebounds.

The JP examples validate that the filters retain actual continuations.
A passing box can contain disconnected holes and supports no entry claim.
Only the six spent-bounce approaches go through this join. In particular,
do not assign this timer to the T11 or Rory freefall controls.
"""
import csv
import io
from collections import defaultdict
from math import ceil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def read(name):
    with (HERE/(name+'.csv')).open(encoding='utf-8') as f:
        return list(csv.DictReader(f))


def index(rows, *cols):
    result = {tuple(int(row[c]) for c in cols): row for row in rows}
    assert len(result) == len(rows)
    return result


def in_box(row, p):
    return all(float(row[k+'_lo'])-.00001 <= float(p[k]) <= float(row[k+'_hi'])+.00001
               for k in 'xyz')


def replay_check(rows, faces, clocks, narrow):
    # The three 1601 schedules share one post-bounce starting state.
    supplied = read('airlead_jp') + [
        dict(age=2, moves=31, floor=1601, x=4573.7958984375, y=-403.5018310546875,
             z=5935.4306640625, speed=305.3633117675781, yaw=32573)]
    controls = {}
    for item in supplied:
        j,n,f = (int(item[k]) for k in ('age','moves','floor'))
        p = faces[2,j,n,f]
        b = clocks[2,j,n]
        assert in_box(p,item) and in_box(b,item)
        assert float(b['bounce_speed_lo']) <= float(item['speed']) <= float(b['bounce_speed_hi'])
        assert any(int(a) <= int(item['yaw'])+wrap <= int(c)
                   for a,c in (r.split('..') for r in p['flight_yaw_intervals'].split())
                   for wrap in (-65536,0,65536))
        assert narrow[f,j,n]['supplied_rebound_JP_pickup']
        controls[f] = (2,j,n,f)
    cells = [r for r in rows if r['pairs']]
    assert len(cells)==15
    stages = defaultdict(dict)
    for r in rows:
        if r['pairs']:
            continue
        stages[r['line']][r['stage']] = r
    complete = defaultdict(list)
    for name, s in stages.items():
        if 'air' not in s:
            continue
        assert int(s['before Z']['box']) < int(s['before Z']['child']) < int(s['before Z']['pickup'])
        if name.startswith('Rory') or name.startswith('T11'):
            continue
        k = controls[int(name.split('-')[0])]
        assert int(s['air']['timer'])==sum(k[1:3]) and int(s['air']['state'])==1
        a=s['landing']
        assert a['action']=='butt slide' and float(a['vy'])==-75 and 290 <= float(a['speed']) <= 293
        assert -23728 <= int(a['yaw']) <= -22689
        assert any(c['floor']==a['floor'] and all(float(c[t+'0'])<=float(a[t+'0'])<=float(c[t+'1'])
                   for t in 'xyz') for c in cells)
        assert int(s['launch']['timer'])==int(s['launch']['state'])==0
        assert int(s['rebound']['floor'])==1585 and s['before Z']['bbmaths_inner']=='1'
        complete[k].append(name)
    assert sum(map(len,complete.values()))==6
    return complete


def calculate():
    fields = ('landing_q','bounce_update','subsequent_moves')
    clocks = index(read('resetclock'),*fields)
    faces = index(read('resetfaces'),*fields,'floor')
    narrow = index(read('finish_groups'),'floor',*fields[1:])
    assert len(clocks)==260 and len(narrow)==51
    assert {(*key,int(f)) for key,b in clocks.items() for f in b['bounce_faces'].split()}==set(faces)
    links = replay_check(read('finish_targets'),faces,clocks,narrow)
    charges=read('finish_charge')
    held=[r for r in charges if r['A']=='held']
    banks = {
        'posts':[r for r in held if r['archive']=='post'],
        'arch_reset':[r for r in held if r['archive']=='reset'],
        '982':[r for r in held if r['source']=='982'],
    }
    # The two banks overlap. Never add their record counts together.
    assert [sum(int(r['n']) for r in b) for b in banks.values()]==[2102,906,42]
    cycle=404
    result=[]
    for k,r in faces.items():
        if not r['flight_yaw_intervals']:
            continue
        q,j,n,f=k
        b=clocks[q,j,n]
        # From a zero-lift fresh launch to the last landing there are
        # j + n + 1 speed updates. The last one may land on quarter one.
        speed=290-.16*(j+n+1)
        y=float(r['launch_y_lo'])
        assert float(r['launch_y_hi']) < -246.75
        assert all(float(a['highest_y'])<y and float(a['fastest'])<speed for a in charges)
        assert j+n<=33 and 20<=n and 1<=j<=9
        resets={name:ceil((y-max(float(a['highest_y']) for a in bank))/cycle)
                for name,bank in banks.items()}
        result.append(dict(**r, first_bounce_vy=2*j, first_bounce_timer=j,
                           speed_lo=b['bounce_speed_lo'],speed_hi=b['bounce_speed_hi'],
                           min_launch_speed_bound=f'{speed:.3f}',
                           min_resets_posts=resets['posts'],min_resets_arch_reset=resets['arch_reset'],
                           min_resets_982=resets['982'],prepared_JP_lines=' '.join(links.get(k,[]))))
    print('Clock combinations',len(clocks),'with surfaces',sum(bool(b['bounce_faces']) for b in clocks.values()),
          'floor combinations',len(faces),'with flight bins',len(result),
          'floors',len({r['floor'] for r in result}),
          'remaining clocks',len({tuple(r[c] for c in fields) for r in result}))
    for key in ('launch_y_lo','min_launch_speed_bound','min_resets_posts','min_resets_arch_reset','min_resets_982'):
        print(key,min(float(r[key]) for r in result))
    print('JP controls',sorted(name for names in links.values() for name in names))
    return result


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Checks require Python assertions.')
    rows=calculate()
    stream=io.StringIO()
    out=csv.DictWriter(stream,fieldnames=list(rows[0]),lineterminator='\n')
    out.writeheader()
    out.writerows(rows)
    dest=HERE/'finish_chain.csv'
    if sys.argv[1:]==['--write']:
        dest.write_bytes(stream.getvalue().encode('utf-8'))
    else:
        assert dest.read_text(encoding='utf-8')==stream.getvalue()

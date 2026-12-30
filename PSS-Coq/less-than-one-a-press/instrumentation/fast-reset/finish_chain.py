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
# RorySteering.speed_estimate is tighter than the rounded 0.16 in
# RorySteering.costs. The cosine times magnitude is at most one.
AIR_GAIN=.153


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


def cycle_heights():
    """Upper height gain in eighths, by number of air controls per cycle.

    Mirror Direct1597.dist / Spent1541.sum and grant the full one unit
    rounding allowance per cycle. Earliest impact maximizes height at
    each j. Count a partial landing as a full steering update. Ignore all
    horizontal constraints. This extra optimization is calculator-only.
    """
    best=defaultdict(lambda: -10**9)
    for j in range(1,513):
        k=4*j-3
        d=(8*(k//4)*(k//4-1)+4*(k//4)*(k%4) if k<76 else 2736+75*(k-76))
        height=8*(5*80+1)-2*d
        for m in range(2048-k+1):
            controls=j+(m+3)//4
            best[controls]=max(best[controls],height)
            height+=max(-150,min(75,4*j)-8*(m//4))
    assert max(best.values())==404*8
    assert max(h+128*t for t,h in best.items())==600*8
    assert max(h+160*t for t,h in best.items())==689*8
    return best


def cycle_costs(tiers,top,speed):
    # The empirical comparison uses the best gains checked against the
    # 906 immediate launches in finish_charge.py. These are deliberately
    # rounded in Mario's favor. Neither is a universal speed theorem.
    one=cycle_heights()
    bounds={0:0}
    for i in range(1,5):
        gain=defaultdict(lambda: -10**9)
        for a,h in bounds.items():
            for b,g in one.items():
                gain[a+b]=max(gain[a+b],h+g)
        bounds=gain
        costs=[]
        for low,_,row in (item for count,subset in tiers.items() if count<=i for item in subset):
            allowed=[t for t,h in gain.items() if top+h/8+.001>=low]
            if not allowed:
                continue
            # Count only earlier flights here. min_launch_speed_bound
            # already grants maximal acceleration on the final flight.
            air=max(allowed)
            if low-top>560.001 and i in (2,3):
                assert air <= {2:39,3:75}[i]
            goal=float(row['min_launch_speed_bound'])
            required=goal-speed-AIR_GAIN*air
            # Either all landings are fast, or restart at the last slow
            # landing and give it all earlier air and ground updates too.
            possible=goal<=max(speed-.229*i,250+1.966*i)+AIR_GAIN*air
            row[f'air_updates_{i}']=air
            row[f'ground_gain_needed_{i}']=f'{required:.6f}'
            row[f'measured_rates_{i}']='open' if possible else 'short'
            if i==3:
                loose=290-speed-.16*(air+int(row['bounce_update'])+int(row['subsequent_moves'])+1)
                row['loose_gain_needed_3']=f'{loose:.6f}'
            costs.append((air,required,possible))
        if costs:
            print(i,'cycles, rows passing height',len(costs),'max earlier air updates',
                  max(n for n,_,_ in costs),'net ground speed gain required',min(c for _,c,_ in costs),
                  'rows with nonpositive cost',sum(c<=0 for _,c,_ in costs),
                  'within measured rates',sum(ok for _,_,ok in costs))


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
    assert len(cells)==15 and sum(int(r['pairs']) for r in cells)==495296512
    assert sum(int(r['later_jp_exact_rebounds']) for r in cells)==32
    for c in cells:
        assert c['later_jp_checks']==c['later_jp_inner']==c['later_jp_pickups']=='5'
        assert c['yaw_bin_checks']==c['yaw_bin_pickups']=='16'
        assert 1470 <= float(c['x0']) <= float(c['x1']) <= 1477
        assert -1943 <= float(c['y0']) == float(c['y1']) <= -1942
        assert -2789 <= float(c['z0']) <= float(c['z1']) <= -2783
    stages = defaultdict(dict)
    for r in rows:
        if r['pairs']:
            continue
        stages[r['line']][r['stage']] = r
    complete = defaultdict(list)
    original = [s['before Z'] for s in stages.values() if 'air' in s]
    assert len(original)==9 and all(r['z_offsets_winning']=='0' for r in original)
    assert [r['line'] for r in original if r['bbmaths_inner']!='1']==['T11-1510']
    probes = [stages[line]['rebound'] for c in cells for line in c['probe_links'].split()]
    assert len(probes)==75
    assert len({tuple(r[k] for k in ('x0','y0','z0','speed','yaw','floor','vy')) for r in probes})==4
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
    entries = index(read('resetentry'),*fields,'floor')
    assert set(entries) == {k for k,r in faces.items() if r['flight_yaw_intervals']}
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
        speed=290-AIR_GAIN*(j+n+1)
        y=float(r['launch_y_lo'])
        assert float(r['launch_y_hi']) < -246.75
        assert all(float(a['highest_y'])<y and float(a['fastest'])<speed for a in charges)
        assert j+n<=33 and 20<=n and 1<=j<=9
        resets={name:ceil((y-max(float(a['highest_y']) for a in bank))/cycle)
                for name,bank in banks.items()}
        entry=entries[k]
        possible=int(entry['quarter_mask'])
        unknown=int(entry['uncached_mask'])
        assert 0 <= possible <= 15 and 0 <= unknown <= 15
        assert bool(unknown) == bool(int(entry['unresolved']))
        assert bool(possible) == bool(int(entry['retained_pieces']))
        def quarters(mask):
            return ' '.join(str(i+1) for i in range(4) if mask & (1<<i))
        bounds={}
        for coord in ('x','y','z','launch_yaw'):
            lower,upper=(entry[coord+'_'+suffix] for suffix in ('lo','hi'))
            if possible:
                assert float(lower)<=float(upper)
            else:
                assert lower==upper==''
            bounds['cached_'+coord+'_lo']=lower
            bounds['cached_'+coord+'_hi']=upper
        status='outside grid' if unknown else 'open' if possible else 'excluded'
        result.append(dict(**r, first_bounce_vy=2*j, first_bounce_timer=j,
                           speed_lo=b['bounce_speed_lo'],speed_hi=b['bounce_speed_hi'],
                           min_launch_speed_bound=f'{speed:.3f}',
                           min_resets_posts=resets['posts'],min_resets_arch_reset=resets['arch_reset'],
                           min_resets_982=resets['982'],prepared_JP_lines=' '.join(links.get(k,[])),
                           ordinary_entry=status,possible_bounce_quarters=quarters(possible),
                           uncached_bounce_quarters=quarters(unknown),**bounds))
    print('Clock combinations',len(clocks),'with surfaces',sum(bool(b['bounce_faces']) for b in clocks.values()),
          'floor combinations',len(faces),'with flight bins',len(result),
          'floors',len({r['floor'] for r in result}),
          'remaining clocks',len({tuple(r[c] for c in fields) for r in result}))
    for label,subset in [('all',result),('after ordinary entry',[r for r in result if r['ordinary_entry']!='excluded'])]:
        print(label,len(subset),'outside grid',sum(r['ordinary_entry']=='outside grid' for r in subset),
              'floors',sorted({int(r['floor']) for r in subset}))
        if subset:
            for key in ('launch_y_lo','min_launch_speed_bound','min_resets_posts','min_resets_arch_reset','min_resets_982'):
                print(key,min(float(r[key]) for r in subset))
    print('JP controls',sorted(name for names in links.values() for name in names))
    for q in range(1,5):
        subset=[r for r in result if int(r['landing_q'])==q]
        print('Quarter',q,'before support',len(subset),'after',
              sum(r['ordinary_entry']!='excluded' for r in subset),
              'rebound queries before support',sum(int(r['queries']) for r in subset))
    # A surviving launch must satisfy the forward height bound and
    # the inverse of the first contact, in the same row. Preserve the
    # broader bound when any quarter left the grid.
    tiers=defaultdict(list)
    top=max(float(a['highest_y']) for a in banks['posts'])
    for row in result:
        row['loose_gain_needed_3']=''
        for i in range(2,5):
            row[f'air_updates_{i}']=''
            row[f'ground_gain_needed_{i}']=''
            row[f'measured_rates_{i}']=''
        if row['ordinary_entry']=='excluded':
            continue
        low,high=float(row['launch_y_lo']),float(row['launch_y_hi'])
        if row['ordinary_entry']=='open':
            low=max(low,float(row['cached_y_lo']))
            high=min(high,float(row['cached_y_hi']))
        assert low<=high
        tiers[ceil((low-top)/cycle)].append((low,high,row))
    for count,items in sorted(tiers.items()):
        print('At least',count,'additional post resets:',len(items),'rows',
              'floors',sorted({int(r['floor']) for _,_,r in items}),
              'launch Y span',min(a for a,_,_ in items),max(b for _,b,_ in items),
              'minimum speed bound',min(float(r['min_launch_speed_bound']) for _,_,r in items))
    print('Minimum climb from the highest post',min(a for rows in tiers.values() for a,_,_ in rows)-top)
    cycle_costs(tiers,top,max(float(r['fastest']) for r in banks['posts']))
    return result


def refinement(rows,generate):
    """Repeat the no-ground-loss three-cycle cases at half the tile width."""
    keys=('landing_q','bounce_update','subsequent_moves','floor')
    cases=index([r for r in rows if r['loose_gain_needed_3']!='' and
                 float(r['loose_gain_needed_3'])<=0],*keys)
    assert len(cases)==14
    assert min(float(r['ground_gain_needed_3']) for r in cases.values())>.1525
    if generate:
        inputs=index(read('resetfaces'),*keys)
        writer=csv.DictWriter(sys.stdout,fieldnames=list(next(iter(inputs.values()))),lineterminator='\n')
        writer.writeheader()
        writer.writerows(inputs[key] for key in cases)
        return
    fine=index(read('resetentry14'),*keys)
    assert set(fine)==set(cases)
    for key,r in fine.items():
        assert int(r['uncached_mask'])==0 and int(r['quarter_mask'])==15
        assert -1225.478<=float(r['y_lo'])<=float(r['y_hi'])<=-1115.935
        for axis in ('x','y','z','launch_yaw'):
            assert max(float(cases[key]['cached_'+axis+'_lo']),float(r[axis+'_lo'])) <= min(
                float(cases[key]['cached_'+axis+'_hi']),float(r[axis+'_hi']))
    print('Refined three-cycle cases',len(fine),'all four first-contact quarters still open')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Checks require Python assertions.')
    if sys.argv[1:]==['--refine-input']:
        refinement(read('finish_chain'),True)
        sys.exit()
    if sys.argv[1:] not in ([], ['--check'], ['--write']):
        raise SystemExit('Use no arguments, --check, --write or --refine-input')
    rows=calculate()
    refinement(rows,False)
    stream=io.StringIO()
    out=csv.DictWriter(stream,fieldnames=list(rows[0]),lineterminator='\n')
    out.writeheader()
    out.writerows(rows)
    dest=HERE/'finish_chain.csv'
    if sys.argv[1:]==['--write']:
        dest.write_bytes(stream.getvalue().encode('utf-8'))
    else:
        assert dest.read_text(encoding='utf-8')==stream.getvalue()

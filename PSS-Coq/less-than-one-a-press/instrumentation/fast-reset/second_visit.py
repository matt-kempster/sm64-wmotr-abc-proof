"""JP two-visit suffix. Use the real child of the rollout box.
The only supplied state is Mario's incoming flight after sample 4470.
Also check the same raw inputs without that change. No new A.
"""
import argparse
import csv
import itertools
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from first_visit import _driver, _objects, inputs, tick, observe
from pin_launch_jp import raw_table, aim

HERE = Path(__file__).resolve().parent
STATE = (-4670, -2990, -3358, 257.5, -10240)
KEYS = ('action','x','y','z','speed','yaw','vy','floor','timer','state','events')
HEADER = ('step','buttonsWithoutA','stickX','stickY',*KEYS)


def arrive(movie, held):
    g, s = _driver()["S"]["start"](movie, held)
    first = {}
    for j, pad in inputs().items():
        tick(g, pad, held)
        p = observe(g, s)
        for event in p['events']:
            first.setdefault(event, j)
        if j == 4470:
            break
    assert first['box']==4245 and first['child']==4254 and 'pickup' not in first
    assert p['action']=='dive slide' and p['floor']==1585
    child = _objects(g).child_hint
    assert tuple(g.read(child+'.'+k) for k in ('oPosX','oPosY','oPosZ','oIntangibleTimer')) == (-6385,-4165,5770,0)
    return g, s, g.save_state()


def incoming(g, surfaces, pose):
    # This is the missing link. Preserve the stage, star, input and camera.
    x, y, z, speed, yaw = pose
    vx,vz = [speed*g.read(f'gSineTable[{(a%65536)//16}]') for a in (yaw,yaw+16384)]
    floor = next(k for k,f in surfaces.items() if f==1653)
    fields = {'action':0x0300088e, 'prevAction':0x00840452, 'actionArg':0,
              'actionTimer':29, 'actionState':1, 'floor':floor, 'floorHeight':-8191.,
              'faceAngle[1]':yaw, 'slideYaw':yaw, 'forwardVel':speed, 'peakHeight':y,
              'vel[0]':vx, 'vel[1]':-75., 'vel[2]':vz, 'slideVelX':vx, 'slideVelZ':vz}
    for k,v in fields.items():
        g.write('gMarioState.'+k,v)
    for i,v in enumerate((x,y,z)):
        g.write(f'gMarioState.pos[{i}]', float(v))
        g.write(f'gMarioObject.header.gfx.pos[{i}]', float(v))


def play(ctx, held, pose, fixed=None):
    g, s, root = ctx
    g.load_state(root)
    if pose is not None:
        incoming(g, s, pose)
    table = raw_table(g) if fixed is None else None
    rows = []
    for step in range(-1,46):
        rel = 0 if step<=3 else 16384 if step<=23 else 32768 if step<=29 else 16384 if step<=32 else 0
        pad = fixed[step+1] if fixed is not None else aim(
            table, g.read('gMarioState.faceAngle[1]'), g.read('gMarioState.area.camera.yaw'), rel)
        assert pad[0] == 0
        tick(g, pad, held)
        p = observe(g, s)
        p.update(timer=g.read('gMarioState.actionTimer'),state=g.read('gMarioState.actionState'),
                 events=' '.join(p['events']))
        rows.append(dict(zip(HEADER, (step,*pad,*(p[k] for k in KEYS)))))
    return rows


def success(r):
    return (r[0]['floor']==1393 and r[0]['action']=='butt slide'
            and r[1]['action']=='butt slide air' and r[1]['timer']==r[1]['state']==0
            and r[30]['floor']==1585 and r[30]['vy']==37.5 and r[30]['state']==1
            and 'pickup' in r[-1]['events'])


def record(dest, rows, save):
    if save:
        with dest.open('w', newline='') as stream:
            w = csv.DictWriter(stream, fieldnames=rows[0].keys(), lineterminator='\n')
            w.writeheader()
            w.writerows(rows)
    with dest.open(newline='') as stream:
        assert list(csv.DictReader(stream)) == [{k:str(v) for k,v in r.items()} for r in rows]


def grid(ctx, held, pads):
    # Every point has the same 47 pads. Count only the stated route.
    totals = []
    boxes = {j: [] for j in (-1,0,29,44)}
    for x,y,z in itertools.product(range(-4674,-4665,2),(-2994,-2990,-2986),range(-3362,-3353,2)):
        wins = []
        for speed,yaw in itertools.product((257.,257.5,258.),(-10272,-10240,-10208)):
            r = play(ctx,held,(x,y,z,speed,yaw),pads)
            assert any('pickup' in p['events'] for p in r)==held
            assert r[0]['floor']==1393 and r[1]['state']==r[1]['timer']==0
            assert r[30]['floor']==1585 and r[30]['vy']==37.5
            assert r[31]['vy']==(33.5 if held else 9.375)
            for j in boxes:
                boxes[j].append(r[j+1])
            if success(r):
                wins.append((speed,yaw))
        totals.append(dict(x=x,y=y,z=z,wins=len(wins),pairs=' '.join(f'{v}/{a}' for v,a in wins)))
    bounds=[]
    for j,rows in boxes.items():
        row=dict(step=j)
        for key in ('x','y','z','speed','yaw','vy'):
            row[key+'Min']=min(r[key] for r in rows)
            row[key+'Max']=max(r[key] for r in rows)
        bounds.append(row)
    return totals,bounds


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie',type=Path)
    ap.add_argument('--save',action='store_true')
    ap.add_argument('--grid',action='store_true')
    args=ap.parse_args()
    for held in (True,False):
        ctx=arrive(args.movie,held)
        if held:
            plan=play(ctx,held,STATE)
            pads=[tuple(r[k] for k in HEADER[1:4]) for r in plan]
        observed=play(ctx,held,STATE,pads)
        print('held',held,'supplied',observed[-1])
        if held:
            assert success(observed) and observed==plan
        else:
            assert all('pickup' not in r['events'] for r in observed)
            print('first difference',next(r for a,r in zip(plan,observed) if a!=r))
        suffix='' if held else '_released'
        record(HERE/f'second_visit{suffix}.csv',observed,args.save)
        ordinary=play(ctx,held,None,pads)
        assert all('pickup' not in r['events'] for r in ordinary)
        print('unchanged',ordinary[-1])
        if args.grid:
            tests,bounds=grid(ctx,held,pads)
            print('passes',sum(r['wins'] for r in tests),'of',len(tests)*9)
            record(HERE/f'second_visit_grid{suffix}.csv',tests,args.save)
            record(HERE/f'second_visit_bounds{suffix}.csv',bounds,args.save)


if __name__=='__main__':
    main()

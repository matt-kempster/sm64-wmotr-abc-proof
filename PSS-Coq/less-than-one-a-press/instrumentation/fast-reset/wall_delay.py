"""Rebuild combined 982 wall-assisted and delayed returns from raw controls.

Run with the local Wafel Python. One uninterrupted JP game-physics calculation
per line from the ordinary stage spawn. No emulator or saved state. --export
writes local pads and measured movement for each line under build/paired-982.
"""
import argparse
import math
import csv
import sys
from pathlib import Path
from struct import pack
from hashlib import sha256

sys.path.insert(0, str(Path(__file__).resolve().parent))
from wall_charge import A, HERE, JP, run, stream, tick

END = 4240
OUT = Path("build/paired-982")
HARD = [(-22,-122), (14,-82), (-83,-126), (41,-74), (22,-101),
        (-106,-40), (13,-128)] + [(-8,-128), (8,-123)] * 5 + [
        (-18,-68), (14,-73), (-12,-116)]
# 4077 launch, air stick 4078-4092, 4096 landing and C-up steering on 4119.
TURN = {
    'straight': ((9,-76), -19, (-27,-12), (-35,-116)),
    'near': ((9,-76), -19, (58,-20), (-35,-116)),
    'compensated': ((9,-76), -19, (-24,-13), (-37,-122)),
    'angled': ((16,-70), -57, (13,-15), (-35,-116)),
}
CASES = ['early', 'delayed', 'east', 'wide', *TURN]
FIELDS = ('action','floor','wall','x','y','z','speed','yaw','slide','cam',
          'vx','vy','vz','sx','sz','floorHeight','pushes','events')


def reference():
    """Independently check all 22 samples in the older delayed return log."""
    pads = stream()[1]
    root = HERE.parent/'oblique-982'
    for row in JP['rows'](root/'inputs.csv'):
        pads[int(row['sample'])] = A, int(row['x']), int(row['y'])
    g = JP['boot']()
    rows = {int(row['sample']):row for row in JP['rows'](root/'observations.csv')}
    assert list(rows) == list(range(3580,3602))
    for n in range(34,3602):
        tick(g,pads[n])
        assert pads[n][0] & A and not g.read('gPlayer1Controller.buttonPressed') & A
        if n in rows:
            row = rows[n]
            read = lambda key: g.read('gMarioState.'+key)
            assert read('action') == int(row['action'],16)
            assert read('faceAngle[1]') == int(row['face_yaw'])
            assert read('slideYaw') == int(row['slide_yaw'])
            assert (*read('pos'), *read('vel'), read('forwardVel'), read('floorHeight')) == tuple(
                float(row[k]) for k in ('x','y','z','vx','vy','vz','forward','floor_height'))
    print('Original delayed return reproduced from the JP spawn')


def controls(case):
    orig = [(A, int(r['x']), int(r['y']))
            for r in JP['rows'](HERE.parent/'oblique-982/inputs.csv')]
    old = stream()[1]
    if case == 'early':
        return dict(enumerate(orig[:7],4053)), 4059
    if case == 'delayed':
        pads = dict(enumerate(orig,4055))
        pads.update({n:old[n-491] for n in range(4076, END+1)})
        pads.update({n:(A,-20,-128) for n in range(4076,4091)})
        pads[4094] = A,-30,-27
        return pads, END
    if case == 'east':
        pads = dict(enumerate(orig[:6],4055))
        pads.update({i:(A,127,0) for i in range(4061,4091)})
        return pads, 4090
    pads = {n:(A,*xy) for n,xy in enumerate(HARD,4057)}
    assert max(pads) == 4076
    pads.update({n:old[n-493] for n in range(4077, END+1)})
    if case == 'wide':
        pads[4077] = A,27,-88
        pads[4078] = A,0,-128
    else:
        launch, x, land, turn = TURN[case]
        pads[4077] = A,*launch
        pads.update({i:(A,x,-128) for i in range(4078,4093)})
        pads[4096] = A,*land
        pads[4119] = A|8,*turn
    return pads, END


def replay(case, export=False):
    changes,end = controls(case)
    pads,o = run(changes,end,verbose=False)
    assert list(o) == list(pads) == list(range(34,end+1))
    print(case,sha256(b''.join(pack('>Hbb', *p) for p in pads.values())).hexdigest())
    if export:
        OUT.mkdir(parents=True,exist_ok=True)
        with (OUT/(case+'.csv')).open('w', newline='') as fh:
            w = csv.writer(fh)
            w.writerow(['sample','buttons','stick_x','stick_y',*FIELDS])
            for n,p in o.items():
                w.writerow([n,*pads[n],*(p[k] for k in FIELDS)])
    if case == 'early':
        assert o[4057]['action'] == 'freefall land'
        return o
    assert o[4059]['floor'] == 982 and o[4059]['action'] == 'freefall'
    assert o[4059]['y'] - o[4059]['floorHeight'] == 18/4096
    assert o[4060]['action'] == 'freefall land' and o[4060]['floor'] == 982
    assert o[4061]['action'] == 'freefall' and 768 in o[4062]['pushes']
    if case == 'east':
        assert o[4085]['pushes'] == [763,769] and o[4085]['y'] < -4984
        return o
    if case == 'delayed':
        assert o[4060]['vx'] == 8.454436302185059 and o[4061]['speed'] == -399.6881103515625
        launch = 4075
    else:
        assert o[4061]['vx'] >= 8.45 and o[4061]['speed'] == -400.0137634277344
        launch = 4077
    for i in range(4062,launch,2):
        assert o[i]['floor']==982 and o[i]['action']=='freefall land'
        assert o[i+1]['action']=='freefall' and o[i+1]['z']==-1828
    assert o[launch+1]['vz']>400.000244140625 and not o[launch+1]['pushes']
    assert o[launch+1]['action']=='freefall'
    for i in (4058,4059,4060,4061,4062,launch,launch+1,launch+15,launch+19,launch+42):
        p=o[i]
        travel=math.hypot(p['x']-o[i-1]['x'], p['z']-o[i-1]['z'])
        print(i,p['action'],p['yaw'],p['cam'],p['pushes'],*(round(p[k],6)
              for k in ('x','y','z','speed','vx','vz','sx','sz')),round(travel,6))
    def nearest(x,z):
        return min((math.hypot(p['x']-x,p['z']-z),n) for n,p in o.items() if n>launch+42)
    d,i=nearest(919,-5600)
    print('T11',d,i,o[i]['action'],'1033 patch',nearest(680.34,-5775.43),flush=True)
    if case in ('near','delayed','compensated'):
        assert abs(d-18.23475853158)<1e-9 and i==launch+130
        assert o[i]['action']=='freefall' and o[i]['speed']==272.94287109375
    if case=='straight':
        assert abs(d-18.34187070433412)<1e-9
    if case=='wide':
        assert o[4078]['vx']>4.295 and o[4092]['speed']==0
    if case=='angled':
        assert o[4077]['yaw']==-32707 and o[4092]['pushes']==[695,780]
    return o


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    p=argparse.ArgumentParser()
    p.add_argument('--export',action='store_true')
    p.add_argument('--case',choices=CASES)
    a=p.parse_args()
    if not a.case:
        reference()
    logs={case:replay(case,a.export) for case in ([a.case] if a.case else CASES)}
    if not a.case:
        for k in ('near','compensated'):
            first=next(n for n in range(4119,4208)
                       if all(all(logs[k][i][f]==logs['delayed'][i-2][f] for f in FIELDS)
                              for i in range(n,END+1)))
            assert first == (4119 if k == 'near' else 4122)
            print(k,'same recorded movement fields as delayed from',first,'through',END)

"""Check existing JP comparison material. Does not start the game.

Use the local archives from the PSS project, including the output of
wall_delay.py --case delayed --export. Frame offsets refer to the original
untrimmed source frames. They are independent of encoding/display speed.
"""
import csv
from hashlib import sha256
from math import hypot
from pathlib import Path
import re
from struct import pack

PSS = Path(__file__).resolve().parents[2]
CAPTURE = PSS.parents[2] / 'build/pss-tyler'
NEW = CAPTURE/'delayed-comparison'
PASS = CAPTURE/'near-film'
OLD = CAPTURE/'joint-film'


def read(path):
    with path.open(newline='') as f:
        return list(csv.DictReader(f))


def controls(row):
    return tuple(int(row[k]) for k in ('buttons','stick_x','stick_y'))


def load(path, end, digest, raw):
    data = {int(row['sample']):row for row in read(path)}
    assert list(data)==list(range(34,end+1))
    samples = [controls(r) for r in data.values()]
    assert all(b & 32768 for b,x,y in samples)
    assert sha256(b''.join(pack('>Hbb',*s) for s in samples)).hexdigest()==digest
    recorded = read(raw)
    assert len(recorded) >= len(samples)
    assert all(int(r['frames'])==1 and controls(r)==p for r,p in zip(recorded,samples))
    return data


def state(row, names):
    action = names[row['action']] if 'yaw' in row else row['action']
    return (action, int(row.get('face_yaw',row.get('yaw'))),
            *(pack('>f',float(row[k])) for k in ('x','y','z','speed')),
            pack('>f',float(row.get('floor_y',row.get('floorHeight')))))


def session(folder, data, names, lo, hi, through=None):
    """Validate shot sequence, controller ticks, stage spawn and seven fields."""
    log = (folder/'play.log').read_text(errors='replace')
    assert 'Rom closed.' in log and 'R4300 emulator finished.' in log
    ids = []
    for line in log.splitlines():
        if line.startswith('TICK '):
            sample = int(line.split()[1])-8
        hit = re.search(r'Captured screenshot for frame (\d+)',line)
        if hit:
            assert int(hit[1])-425==sample
            ids.append(sample)
    assert ids==list(range(lo,hi+1)),folder
    assert {f.name for f in (folder/'shots').glob('*.png')}=={
        f'super_mario_64-{i:03d}.png' for i in range(len(ids))}
    rows=read(folder/'states.csv')
    assert len(rows)>=hi+9
    assert state(rows[41],names)==state(dict(name='idle',action='0c400201',
        face_yaw=-16384,x=5632,y=6144,z=-5631,speed=0,floor_y=6144),names)
    through=hi if through is None else through
    assert through<=hi
    for n in range(34,through+1):
        row=rows[n+8]
        assert int(row['tick'])==n+8
        assert state(row,names)==state(data[n],names),(folder,n)
    print(folder.name, 'captured',lo,hi,'matches through',through)
    def shot(n):
        assert lo <= n <= hi
        return folder/'shots'/f'super_mario_64-{n-lo:03d}.png'
    return shot


def landmarks(a,b):
    assert next(n for n in a if controls(a[n])!=controls(b[n]))==907
    assert [n for n in range(3584,3750) if controls(a[n])!=controls(b[n+491])] == [
        *range(3584,3600),3603]
    for rows,n in [(a,3714),(b,4205)]:
        assert rows[n].get('name',rows[n]['action'])=='freefall'
        assert int(rows[n].get('face_yaw',rows[n].get('yaw')))==-12126
        x,z=map(float,(rows[n]['x'],rows[n]['z']))
        print('Pass',n,'horizontal distance',hypot(x-919,z+5600))
    assert 3584-34==4075-525==3550
    assert 3714-34==4205-525==3680
    assert 3749-34==4240-525==3715


def schedule(name, pairs):
    movie = 'PSS-982-delayed-'+name
    rows = read(NEW/(movie+'.csv'))
    assert len(rows) == len(pairs)
    for i,(r,(left,right,entry,rate)) in enumerate(zip(rows,pairs)):
        assert tuple(map(int,r.values()))==(i,left,right,entry,rate)
    print(name, len(rows), 'frames in the comparison schedule')


def main():
    a=load(PASS/'pass.csv',3795,
        '5a715af77c842d5ec5c5ee7fb0811c8a31e9c0c5af197ad8bbd45a3ac61f3710',
        PASS/'pass-pads.csv')
    b=load(PSS/'build/paired-982/delayed.csv',4240,
        'e43439a20346c38899303b8b54fb3943d32c4e5ae5e38ae5f649c92a0367632a',
        NEW/'seven-pads.csv')
    names={r['name']:r['action'] for r in a.values()}
    assert all(names[r['name']]==r['action'] for r in a.values())
    assert all(state(a[n],names)==state(b[n],names) for n in range(34,907))
    landmarks(a,b)
    for file,n in [(OLD/'actual.csv',3584),(PASS/'pound.csv',3714)]:
        assert all(controls(r)==controls(a[int(r['sample'])]) for r in read(file)
                   if int(r['sample'])<=n)
    old=[
        session(OLD/'start',a,names,-8,991),
        session(OLD/'middle',a,names,985,1984),
        session(OLD/'charge',a,names,1980,2979),
        session(OLD/'end',a,names,2977,3797,3584),
        session(PASS/'pound',a,names,3490,4050,3714),
        session(PASS/'pass',a,names,3680,3795)]
    new=[old[0],
         session(NEW/'rail',b,names,900,1600),
         session(NEW/'loop1',b,names,1600,2570),
         session(NEW/'loop2',b,names,2570,3540),
         session(NEW/'finish',b,names,3540,4240)]
    for sources,joins in [(old,[989,1982,2978,3490,3680]),
                          (new,[900,1600,2570,3540])]:
        for previous,current,n in zip(sources,sources[1:],joins):
            assert previous(n).read_bytes()==current(n).read_bytes(),n
    for n in range(900,907):
        assert old[0](n).read_bytes()==new[1](n).read_bytes()
    assert old[0](907).read_bytes()!=new[1](907).read_bytes()
    full=[(i,i+491,0,1) for i in range(34,3750)]
    highlights=[(i,i,1,1) for i in range(848,1239)]+full[3484-34:]
    for first,last in ((4051,4078),(4195,4210)):
        for n in range(first,last+1):
            highlights += [(n-491,n,0,8)]*8
    assert len(highlights)==1009 and len(full)==3716
    schedule('highlights',highlights)
    schedule('full',full)
    print('All input histories and capture boundaries match.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()

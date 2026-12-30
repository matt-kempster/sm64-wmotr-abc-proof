"""Build the pickup end of the PSS backward search with JP Wafel.

From workspace root use the local Wafel interpreter with -B and --write
to regenerate finish_targets.csv. Default checks it without writing.
These are prepared regression cases with inherited A. No warp entry claim.

Point rows use x0=x1 etc. "next" is a stage of this line, except
that cell rows reference the five downstream witnesses by probe_links.
Probe order is (x0,z0), (x0,z1), (x1,z0), (x1,z1), rounded center.
Cells use inclusive binary32 limits and the recorded landing context of
1601-1541 or 1601-1220 respectively. The 16 center headings are -23216
through -23201 and include the center already counted among five probes.
'pairs' is the original calculator's relative-input region to 1585.
Raw inputs can differ in their realized steering as the camera changes.
The exact rebound count compares X/Y/Z, speed, yaw, floor and vertical
speed to aimboxes_jp.EXPECTED. Only the JP samples check actual pickup.
"""
from pathlib import Path
import csv
from collections import Counter
import io
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import aimboxes_jp as aim
import airlead_jp as prior
import incoming1510 as t11
import pin_launch_jp as pin
from aimboxes_check import f32

Z = 0x2000
GOAL = ('box','child','pickup')
KEYS = ('x','y','z','speed','yaw','floor')
TABLE = HERE / 'finish_targets.csv'
COLUMNS = ('line','evidence','stage','update','floor','action','x0','x1','y0','y1','z0','z1',
           'vx','vz','slide_vx','slide_vz','camera',
           'speed','yaw','stored_yaw','vy','timer','state','bbmaths_inner','next',
           'box','child','pickup','z_offsets_winning','z_offsets_box','pairs',
           'visits982','later_jp_checks','later_jp_exact_rebounds','later_jp_inner','later_jp_pickups',
           'yaw_bin_checks','yaw_bin_pickups','probe_links')

def inner(p):
    # BBMaths's *sufficient* geometric window from docs/box-star.md.
    return int(-6467.7314453125 <= p['x'] <= -6302.2685546875
               and -4424 <= p['y'] < -4370 and 5687.2685546875 <= p['z'] <= 5852.7314453125)

def pads_for(name):
    with (HERE/name).open() as src:
        rows = [tuple(map(int,r)) for r in list(csv.reader(src))[1:]]
    return {i:p for i,*p in rows}

def point(g, p, n, name, stage):
    a = dict(line=name,evidence='JP from prepared start',stage=stage,update=n,
             floor=p['floor'],action=p['action'],speed=p['speed'],yaw=p['yaw'],
             stored_yaw=p['slide'],vy=p['vy'],timer=g.read('gMarioState.actionTimer'),
             state=g.read('gMarioState.actionState'))
    for label,field in [('vx','vel[0]'),('vz','vel[2]'),('slide_vx','slideVelX'),
                        ('slide_vz','slideVelZ'),('camera','area.camera.yaw')]:
        a[label]=g.read('gMarioState.'+field)
    for k in ('x','y','z'):
        a[k+'0'] = a[k+'1'] = p[k]
    if stage=='before Z':
        a['bbmaths_inner']=inner(p)
    return a

def advance(g,s,pad):
    assert not pad[0] & 0x8000
    return aim.frame(g,s,tuple(pad),True)

def events(out,p,n):
    for key in GOAL:
        if key in p['events']:
            out.setdefault(key,n)

def timings(g,s,cp,pads,first,z):
    # Shift just the recorded Z pulse(s), retaining every other input.
    # Extend by eight neutral polls so delayed attacks can also finish.
    wins=[]
    broken=[]
    for offset in range(-8,9):
        g.load_state(cp)
        out={}
        for n in range(first-8,max(pads)+9):
            b,x,y = pads.get(n,aim.CENTER)
            p=advance(g,s,((b & ~Z) | (Z if n-offset in z else 0),x,y))
            if p is None:break
            events(out,p,n)
            if 'pickup' in out:break
        if 'box' in out:broken.append(offset)
        if 'pickup' in out:
            assert set(out)==set(GOAL)
            wins.append(offset)
    assert wins==broken==[0]
    return dict(z_offsets_winning=' '.join(map(str,wins)),z_offsets_box=' '.join(map(str,broken)))

def trace(g,s,pads,name,expected,probe=None):
    assert list(pads)==list(range(min(pads),max(pads)+1))
    z = {i for i,(b,x,y) in pads.items() if b&Z}
    first=min(z)
    stages={-2:'air',-1:'landing',0:'launch',first-1:'before Z'}
    if name.startswith('T11'):
        stages.update({2:'landing 2',3:'launch 2'})
    else:
        stages[40]='rebound'
    out={}
    rows=[]
    for i,pad in pads.items():
        if i==first-8:
            cp=g.save_state()
        p=advance(g,s,pad)
        assert p is not None
        if i in stages:
            row=point(g,p,i,name,stages[i])
            if row['stage'].startswith('launch'):
                assert (p['action'],row['timer'],row['state'])==('butt slide air',0,0)
            if row['stage']=='rebound':
                assert p['floor']==1585 and p['vy']==37.5
            if i==-1 and probe is not None:
                probe[p['floor']]=(g.save_state(),pads,row.copy())
            rows.append(row)
        events(out,p,i)
    assert tuple(out[k] for k in GOAL)==expected
    shifts=timings(g,s,cp,pads,first,z)
    assert rows[-1]['action']=='freefall'
    assert rows[-1]['bbmaths_inner']==int(not name.startswith('T11'))
    print(name,out,rows[-1]['bbmaths_inner'],shifts,flush=True)
    for j,row in enumerate(rows):
        row.update(out)
        row['next'] = rows[j+1]['stage'] if j+1<len(rows) else 'box > child > pickup'
        if row['stage']=='before Z':
            row.update(shifts)
    return rows

def run():
    rows=[]
    g,s=aim.S['start'](aim.OPEN,True)
    root=g.save_state()
    samples={}
    for name in ('1541','1220','near'):
        aim.setup(g,s,root)
        rows+=trace(g,s,pads_for('aimboxes'+name+'.csv'),'1601-'+name,(70,79,182),
                    samples if name!='near' else None)
    with (HERE/'airlead_jp.csv').open() as src:
        records=list(csv.reader(src))[1:]
        assert sorted(int(r[3]) for r in records)==[1599,1602,1606]
        for record in records:
            r=prior.decode(record[:-1])
            prior.start(g,s,root,r)
            nums=iter(map(int,record[-1].split()))
            pads=dict(enumerate(zip(nums,nums,nums),-r[2]-1))
            rows+=trace(g,s,pads,str(r[3])+'-1541',(70,79,182))
    for name,pose in [('pads',pin.shifted(4,-4)),
                       ('close',(2172.88720703125,-1863,-2103.712646484375,305.70245361328125,-24368))]:
        pin.prepare(g,s,root,pose)
        rows+=trace(g,s,pads_for('pin_launch_'+name+'.csv'),'Rory-'+name,(70,79,182))
    rows+=cells(g,s,samples)
    g,s,cp=t11.start(True)
    t11.initial(g,cp,12,-2270.000244140625,-14216,-14216,0)
    pads=[t11.CENTER]*2+[(0,9,60)]+[(0,x,y) for x,y in t11.ref['STICKS']]
    pads+=list(t11.ref['LOW']['TAILS']['delayed'])[59:174]
    rows+=trace(g,s,dict(enumerate(pads,-2)),'T11-1510',(62,71,174))
    return rows

def cells(g,s,samples):
    # A separate experiment supplies positions at -1, in each floor's
    # own observed landing context. This is a suffix test only. No
    # earlier landing path is inferred. Five samples do not certify
    # every continuation from a rectangular region.
    rows=[]
    chains={}
    totals=Counter()
    with (HERE/'aimboxes.csv').open() as src:
        for cell in csv.DictReader(src):
            f=int(cell['floor'])
            cp,pads,row=samples[f]
            assert (row['action'],row['speed'],row['stored_yaw'])==('butt slide',291.264739990234375,32573)
            x0,x1,y,z0,z1=map(float,(cell[k] for k in ('x_min','x_max','feet_y','z_min','z_max')))
            pairs=int(cell['accepted_pairs'])
            assert pairs==(8192*(x1-x0)+1)*(4096*(z1-z0)+1)
            probes=[(x,z) for x in (x0,x1) for z in (z0,z1)]
            probes.append((f32((x0+x1)/2),f32((z0+z1)/2)))
            pickups=rebounds=inside=0
            links=[]
            all_headings=0
            for x,z,heading in [(x,z,row['yaw']) for x,z in probes]+[
                    (*probes[-1],a) for a in range(-23216,-23200) if a!=row['yaw']]:
                g.load_state(cp)
                for k,coord in enumerate((x,y,z)):
                    g.write(f'gMarioState.pos[{k}]',coord)
                    g.write(f'gMarioObject.header.gfx.pos[{k}]',coord)
                g.write('gMarioState.floorHeight',y)
                # At the center also vary facing inside one lookup bin.
                # No change to aligned velocity or the separately stored yaw.
                assert heading//16==row['yaw']//16
                g.write('gMarioState.faceAngle[1]',heading)
                original=heading==row['yaw']
                out={}
                points=[]
                for i in range(183):
                    p=advance(g,s,pads[i])
                    assert p
                    if i==0:
                        assert p['action']=='butt slide air' and p['pushes']==[894,894]
                        assert g.read('gMarioState.actionTimer')==g.read('gMarioState.actionState')==0
                    if i==40:
                        assert p['floor']==1585 and p['vy']==37.5
                        points.append(point(g,p,i,'','rebound'))
                        if original and tuple(p[k] for k in KEYS)==aim.EXPECTED:
                            rebounds+=1
                    if i==65:
                        points.append(point(g,p,i,'','before Z'))
                        assert p['action']=='freefall' and inner(p)
                        if original:
                            inside+=1
                    events(out,p,i)
                if tuple(out.get(k) for k in GOAL)==(70,79,182):
                    if (x,z)==probes[-1]:
                        all_headings+=1
                    signature=tuple(tuple(p.items()) for p in points)
                    if original:
                        pickups+=1
                        if signature not in chains:
                            name='probe-'+str(1+len(chains))
                            chains[signature]=name
                            for p,nxt in zip(points,['before Z','box > child > pickup']):
                                rows.append(dict(p,**out,line=name,next=nxt,
                                                 evidence='JP from supplied landing'))
                        name=chains[signature]
                        links.append(name)
                        totals[name]+=1
                    else:
                        assert chains[signature]==links[-1]
                    continue
                raise AssertionError((x,y,z,heading,out))
            rows.append(dict(row,line='cell-%s-%s-%s'%(f,cell['ix'],cell['iz']),
                             evidence='calculator to 1585 / JP probes from supplied landing',
                             next='see probe_links',x0=x0,x1=x1,y0=y,y1=y,z0=z0,z1=z1,
                             visits982=int(cell['visits982']),pairs=pairs,
                             later_jp_checks=len(probes),later_jp_exact_rebounds=rebounds,
                             later_jp_inner=inside,later_jp_pickups=pickups,
                             yaw_bin_checks=16,yaw_bin_pickups=all_headings,
                             probe_links=' '.join(links)))
    boxes=[r for r in rows if 'pairs' in r]
    assert len(boxes)==15 and sum(r['pairs'] for r in boxes)==495296512
    assert sum(r['later_jp_exact_rebounds'] for r in boxes)==32
    assert sum(r['visits982'] for r in boxes)==855
    rebounds={tuple(r[k] for k in ('x0','y0','z0','speed','yaw'))
              for r in rows if r['stage']=='rebound'}
    assert len(rebounds)==4 and sum(totals.values())==75
    print('supplied landing probes',totals,'centers across facing bin',
          sum(r['yaw_bin_pickups'] for r in boxes))
    return rows

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Diagnostics require Python assertions')
    rows=run()
    buf=io.StringIO()
    writer=csv.DictWriter(buf,fieldnames=COLUMNS,lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    if '--write' in sys.argv:
        TABLE.write_bytes(buf.getvalue().encode())
    else:
        assert TABLE.read_text()==buf.getvalue()
    print(len(rows),'rows checked')

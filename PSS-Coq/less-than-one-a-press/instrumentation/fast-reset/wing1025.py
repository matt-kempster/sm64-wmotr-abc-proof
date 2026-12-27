"""Check how early the turn works after the high approach to 1028, JP."""
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from approach1494 import LATE, line, step, aim, AIR

def grid(movie):
    g,s=line(movie,True)
    for d in LATE['fast'][:34]:
        p=step(g,s,aim(g,d),True)
    print('start',p['floor'],p['action'],p['x'],p['z'])
    assert p['floor']==1028
    root=g.save_state()
    out=Counter()
    best={}
    def offer(key,score):
        if key not in best or score>best[key][0]:
            best[key]=score,(change,d1,d2),n,[p[k] for k in ('x','y','z','speed','floor','vx','vy','vz','floorHeight')],record[:]
    for change in (1,2,3,4,5):
        for d1 in range(-32768,32768,1024):
            for d2 in range(4096,24577,1024):
                g.load_state(root)
                first=None
                height=None
                record=[]
                air=False
                for n in range(559,591):
                    cmd=aim(g,d1 if n<559+change else d2)
                    record.append(cmd[1:])
                    p=step(g,s,cmd,True)
                    if p is None:break
                    if p['action']==AIR:
                        air=True
                        if p['vz']>0 and first is None:
                            first=n
                            height=p['y']-p['floorHeight']
                            offer('early',-n+p['vz']/500)
                        if p['vx']<0 and p['vz']>0:
                            offer('turn',p['vz'])
                            if p['floor']!=1653:offer('clear',p['y']-p['floorHeight'])
                    elif air:
                        out[p['action'],p['floor']]+=1
                        if first:
                            out['turned']+=1
                            offer('time',n-first)
                        break
                    if 'pair' in p['events']:out['pair']+=1
    print('count',out)
    for k,v in best.items():print(k,*v,flush=True)

def verify(movie):
    from controller_transitions import alternatives
    from air_landing import air_sticks
    for key,turn in [('original',None),('clear',10240),('turn',7168)]:
        record=[]
        for held in (True,False):
            g,s=line(movie,held)
            seen=[]
            tags=set()
            for n in range(525,621):
                if held:
                    if n<559 or turn is None:
                        d=LATE['fast'][n-525] if n<=573 else 0
                    else:d=turn if n<563 else (14336 if key=='clear' else 15360) if n<=574 else 0
                    cmd=aim(g,d)
                else:cmd=record[n-525][0]
                if key=='clear' and n in (559,561,562,567,568,570,573,574):
                    st=g.save_state()
                    opts=[seq for _,_,seq in alternatives(cmd)]
                    opts.extend([[(b,x,y)] for b in (0,0x4000) for _,x,y in air_sticks()])
                    ctr=Counter()
                    for seq in opts:
                        g.load_state(st)
                        for i in range(17):
                            if i<len(seq):a=seq[i]
                            else:
                                j=n+i
                                a=aim(g,turn if j<563 else 14336 if j<=574 else 0)
                            t=step(g,s,a,held)
                            assert t and not set(t['events'])&{'pair','box','child','pickup'}
                            if n+i==574:ctr[t['action'],t['floor']]+=1
                    print("menu",held,n,ctr)
                    g.load_state(st)
                q=step(g,s,cmd,held)
                row=cmd,[q[k] for k in ('action','floor','pushes','x','y','z','speed','vx','vy','vz','yaw','floorHeight')]
                if held:record.append(row)
                else:assert record[n-525]==row
                tags.update(set(q['events'])&{'pair','box','child','pickup'})
                if n>=559 and q['action']==AIR and q['vz']>0:seen.append(n)
                if held and n in (561,562,568,573,574):print(key,n,row)
            assert not tags
            print(key,held,seen[:10])

if __name__=='__main__':
    (verify if 'verify' in sys.argv else grid)(Path(sys.argv[1]))

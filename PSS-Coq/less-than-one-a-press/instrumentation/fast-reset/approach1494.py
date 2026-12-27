"""JP approach from the upper shortcut toward the rails beside nim's T11."""
from pathlib import Path
import math, random, sys
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
from airRail1509 import AIR, line, step, tick, aim
from turn1502 import packet

def search(movie,total):
    g,s=line(movie,True)
    cp=g.save_state()
    rng=random.Random(1494903)
    stats=Counter()
    wins={}
    for j in range(total):
        if j<540:
            duration=j//36
            n1=(j//4%9)*2048
            direction=(0,8192,-8192,16384)[j%4]
            plan=[n1]*duration+[0]*(21-duration)+[direction]*16
        else:
            parent=rng.choice(list(wins.values()))
            plan=parent[1][:]
            for _ in range(1+j%3):
                d=rng.choice((16,32,64,128,256,512,1024,2048,4096,8192,16384))*rng.choice((-1,1))
                i=rng.randrange(rng.choice((8,16,26,28,37)))
                for k in range(i,min(len(plan),i+rng.randint(1,8))):plan[k]+=d
        g.load_state(cp)
        pads=[]
        tags=set()
        touched=False
        for n,d in enumerate(plan,525):
            cmd=aim(g,d)
            pads.append(cmd[1:])
            if n<544:
                tick(g,cmd,True)
                continue
            p=step(g,s,cmd,True)
            if not p:break
            x,y,z=p['x'],p['y'],p['z']
            vx,vy,vz=p['vx'],p['vy'],p['vz']
            dist=math.hypot(x-919,z+5600)
            def offer(k,v):
                if k not in wins or v<wins[k][0]:wins[k]=(v,plan,pads[:],n,packet(p))
            if 'pair' in p['events']:
                tags.add('pair')
                offer('pair',dist)
            if 903 in p['pushes']:
                tags.add('903')
                offer('903',dist)
                offer('high903',-y+dist*.3)
                if 1034 in p['pushes'] or 1038 in p['pushes']:
                    tags.add('both')
                    offer('both',dist)
                for ev in g.frame_log():
                    if ev['type']=='FLT_WALL_PUSH' and s.get(g.address(f"sSurfacePool[{ev['surface']}]"))==903:
                        u,v,w=ev['from']
                        offer('raw',math.hypot(u-919,w+5600))
                        offer('raw3d',math.dist((u,v,w),(919,-2309,-5600)))
            if p['action'] not in (AIR,'butt slide'):break
            if p['floor'] in (1023,1032,1033,1028,1029) and (p['action']=='butt slide' or vy>0):
                touched=True
                tags.add(p['floor'])
                offer('rail'+str(p['floor']),dist)
                offer('west'+str(p['floor']),vx)
                offer('speed'+str(p['floor']),-p['speed'])
                offer('aim'+str(p['floor']),vx+0.35*(z+5600))
            if touched and p['action']==AIR:
                tags.add('air')
                offer('lift',dist)
                offer('turn',vx+.06*dist)
                offer('height',-y+dist*.45)
                offer('last',vx+abs(vz)*.7+dist*.08)
            offer('near',dist)
            offer('3d',math.hypot(dist,y+2300))
            if n>=551 and (y<-2800 or z<-5910):break
        stats.update(tags)
        if j in (539,1499,2999) or j%3000==2999:
            print(j,stats,{k:round(x[0],2) for k,x in wins.items()},flush=True)
    print('final',j,stats)
    for k,w in wins.items():print(k,w[0],w[3],w[4],w[1],w[2],flush=True)

# Winning schedules in the original screen.
SEEDS={"903":[6432,14272,14304,13248,-2976,4912,4992,3408,3888,3968,-192,-320,-112,-656,2928,7072,7200,5152,9792,8224,12960,20768,22544,22176,17552,14480,13712,23808,27696,25648,15360,15360,16384,16384,16384,16384,17408],
    "near":[6432,6000,6800,6400,-1504,6112,-1888,-3792,-3424,8848,5184,3520,2448,3552,6800,26864,27152,21120,23440,5504,10240,18064,13248,13072,16800,13200,12384,23024,27184,27696,17664,15872,16880,16880,16880,16512,17536],
    "high903":[6144,6144,6144,6144,6144,6144,6144,6192,6192,6320,6288,6160,6192,6160,16,0,32,0,0,0,-4096,4080,4080,4016,8112,8112,8112,8176,8176,8192,8192,8192,8192,8192,8192,8192,8192],
    "raw":[9024,8576,8480,8464,9296,6928,7440,9632,10272,-32,-288,-304,-4160,-3040,-3168,-4240,-5184,-2128,-1952,-2096,-2224,-2416,-1376,-288,-1280,-17664,-17664,-16576,64,64,16384,16448,16448,64,64,576,560],
    "raw3d":[6144,6144,6144,6144,6080,6080,6080,6128,6192,6320,6288,6160,6160,6160,16,0,64,64,64,64,0,8304,8304,8112,8624,8624,8624,8688,8816,8832,9344,8320,24704,8320,8192,8192,8192],
    "rail1033":[6016,5392,5456,6272,-2912,4832,5856,5824,5328,5136,-528,-384,496,-432,3024,7136,6560,6048,8352,10096,7984,14064,15200,12128,12320,15584,-1056,7296,30064,26480,1824,3056,4064,8192,8192,4624,528],
    "west1033":[3136,1744,2224,1120,-592,5104,-3072,-4416,-3728,26592,16128,9888,8784,4704,6368,25760,21248,15216,18592,14192,14976,18656,14288,14352,17632,15120,10624,11536,14400,14928,4000,3456,16752,1456,1456,1088,1056],
    "speed1033":[6016,5392,5456,6272,-2976,4832,5856,5824,5328,5136,-528,-384,496,-432,3024,7136,6560,6016,8320,10064,7984,15088,16224,13152,13600,16640,0,8352,31120,26512,1856,3056,4064,8192,8192,4112,16],
    "aim1033":[3136,1808,2288,1184,-592,5104,-3072,-4416,-3728,26336,15872,9632,8592,4544,5952,25312,20768,14736,18112,9616,14976,18656,14288,14352,17632,15088,10592,11520,14384,14912,3984,3472,16768,1456,1456,1088,1056]}

def refine(movie,total):
    g,s=line(movie,True)
    cp=g.save_state()
    rng=random.Random(10331494)
    winners={}
    stats=Counter()
    for j in range(total):
        if j<4:plan=SEEDS[('west1033','rail1033','speed1033','aim1033')[j]][:]
        else:
            plan=rng.choice(list(winners.values()))[1][:]
            for _ in range(1+rng.randrange(3)):
                i=rng.randrange(rng.choice((8,20,26,31,32)))
                d=rng.choice((16,32,64,128,256,512,1024,2048,4096,8192,16384))*rng.choice((-1,1))
                for k in range(i,min(len(plan),i+rng.randint(1,9))):plan[k]+=d
        g.load_state(cp)
        pads=[]
        tags=set()
        touch=False
        for n,d in enumerate(plan[:35],525):
            cmd=aim(g,d)
            pads.append(cmd[1:])
            if n<546:
                tick(g,cmd,True)
                continue
            p=step(g,s,cmd,True)
            if not p:break
            x,y,z=p['x'],p['y'],p['z']
            vx,vy,vz=p['vx'],p['vy'],p['vz']
            dist=math.hypot(x-919,z+5600)
            def offer(k,v):
                if k not in winners or v<winners[k][0]:winners[k]=(v,plan,pads[:],n,packet(p))
            if 'pair' in p['events']:tags.add('pair')
            if 903 in p['pushes']:tags.add('903')
            if p['action'] not in (AIR,'butt slide'):break
            if p['floor']==1033 and p['action']=='butt slide':
                touch=True
                tags.add('ground')
                offer('close',dist)
                offer('west',vx)
                offer('north',-vz)
                offer('top',-p['speed'])
                offer('extreme',x)
                offer('lowest',vx+.025*z)
                offer('target',math.hypot(x-719,z+5700))
            if touch and p['action']==AIR:
                tags.add('air')
                offer('fly',vx-vz)
                offer('flyfast',-p['speed'])
                offer('flywest',vx)
                offer('flyclose',dist)
            if p['floor'] in (1028,1029,1032) and p['action']=='butt slide':
                tags.add(p['floor'])
                offer('adjacent',x)
            if y<-2600 or z<-5930:break
        stats.update(tags)
        if j%3000==2999:print(j,stats,{k:round(x[0],5) for k,x in winners.items()},flush=True)
    print('final',j,stats)
    for k,w in winners.items():print(k,w[0],w[3],w[4],w[1],w[2],flush=True)

REFINED={"west":[3040,1584,1920,944,-704,5008,-3040,-4400,-4928,25056,15744,9824,8832,5648,6160,24144,15824,13392,16896,14112,14208,15728,14384,14672,16224,16784,15616,16128,17104,11632,15200,23872,34736,4336,2544,2176,2144],
    "close":[3136,1760,2256,1664,-160,5104,-11408,-12656,-11664,18128,24048,17888,16496,12864,22352,24960,20608,17088,22560,18544,15072,18576,14544,15104,22448,23392,18656,19648,12896,11888,-3648,-4064,17424,1744,1712,1344,1312],
    "flywest":[3088,1696,1952,864,-768,4992,-3168,-4512,-3424,27040,16784,10592,9328,5344,6656,25056,15728,13312,16880,12656,13232,16464,15584,16224,17200,17248,15760,16672,18192,16256,2736,10896,16000,2048,1984,1616,1056],
    "adjacent":[3072,1712,18288,1056,-2880,3648,-4688,-1168,-8688,23296,28624,16144,16544,20912,18064,19024,14928,11392,17216,11072,7552,15312,11136,13632,17392,17232,12736,12976,15936,14224,3296,3872,17168,1744,1744,1088,1056],
    "extreme":[3136,1744,2240,1648,-192,5328,-7232,-8464,-8416,21520,27424,21264,19856,16000,22272,24880,20528,17072,22544,18672,15184,18672,14624,14688,22048,22976,18208,19216,12336,11328,-3696,-4080,17424,1744,1712,1344,1312],
    "top":[2624,1392,1920,816,-960,5504,-2832,-4096,-3328,27248,16800,10432,10288,6144,7616,26208,14656,8176,16992,20592,21504,23888,17472,15488,17424,17952,13648,13920,144,-1424,-576,7072,12752,1584,1456,1088,1056]}

def ride(movie,total):
    g,s=line(movie,True)
    cp=g.save_state()
    rng=random.Random(10281033)
    winners={}
    stats=Counter()
    for j in range(total):
        if j<6:plan=list(REFINED.values())[j][:]+[12288]*14
        else:
            plan=rng.choice(list(winners.values()))[1][:]
            for _ in range(1+rng.randrange(3)):
                i=rng.randrange(rng.choice((8,20,30,36,40,48)))
                d=rng.choice((16,32,64,128,256,512,1024,2048,4096,8192))*rng.choice((-1,1))
                for k in range(i,min(len(plan),i+rng.randint(1,7))):plan[k]+=d
        g.load_state(cp)
        pads=[]
        tags=set()
        last=None
        active=None
        for n,d in enumerate(plan,525):
            cmd=aim(g,d)
            pads.append(cmd[1:])
            if n<548:
                tick(g,cmd,True)
                continue
            p=step(g,s,cmd,True)
            if not p:break
            x,y,z=p['x'],p['y'],p['z']
            vx,vy,vz=p['vx'],p['vy'],p['vz']
            def offer(k,v):
                if k not in winners or v<winners[k][0]:winners[k]=(v,plan,pads[:],n,packet(p))
            if 'pair' in p['events']:tags.add('pair')
            if 903 in p['pushes']:tags.add('903')
            if p['action'] not in (AIR,'butt slide'):break
            if p['action']=='butt slide':
                if p['floor'] in (1033,1032,1028,1029) or (x<400 and y>-2550 and p['floor']<1100):
                    tags.add(p['floor'])
                    offer('rail',x)
                    offer('west',vx)
                    offer('turn',vx-vz)
                    last=p['floor']
                    if last==1033:offer('highspeed',-p['speed'])
                elif x<=1000:break
            if p['action']==AIR and last:
                active=last
                last=None
                if active==1033:
                    offer('launch',vx)
                    offer('launchfast',-p['speed'])
                    offer('launchturn',vx-vz)
                if active==1028:
                    offer('lift',vx)
                    offer('liftturn',vx-vz)
                    offer('liftwest',x)
                tags.add('air')
            if p['action']==AIR and active:
                offer('fly',vx)
                offer('fast',vx-vz)
                offer('box',math.hypot(x+6385,z-5770))
                offer('carry',x-z)
                if vz>0:tags.add('north')
            if y<-2750 or z<-6410:break
        stats.update(tags)
        if j%3000==2999:print(j,stats,{k:round(x[0],5) for k,x in winners.items()},flush=True)
    print('final',j,stats)
    for k,w in winners.items():print(k,w[0],w[3],w[4],w[1],w[2],flush=True)


LATE={"lift":[3216,1776,18320,1008,-2848,3664,-4464,7216,-272,31696,36960,24400,16096,20464,18048,18720,14896,11840,17568,11888,7024,14032,8144,10672,15392,25088,20592,12656,15952,11760,8928,3488,14608,7296,6560,6640,5664],
    "fly":[3072,1696,17760,528,-2656,3904,-12592,-9008,-15952,23456,28592,16320,25488,20912,18064,18304,15600,12848,17136,12080,8800,15568,13488,15920,19328,16736,12176,14016,16848,14928,9568,1680,20032,4864,4480,5232,1168,12416,9792,9792,9728,10240,10240],
    "fast":[3088,2000,18432,1328,-2656,3856,-4736,2032,-7312,26672,31920,18976,20432,23552,17456,18880,15040,15648,20160,14528,9280,14416,10176,12256,16944,16528,12192,19408,21792,18128,18400,11808,15600,9648,5488,12480,6464,11680,13088,10112,1920,12160,12160,11904,11904,11776,11648,11904,11904],
    "box":[3120,1776,18208,1088,-2416,4160,-5488,3424,-8880,25120,30880,20240,21616,24768,18464,19680,14432,15040,20784,15168,9664,15056,11712,13264,17984,17600,12064,19008,21040,17424,17952,12480,16400,18640,15120,9536,9792,14880,15072,13120,8832,17024,17088,17088,12992,12800,11776,12160,12160,12160],
    "launch":[3072,1584,18160,1120,-2784,3744,-12736,-9264,-16720,23424,28688,16224,24752,20896,18016,18016,15152,11552,17248,11520,8080,16032,13664,14896,19072,17056,13152,13424,16640,14960,12224,12560]}

def verify(movie,menus=False):
    from air_landing import air_sticks
    from controller_transitions import alternatives
    paths={'close':REFINED['close'][:35], 'outside':SEEDS['high903'][:26],
           'over':SEEDS['near'][:27], 'long':REFINED['adjacent'][:35]+[16384]*13, **LATE}
    for tag,schedule in paths.items():
        records=[]
        for held in (True,False):
            g,s=line(movie,held)
            events=set()
            state={}
            stats=Counter()
            result=[]
            for n in range(525,625):
                if menus and tag in ('close','launch','lift') and 549<=n<=562:state[n]=g.save_state()
                if held:
                    d=schedule[n-525] if n-525<len(schedule) else 0
                    cmd=aim(g,d)
                else:cmd=records[n-525][0]
                p=step(g,s,cmd,held)
                if not p:break
                row=(cmd,packet(p))
                result.append(row)
                if n-525<len(records):assert records[n-525]==row,(n,tag)
                events.update(set(p['events'])&{'pair','box','child','pickup'})
                events.update(set(p['pushes'])&{903,1034,1037,1038})
                if held and (544<=n<=577 or n%10==0 or n==624):
                    print(tag,n,cmd,packet(p))
                if tag=='close' and n==553:
                    assert p['action']=='butt slide' and p['floor']==1033
                    assert math.hypot(p['x']-919,p['z']+5600)<.03916
                if tag=='outside' and n==548:assert 903 in p['pushes'] and p['floor']==1653
                if tag=='over' and n==551:assert math.hypot(p['x']-919,p['z']+5600)<.096 and p['action']==AIR
                if tag=='long' and n==558:assert p['floor']==1028 and p['action']=='butt slide'
                if p['y']<-4000 and tag=='outside':break
            print('run',tag,held,n,events,flush=True)
            assert not events.intersection({'pair','box','child','pickup'})
            if held:records=result
            else:assert result==records
            for n,st in state.items():
                opts=[seq for _,_,seq in alternatives(records[n-525][0])]
                opts.extend([[(b,x,y)] for b in (0,0x4000) for _,x,y in air_sticks()])
                for plan in opts:
                    g.load_state(st)
                    seen=set()
                    for j in range(15):
                        p=step(g,s,plan[j] if j<len(plan) else records[n+j-525][0],held)
                        if not p:break
                        if not j:stats[p['action']]+=1
                        seen.update(set(p['events'])&{'pair','box','child','pickup'})
                        seen.update(set(p['pushes'])&{903,1034,1037,1038})
                        if p['action']==AIR and p['vz']>0:seen.add('positive_z')
                    stats['tries']+=1
                    stats.update(seen)
            if state:print('menu',tag,held,stats,flush=True)


def finish(movie):
    """Try the same controller suffix that works after the prepared 5057 drop."""
    from controller_starts import _suffix,CENTER
    turns=_suffix('fast-5057')
    for held in (True,False):
        g,s=line(movie,held)
        cp=g.save_state()
        stats=Counter()
        closest=float('inf')
        for tag,schedule,ends,rail in (
                ('close',REFINED['close'],(553,554,555),1033),
                ('launch',LATE['launch'],(552,553,554,555),1033),
                ('fast',LATE['fast'],(560,561),None)):
            for end in ends:
                g.load_state(cp)
                for d in schedule[:end-524]:p=step(g,s,aim(g,d),held)
                assert p['action']=='butt slide' and (p['floor']==rail or rail is None)
                st=g.save_state()
                for first in range(3680,3684):
                    g.load_state(st)
                    seq=turns[first-3585:]
                    seen=set()
                    for i in range(400):
                        p=step(g,s,seq[i] if i<len(seq) else CENTER,held)
                        if not p:break
                        seen.update(set(p['events'])&{'pair','box','child','pickup'})
                        miss=math.hypot(p['x']+6385,p['z']-5770)
                        if miss<closest:closest,winner=miss,(tag,end,first,end+i+1,packet(p))
                    stats['trials']+=1
                    stats.update(seen)
        print('finish',held,stats,closest,winner)

if __name__=='__main__':
    movie=Path(sys.argv[1])
    if 'verify' in sys.argv:verify(movie,'menu' in sys.argv)
    elif 'finish' in sys.argv:finish(movie)
    else:(ride if 'ride' in sys.argv else refine if 'refine' in sys.argv else search)(movie,int(sys.argv[2]))

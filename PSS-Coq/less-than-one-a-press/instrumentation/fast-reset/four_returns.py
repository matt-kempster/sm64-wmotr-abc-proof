"""Connect the 93 measured-rate finish cases to earlier post departures.

Run in the PSS project. All heights are outer bounds, all air controls
include a partial final update, and the original finish rows stay separate.
"""
import csv
from collections import Counter
from pathlib import Path
import sys
import numpy as np
import finish_chain as fc

HERE=Path(__file__).resolve().parent
BUILD=HERE.parents[1]/'build'
PSS=HERE.parents[4]/'build/pss-tyler'
GAIN=.153
LOSS=.229
V=273.629426
UP=-1828.662475
T=108
EPS=.001
KEY=('landing_q','bounce_update','subsequent_moves','floor')
def key(r): return tuple(int(r[f]) for f in KEY)
rows=[r for r in fc.read('finish_chain') if r['measured_rates_4']=='open']
assert len(rows)==93 and len({key(r) for r in rows})==93
assert max(int(r['air_updates_4']) for r in rows)==T
goaly=np.array([max(float(r['launch_y_lo']),float(r['cached_y_lo'])) for r in rows])
goals=np.array([float(r['min_launch_speed_bound']) for r in rows])
assert min(goaly)>-1268.375 and min(goals)>=284.798
assert 250+4*1.966+GAIN*T < min(goals) # Even restoring all updates to a slow landing cannot reach.
assert 273.630+GAIN*T<300
# The one archival condition at high speed is loss >= .229 on each ground tick.
# Air slack includes the tighter speed lemma and no speed supplied on contact.
def archive():
    ans=[]
    for side,path,n in (('L',PSS/'rory890/arch-launches',996),('R',BUILD/'relaunch_jp_right.txt',1106)):
        a=path.read_text().splitlines()
        assert len(a)==n
        for line in a:
            i,sx,sy,x,y,z,v,yaw,f,vy=map(float,line.split())
            assert vy==0 and v<=V and y<=UP and -1839<=y
            ans.append((side,int(i),int(sx),int(sy),x,y,z,v,int(yaw),int(f)))
    assert len([p for p in ans if p[7]>=250])==1826
    assert max(p[7] for p in ans if p[7]<250)<143.043
    assert 143.043+100+GAIN*(T+34)<290
    return ans

def convolution(a,b):
    out=np.full(T+1,-1e8)
    for n in range(len(a)):
        out[n:]=np.maximum(out[n:],a[n]+b[:T+1-n])
    return out

def heights():
    one=fc.cycle_heights()
    H=[np.r_[0.,np.full(T,-1e8)]]
    for i in range(4):
        H.append(convolution(H[-1],np.array([-1e8]+[one[t]/8 for t in range(1,T+1)])))
    # A four-cycle schedule with 109 or more updates is too low by
    # FourReturns.climb, independently of the truncated arrays.
    assert UP+4*752.5-22.5*(T+1)+EPS < min(goaly)
    assert all((np.where(H[4]+UP+EPS>=goaly[k])[0][-1]==int(r['air_updates_4'])) for k,r in enumerate(rows))
    return H

def drop(k):
    return (8*(k//4)*(k//4-1)+4*(k//4)*(k%4) if k<76 else 2736+75*(k-76))/4

# The five bands in FourReturns.target. The last column is the proved
# time bound, sometimes one tick looser than the calculator schedule.
BANDS = [
    (-1268.375, 4, 22, -31430, 109), (-1225.478, 6, 24, -30920, 106),
    (-1225.478, 8, 25, -30922, 106), (-931.843, 6, 29, -33998, 92),
    (-797.403, 4, 30, -30415, 86),
]
INF=1e8

def target(r):
    q,j,m,f=key(r)
    n=m+1
    sections=[tuple(map(int,item.split('..'))) for item in r['flight_yaw_intervals'].split()]
    a=min(v[0] for v in sections)
    b=max(v[1] for v in sections)
    assert all(-40000<=u<=v< -23728 for u,v in sections)
    low=max(float(r['launch_y_lo']),float(r['cached_y_lo']))
    high=min(float(r['launch_y_hi']),float(r['cached_y_hi']))
    assert low<=high and not r['uncached_bounce_quarters']
    i=next(i for i,(_,_,nn,_,_) in enumerate(BANDS) if n<=nn)
    y,jj,nn,hi,t=BANDS[i]
    assert low>=y and j<=jj and b<=hi and int(r['air_updates_4'])<=t
    assert 290-(273.630+.153*(t+jj)+.392*nn-7*(-23728-hi)/4096)>1.422
    d=-23728-b
    floor=max(float(r['min_launch_speed_bound']),290-GAIN*j-.392*n+7*d/4096)
    return i+1,low,high,d,floor

def prefix_max(x,y):
    # Largest y at any x <= query. A lookup with no support yields -INF.
    order=np.argsort(x)
    front=np.r_[-INF,np.maximum.accumulate(y[order])]
    domain=x[order]
    return lambda a: front[np.searchsorted(domain,a,side='right')]

class Ground:
    def __init__(self):
        (self.f,self.flat,self.x,self.X,self.y,self.Y,self.z,self.Z,self.u,self.U,
         self.w,self.W,self.a,self.A,self.c,self.C)=np.loadtxt(BUILD/'arch4mesh.csv',delimiter=',',skiprows=1).T
        self.f=self.f.astype(int)
        # The same source tile supplies height, both horizontal coordinates
        # and the possible next positions. Floor order and headroom relaxed.
        self.keep=self.a<=self.A
        # Spatial index only. Run the full intersection test on every
        # candidate tile, including intervals crossing a bin boundary.
        def cells(x,X,z,Z):
            for a in range(int(x//512),int(X//512)+1):
                for b in range(int(z//512),int(Z//512)+1):
                    yield a,b
        bycell={}
        for i,box in enumerate(zip(self.x,self.X,self.z,self.Z)):
            for c in cells(*box):
                bycell.setdefault(c,[]).append(i)
        dest=[]
        for u,U,w,W,y,Y in zip(self.u,self.U,self.w,self.W,self.y,self.Y):
            ix=np.unique([j for c in cells(u,U,w,W) for j in bycell.get(c,())])
            dest.append(ix[(self.x[ix]<=U)&(self.X[ix]>=u)&(self.z[ix]<=W)&
                           (self.Z[ix]>=w)&(self.y[ix]<=Y+80)&(self.Y[ix]>=y-100-EPS)])
        assert all(len(d) for d in dest)
        sizes=np.array(list(map(len,dest)))
        self.off=sizes.cumsum()-sizes
        self.dst=np.concatenate(dest)
        src=np.repeat(np.arange(len(sizes)),sizes)
        self.src=src[np.argsort(self.dst)]
        freq=np.bincount(self.dst)
        self.back=freq.cumsum()-freq
        assert (freq>0).all()
        # Allow 0..3 supported movements. The departure consumes the
        # following quarter, with the height of its last support.
        self.earliest=self.y.copy()
        for q in range(1,4):
            self.earliest=np.maximum(self.y-80*q,np.minimum.reduceat(
                self.earliest[self.src],self.back))
        self.top=self.end(np.where(self.keep,self.Y,-INF))
        self.forward=prefix_max(self.y,self.top)
        self.backward=prefix_max(-self.top,-self.y)
        print(len(self.f),'tiles on',len(np.unique(self.f)),'faces,',len(src),'quarter edges')

    def end(self,limit):
        for q in range(1,4):
            limit=np.minimum(self.Y+80*q,np.maximum.reduceat(limit[self.dst],self.off))
        return limit

    def terminal(self,r,low,high):
        # Intersect final takeoff X/Z with resetentry, at the SAME last
        # support as takeoff Y. Use the source support before movement.
        u,U,w,W=[float(r['cached_'+a]) for a in ('x_lo','x_hi','z_lo','z_hi')]
        mask=((self.a<=U)&(self.A>=u)&(self.c<=W)&(self.C>=w)&
              (self.y<=high)&(self.Y>=low))
        top=self.end(np.where(mask,np.minimum(self.Y,high),-INF))
        return mask,top,(u,U,w,W)

def air_limit(g):
    # All first bounces are on sufficiently flat ordinary floors. Include
    # the direct case on ANY support. One unit covers all vertical rounding
    # in either direction along k+m<=2048 quarters.
    flat=g.flat>0
    prior=prefix_max(g.y[flat],g.Y[flat])
    j=np.arange(1,T+1)
    loss=np.array([drop(4*i-3) for i in j])
    arc=np.full((T,T+1),-INF)
    for i in j:
        lift=0
        for m in range(1,4*(T-i)+1):
            lift+=max(-150,min(75,4*i)-8*((m-1)//4))/8
            d=i+(m+3)//4
            arc[i-1,d]=max(arc[i-1,d],lift)
    def limit(y):
        # For a fixed j, the earliest quarter maximizes reachable height.
        ceil=y+81-loss
        b=np.minimum(ceil,prior(ceil))
        direct=np.r_[-INF,ceil]
        return np.maximum(direct,(b[:,None]+81+arc).max(axis=0))
    from functools import lru_cache
    next_flat=prefix_max(-g.Y[flat],-g.y[flat])
    @lru_cache(None)
    def inverse(y):
        b=y-81-arc
        prior_y=np.maximum(b,-next_flat(-b))+loss[:,None]-81
        return np.minimum(np.r_[INF,y-81+loss],prior_y.min(axis=0))
    return limit,inverse

def earlier_flights(g,H,caps=None):
    # Partial (landing) quarter counted. Replace three of the original
    # +80 ground allowances with actual support adjacencies.
    air=H[1]-240
    takeoff=[H[0]+UP]
    hit=[None]
    limit,g.inverse=air_limit(g)
    for i in range(1,5):
        h=np.full(T+1,-INF)
        for a,y in enumerate(takeoff[-1]):
            if y< -8192: continue
            h[a:]=np.maximum(h[a:],np.minimum(limit(y),y+air)[:T+1-a])
        if i==1 and caps is not None:
            h=np.minimum(h,caps)
        hit.append(h)
        takeoff.append(np.minimum(h+240,g.forward(h)))
    return air,hit,takeoff

def suffix(g,air,low,top):
    # min takeoff height with r controls STILL to spend. A lower required
    # Y is always more permissive. Never assume the highest tile provides
    # a particular horizontal flight or that a missed floor is absent.
    out=[None]*5
    land=[None]*5
    out[4]=np.r_[low,np.full(T,INF)]
    for i in range(4,0,-1):
        reach=prefix_max(-top,-g.y) if i==4 else g.backward
        land[i]=np.maximum(out[i]-240,-reach(-out[i]))
        before=-convolution(-land[i],air)
        flat=np.full(T+1,INF)
        for a,y in enumerate(land[i]):
            if y>8192: continue
            flat[a:]=np.minimum(flat[a:],g.inverse(y)[:T+1-a])
        out[i-1]=np.maximum(before,flat)
    return land,out

def tile_box(g,mask,lo,hi,launch,rect):
    x,X,z,Z=(g.a,g.A,g.c,g.C) if launch else (g.x,g.X,g.z,g.Z)
    a,b,c,d=rect
    bounds=(max(a,x[mask].min()),min(b,X[mask].max()),
            max(lo,g.y[mask].min()),min(hi,g.Y[mask].max()),
            max(c,z[mask].min()),min(d,Z[mask].max()))
    assert all(u<=v for u,v in zip(bounds[::2],bounds[1::2]))
    return [*bounds,len(np.unique(g.f[mask])),int(mask.sum())]


def stage_boxes(k,g,air,hit,takeoff):
    r=rows[k]
    band,low,high,d,need=target(r)
    last,top,rect=g.terminal(r,low,high)
    land,out=suffix(g,air,low,top)
    times=np.arange(T+1)
    # Keep both clocks until the intersection. Project to human-readable
    # hulls only AFTER comparing speeds for the same elapsed and future t.
    total=times[(out[0]<=UP+EPS)&(times<=int(r['air_updates_4']))]
    prefix=[*key(r),band,r['flight_yaw_intervals'],d,low,high,int(r['air_updates_4'])]
    if not len(total):
        assert not last.any()
        return [],prefix+['',need,'','','','','no last support']
    pairs=[]
    for i in range(1,5):
        f,b=np.nonzero((hit[i][:,None]+EPS>=land[i])&
                      (takeoff[i][:,None]+EPS>=out[i])&
                      np.isin(times[:,None]+times,total))
        assert len(f)
        pairs.append((f,b))
        total=np.intersect1d(total,f+b)
    assert len(total)
    t=int(total[-1])
    stages=[]
    for i,(f,b) in enumerate(pairs,1):
        retain=np.isin(f+b,total)
        f,b=f[retain],b[retain]
        # Incoming envelope vs required suffix. Takeoff speed = landing
        # speed minus at least LOSS in the original fast calibration.
        # Compute both gaps before the independent projections below.
        ceiling=V+GAIN*f-LOSS*i
        required=need-GAIN*b+LOSS*(4-i)
        gap=(required-ceiling).min()
        zero=(need-GAIN*b-(V+GAIN*f)).min()
        assert gap>0 and zero>1.422 and abs(gap-zero-4*LOSS)<1e-8
        la,lb=land[i][b].min()-EPS,hit[i][f].max()+EPS
        oa,ob=out[i][b].min()-EPS,takeoff[i][f].max()+EPS
        if i==4:
            oa,ob=max(oa,low),min(ob,high)
        assert la<=lb and oa<=ob
        mask=((g.y<=lb)&(g.Y>=la)&((top if i==4 else g.top)>=oa))
        end=g.keep&(g.y<=ob)&(g.Y>=oa)&(g.earliest<=lb)
        if i==4:
            end &= last
        assert mask.any() and end.any()
        anyrect=(-INF,INF,-INF,INF)
        for launch in (False,True):
            shift=0 if launch else LOSS
            part=tile_box(g,end if launch else mask,oa if launch else la,
                          ob if launch else lb,launch,rect if launch and i==4 else anyrect)
            yaw=[-32768,32767]
            if launch and i==4:
                yaw=[int(r['cached_launch_yaw_'+v]) for v in ('lo','hi')]
            stages.append([*key(r),i,'takeoff' if launch else 'landing',*part,*yaw,
                           f.min(),f.max(),b.min(),b.max(),len(f),
                           ceiling.max()+shift,required.min()+shift,gap,zero,int(np.count_nonzero(ceiling>=required))])
    limits=prefix+[t,need,V+GAIN*t-4*LOSS,V+GAIN*t,zero+4*LOSS,zero,'speed short']
    return stages,limits

def output(name,header,records):
    import io
    buf=io.StringIO()
    writer=csv.writer(buf,lineterminator='\n')
    writer.writerow(header.split())
    for row in records:
        assert len(row)==len(header.split())
        writer.writerow([float(x) if isinstance(x,(float,np.floating)) else x for x in row])
    path=HERE/(name+'.csv')
    if '--write' in sys.argv:
        path.write_bytes(buf.getvalue().encode())
    else:
        assert path.read_text()==buf.getvalue(),name

def launch_screen(g):
    # Keep archived starts grouped only AFTER their first body correction.
    # Rows enclose all steering up to the first contact. Intersect X,Y,Z on
    # the same tile before granting a free onward landing from a rebound.
    a=np.loadtxt(BUILD/'arch4air.csv',delimiter=',',skiprows=1)
    starts={int(k):int(n) for k,n in a[:,:2]}
    assert sum(starts.values())==1826
    assert all(set(a[a[:,0]==k,2])==set(range(1,25)) for k in starts)
    assert sum(starts[k] for k in starts if min(a[a[:,0]==k,4])>0)==1106
    # Any later first contact is too low even with maximum lift and two snaps.
    peak=sum(max(0,37.5-4*n) for n in range(11))
    late=UP-drop(4*25-3)+162+peak
    assert peak==195 and late< -2549
    caps=np.full(T+1,-INF)
    direct=after=late
    right=late
    seen=set()
    for j in range(1,25):
        p=a[a[:,2]==j]
        # No relevant first contact below -2775 even with 195+81 more height.
        ok=(g.y<=p[:,9].max()+80)&(g.Y>=max(-2775,p[:,8].min()))
        for f in np.unique(g.f[ok]):
            active=ok&(g.f==f)
            near=p[(p[:,7]>=g.x[active].min())&(p[:,6]<=g.X[active].max())&
                   (p[:,11]>=g.z[active].min())&(p[:,10]<=g.Z[active].max())]
            if not len(near): continue
            x,X,y,Y,z,Z=near[:,6:].T
            src,dst=np.nonzero((x[:,None]<=g.X[active])&(X[:,None]>=g.x[active])&
                               (z[:,None]<=g.Z[active])&(Z[:,None]>=g.z[active])&
                               (y[:,None]<=g.Y[active])&(Y[:,None]+80>=g.y[active]))
            if not len(src): continue
            height=np.minimum(Y[src]+80,g.Y[active][dst])
            direct=max(direct,height.max())
            caps[j]=max(caps[j],height.max())
            if g.flat[active][0]:
                h=height.max()+81
                for m in range(1,4*(T-j)+1):
                    h+=max(-150,min(75,4*j)-8*((m-1)//4))/8
                    d=j+(m+3)//4
                    caps[d]=max(caps[d],h)
                height=height+81+peak
                after=max(after,height.max())
            # Groups from the right post have a positive initial heading.
            east=near[src,4]>0
            if east.any(): right=max(right,height[east].max())
            seen.add(j)
    # Anything filtered out below -2775 has a post-bounce ceiling
    # of -2499. This matters for the reported right-post bound.
    right=max(right,-2775+81+peak)
    assert min(seen)==18 and right< -2496
    assert max(direct,after)<=-2169.99
    print('First landing upper bounds (direct, after bounce, right post)',direct,after,right)
    return max(direct,after),right,caps

def wall_screen():
    # Each body / ground query must preserve each intermediate bound in
    # the final movement. Project onto Z over the full X and Y ranges.
    with (BUILD/'arch4bridge.csv').open() as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==10
    tested={(int(r['offset']),int(r['radius']),int(r['upper_input_z'])) for r in rows}
    assert tested=={(y,r,563+64*i) for y,r in [(30,24),(60,50)] for i in range(5)}
    assert all(float(r['upper_output_z'])<=float(r['upper_input_z']) and
               int(r['positive_above_563'])==0 for r in rows)

def classify(r,stages,left,right):
    if not stages: return 'no last support'
    first=stages[0][8]
    # Later first contacts and contacts below the -2775 cutoff cannot help.
    assert first>right and first> -2496
    if first>left: return 'first landing too low'
    q,j,m,f=key(r)
    assert q<=3 and j==1 and m==20 and f in (1241,1242,1247)
    assert r['flight_yaw_intervals']=='-34501..-31430'
    return 'last ground step too short'

def bridge(landing,release):
    # FourBridge.v. These are the fresh takeoffs, before changing the
    # action or spending the first air control. All nine require the same
    # yaw range and 22 controls to the end, including the landing.
    assert landing[4:6]==[4,'landing'] and release[4:6]==[4,'takeoff']
    assert -1460<=landing[8]<=landing[9]<=-1365
    assert landing[11]<=563
    assert -35014<=release[14]<=release[15]<=-30917
    assert release[10]>=851.15234375
    assert 563+4*64<release[10]

def solve():
    H=heights()
    archive()
    g=Ground()
    air,hit,takeoff=earlier_flights(g,H)
    cuboids=[]
    summary=[]
    left,right,caps=launch_screen(g)
    constrained=earlier_flights(g,H,caps)
    tight=[]
    wall_screen()
    for k in range(len(rows)):
        stages,data=stage_boxes(k,g,air,hit,takeoff)
        cuboids.extend(stages)
        label=classify(rows[k],stages,left,right)
        supplement=['','','']
        if label=='last ground step too short':
            subset,record=stage_boxes(k,g,*constrained)
            bridge(subset[-2],subset[-1])
            assert record[15]>8.449
            supplement=[record[10],record[12],record[15]]
            tight.extend(subset)
        summary.append(data+[label]+supplement)
    retained=[v for v in summary if v[16]=='speed short']
    assert len(cuboids)==8*len(retained) and len(summary)==93
    classes=Counter(v[17] for v in summary)
    print(classes)
    assert classes==Counter({'first landing too low':82,'last ground step too short':9,'no last support':2})
    print('No last support', [v[:4] for v in summary if not v[10]])
    assert [sum(r[4]==i for r in summary) for i in range(1,6)]==[39,22,7,15,10]
    print('Groups',len(summary),'cuboids',len(cuboids),'same-clock speed joins',sum(v[-1] for v in cuboids))
    print('Tighter times',sum(a[9]!=a[10] for a in retained),'closest',min(retained,key=lambda r:r[15]))
    archived=[float(r['highest_y']) for r in fc.read('finish_charge') if r['archive']=='reset']
    first=min(v[8] for v in cuboids if v[4]==1 and v[5]=='takeoff')
    print('First exit Y at least',first,'highest observed reset',max(archived))
    assert max(archived)<first
    assert min(v[15] for v in retained)>4.177
    assert len(tight)==72
    output('four_returns',' '.join(KEY)+' band rebound_yaw turn_min launch_y_lo launch_y_hi '
           'air_updates_original air_updates_mesh launch_speed_min measured_max lossless_max '
           'measured_gap net_gain_needed outcome fast_arch_geometry post_updates post_measured_max post_net_gain_needed',summary)
    header=(' '.join(KEY)+' reset phase x_lo x_hi y_lo y_hi z_lo z_hi '
           'support_faces support_tiles yaw_lo yaw_hi elapsed_lo elapsed_hi remaining_lo remaining_hi '
           'time_pairs forward_max backward_min measured_gap_same_time lossless_gap_same_time '
           'measured_speed_joins')
    output('four_cuboids',header,cuboids)
    output('four_arch',header,tight)

def portable():
    """Audit the projections without the local mesh and controller archives."""
    data=fc.read('four_returns')
    cubes=fc.read('four_cuboids')
    assert len(data)==93 and len(cubes)==728
    assert list(map(key,data))==list(map(key,rows))
    heights()
    assert len({(key(v),v['reset'],v['phase']) for v in cubes})==len(cubes)
    assert set(map(key,cubes))=={key(v) for v in data if v['outcome']=='speed short'}
    for r,v in zip(rows,data):
        i,low,high,d,need=target(r)
        assert [float(v[c]) for c in ('band','launch_y_lo','launch_y_hi','turn_min',
                                     'launch_speed_min')]==[i,low,high,d,need]
        boxes=[c for c in cubes if key(c)==key(v)]
        if not boxes:
            assert v['outcome']=='no last support' and key(v) in [(1,2,21,1256),(2,2,21,1256)]
            continue
        t=int(v['air_updates_mesh'])
        assert t<int(r['air_updates_4']) and len(boxes)==8
        short=need-V-GAIN*t
        assert short>4.177 and abs(float(v['net_gain_needed'])-short)<1e-8
        for c in boxes:
            assert int(c['time_pairs'])>0 and int(c['measured_speed_joins'])==0
            assert abs(float(c['lossless_gap_same_time'])-short)<1e-8
            assert abs(float(c['measured_gap_same_time'])-short-4*LOSS)<1e-8
            for axis in ('x','y','z','yaw','elapsed','remaining'):
                assert float(c[axis+'_lo'])<=float(c[axis+'_hi'])
    post=fc.read('four_arch')
    groups={key(r) for r in data if r['post_updates']}
    assert groups=={(q,1,20,f) for q in (1,2,3) for f in (1241,1242,1247)}
    assert len(post)==72 and all(key(c) in groups for c in post)
    for v in data:
        if key(v) in groups:
            t=int(v['post_updates'])
            assert t=={1241:82,1242:83,1247:80}[int(v['floor'])]
            assert float(v['post_net_gain_needed'])>8.449
            boxes=[c for c in post if key(c)==key(v)]
            assert len(boxes)==8
            assert float(boxes[-2]['z_hi'])<=563 and float(boxes[-1]['z_lo'])>=851.15234375
            expected=float(v['launch_speed_min'])-V-t*GAIN
            assert abs(expected-float(v['post_net_gain_needed']))<1e-8
            assert all(abs(expected-float(c['lossless_gap_same_time']))<1e-8
                       for c in post if key(c)==key(v))
    print('93 cases, 728 boxes, 72 refined boxes, 0 same-time speed intersections (table check)')

if __name__=='__main__':
    if '--portable' in sys.argv:
        portable()
    else:
        solve()

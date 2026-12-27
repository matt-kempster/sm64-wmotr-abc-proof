"""Check first airborne update after the right-post charge in JP."""
import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
from right_release import hold,rightpad,tick,check_a,B,air_sticks,aim,branch,show,AIR,CENTER,alternatives
from controller_observe import observe

def pushes(g,s,q):
    # Position at the start of movement, after geometry inputs. The
    # movement log has world-space contact displacements. Exclude them
    # from net motion before subtracting the four velocity quarters.
    seq=[]
    dx=dz=0
    i=0
    for ev in g.frame_log():
        if ev["type"]=="FLT_BEGIN_MOVEMENT_STEP":
            i=ev["stepNum"]
        if ev["type"]=="FLT_WALL_PUSH":
            wall=s[g.address("sSurfacePool["+str(ev["surface"])+"]")]
            seq.append((i,wall))
            dx+=ev["to"][0]-ev["from"][0]
            dz+=ev["to"][2]-ev["from"][2]
    assert i==4
    return tuple(seq),q["x"]-dx-q["vx"],q["z"]-dz-q["vz"],dx,dz

def check(movie,held,fast,early):
    start,last=(997,1108) if early else ((2103,2103) if fast else (2112,2112))
    sticks=[(B,x,y) for _,x,y in air_sticks()] if early else [
        (B,x,y) for x in range(-128,128) for y in range(-128,128)]
    g,s=hold(movie,held,start,fast=fast)
    choices=Counter()
    actions=Counter()
    extreme={}
    walls=Counter()
    trial=Counter()
    def add(name,v,item):
        if name not in extreme or v<extreme[name][0]:
            extreme[name]=(v,item)
    for n in range(start,last+1):
        cp=g.save_state()
        seen=set()
        for pad in sticks:
            g.load_state(cp)
            tick(g,pad,held)
            check_a(g,held)
            if g.read("gMarioState.action")!=AIR:continue
            p=observe(g,s)
            key=tuple(p[k] for k in ("x","y","z","speed","yaw","cam","vx","vy","vz"))
            trial["air"]+=1
            if key in seen:continue
            seen.add(key)
            trial["distinct"]+=1
            launch=g.save_state()
            for off in (range(-16384,16385,2048) if early else (-16384,0,16384)):
                g.load_state(launch)
                cmd=aim(g,off)
                q=branch(g,s,cmd,held)
                seq,x,z,dx,dz=pushes(g,s,q)
                if not early:
                    assert 259<=p["speed"]<=274 and 24000<=p["yaw"]<=25100
                    assert x>=2298 and z<=-1617 and dx>=0 and abs(dz)<.001
                    assert all(i==1 and wall in (1675,1676) for i,wall in seq)
                else:
                    assert 130.5<=p["speed"]<=144 and 24000<=p["yaw"]<=24571
                    assert x>=2275.99 and dx>=0
                item=(n,pad,cmd,show(p),show(q),seq,x,z,dx,dz)
                trial["next"]+=1
                actions[q["action"]]+=1
                walls[seq]+=1
                choices[(q["action"],tuple(sorted(set(q["pushes"]))))]+=1
                for name,v in (("Z change",z-p["z"]),("X",x),("Xmax",-x),("Zmax",-z),("Z",z),
                               ("initial",p["x"]),("preShift",x-p["x"]),
                               ("motion",dx),("motion max",-dx),("z motion",dz),("x after",q["x"]),("vx",q["vx"]),
                               ("next speed",q["speed"]),("fastest",-q["speed"])):
                    add(name,v,item)
                if q["action"]=="butt slide air":
                    add("surviving shift",q["x"]-q["vx"]-p["x"],item)
                    add("surviving X",q["x"],item)
                    add("surviving vmax",-q["speed"],item)
        g.load_state(cp)
        tick(g,rightpad(n,fast),held)
        check_a(g,held)
    print("post",held,start,trial,actions,flush=True)
    print("pushes",choices,flush=True)
    print("orders",len(walls),walls.most_common(8),flush=True)
    for name,pair in extreme.items():
        print("best",name,*pair)
    return trial,actions,choices,walls,extreme

def overlap(movie,held):
    # A rare eight-push trace on the longer walk. Test an immediate
    # action change and a change one poll after the contact.
    g,s=hold(movie,held,1031)
    p=branch(g,s,(B,23,118),held)
    assert p["action"]=="butt slide air"
    options=[seq for _,_,seq in alternatives(CENTER)]
    options.extend([[(b,x,y)] for b in (0,B) for _,x,y in air_sticks()])
    rows=[]
    for offset in (0,1):
        if offset:
            p=branch(g,s,(0,70,102),held)
            seq,x,z,dx,dz=pushes(g,s,p)
            print("overlap",held,show(p),seq,x,z,dx,dz)
            assert len(seq)==8 and dx==dz==0
        cp=g.save_state()
        stats=Counter()
        for buttons in options:
            g.load_state(cp)
            tags=set()
            for i in range(48):
                cmd=buttons[i] if i<len(buttons) else aim(g,16384)
                q=branch(g,s,cmd,held)
                if not q:break
                if not i:stats["first "+q["action"]]+=1
                tags.update(set(q["events"])&{"pair","box","child","pickup"})
                if q["y"] < -4500:break
                if q["speed"]>=118 and q["vx"]<0:tags.add("turn")
                if q["speed"]>=118 and q["x"]<2276:tags.add("return")
                if q["floor"]==1584 and q["z"]<-2810 and q["y"]>-2500:tags.add("road")
            stats.update(tags)
        g.load_state(cp)
        print("menu",held,offset,len(options),stats,flush=True)
        rows.append(stats)
    return rows

if __name__=="__main__":
    if "overlap" in sys.argv:
        a=overlap(Path(sys.argv[1]),True)
        b=overlap(Path(sys.argv[1]),False)
        assert a==b
        sys.exit(0)
    args=Path(sys.argv[1]),"fast" in sys.argv,"early" in sys.argv
    first=check(args[0],True,*args[1:])
    if "both" in sys.argv:
        assert first==check(args[0],False,*args[1:])

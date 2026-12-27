"""High-road landing and butt-slide screen after floor 982. Controller replays in JP."""
from pathlib import Path
from collections import Counter
import argparse
import json
import math
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = Path("build/pss-tyler")
OUT = ROOT/"highLipLand"
OUT.mkdir(exist_ok=True)
sys.path.insert(0,str(HERE))

def screen():
    subprocess.run(["node","-e",r"""
const docs="./reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/docs/";
const {files,parse}=require(docs+"screen3668.cjs");
const base="./build/pss-tyler/", out=base+"highLipLand/";
const m=require(base+"bidirectional/expanded/model.json"), fs=require("node:fs");
const step=require(docs+"wall-ground.js")(m.mesh,m.rows,m.sines);
const set=new Map(), stats={rows:0,moves:0,drops:0};
for(const file of files){
 const lines=fs.readFileSync(base+file,"utf8").trim().split(/\r?\n/);
 for(const line of lines){
   const {p,a,sample,off}=parse(file,line);
   let wall=0,prev=0;
   stats.rows++;
   for(let t=sample+1;t<=sample+160&&Math.abs(p.speed)>=250;t++){
     const old=p.floor,w=step(p,null);
     stats.moves++;
     if(w>0){prev=wall;wall=w;}
     if(w>=0)continue;
     if(w===-1&&p.y>=-3300){
       stats.drops++;
       const key=JSON.stringify(p);
       if(!set.has(key))set.set(key,{file,seed:a.slice(0,off),sample:t,start:p,old,wall,prev});
     }
     break;
   }
 }
}
const drops=Array.from(set.values());
fs.writeFileSync(out+"screen.json",JSON.stringify({stats,drops}));
fs.writeFileSync(out+"sources",drops.map(({start:p,sample:t,old,wall,prev},i)=>
 [0,i,0,t,p.x,p.y,p.z,p.speed,p.yaw,p.floor,old,wall,prev,0,0,0].join(" ")).join("\n")+"\n");
console.log(stats,drops.length);
"""],check=True)


def quarters():
    subprocess.run(["node","-e",r"""
const docs="./reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/docs/";
const {parse}=require(docs+"screen3668.cjs");
const base="./build/pss-tyler/", out=base+"highLipLand/";
const m=require(base+"bidirectional/expanded/model.json"), fs=require("node:fs");
const step=require(docs+"wall-ground.js")(m.mesh,m.rows,m.sines);
const todo=new Map(), counts={};
for(const d of require(out+"screen.json").drops)if(Math.abs(d.start.speed)>=306){
 if(!todo.has(d.file))todo.set(d.file,new Map());
 todo.get(d.file).set(d.seed.join(" "),d);
}
for(const [file,rows] of todo){
 for(const line of fs.readFileSync(base+file,"utf8").trim().split(/\r?\n/)){
   const {p,a,sample,off}=parse(file,line), key=a.slice(0,off).join(" ");
   if(!rows.has(key))continue;
   const d=rows.get(key);
   rows.delete(key);
   for(let t=sample+1;t<d.sample;t++)step(p,null);
   let last=0;
   step(p,null,e=>{if(e.kind==="floor"&&!e.drop)last=e.floor;});
   if(JSON.stringify(p)!==JSON.stringify(d.start))throw Error(key);
   const pair=d.old+"->"+last;
   counts[pair]=(counts[pair]||0)+1;
 }
 if(rows.size)throw Error(file);
}
console.log(counts);
"""],check=True)


def fast_cases(broad):
    supported = ("angled-downhill/gen.starts", "angled-downhill/all.starts",
                 "access1181/fresh", "join1041/fresh", "walk1205/aim",
                 "walk1205/other", "side1026/walk")
    for f in (1456,1481,1483):
        indices = [i for i,d in enumerate(broad) if d["old"]==f
                   and abs(d["start"]["speed"])>=306 and d["file"] in supported]
        for key in ("x","y","z","speed","yaw"):
            for extreme in (min,max):
                yield extreme(indices,key=lambda i:broad[i]["start"][key])


def jp(movie,fast=False):
    import runpy
    import bidirectional_forward as fw
    from late1509 import schedule
    from controller_starts import CENTER, B, Z, MOVE, _driver
    aim = runpy.run_path(str(HERE/"land-drop1191.py"))["aim"]
    broad = json.loads((OUT/"screen.json").read_bytes())["drops"]
    near = json.loads((ROOT/"late1509/drops.json").read_bytes())
    angles = {}
    for row in (OUT/"hits4").read_text().splitlines():
        _, i, _, t, a, b = map(int,row.split()[:6])
        assert broad[i]["sample"]==t
        angles.setdefault(i,set()).add((a,b))
    cases = [(f"b{i}",broad[i],sorted(v)) for i,v in sorted(angles.items())]
    menu = [(-1,-1), ("dive",-1),("pound",-1)] + [(a,a) for a in range(0,65536,8192)]
    cases += [(f"n{i}",drop,menu) for i,drop in enumerate(near)]
    if fast:
        menu = [(-1,-1), ("dive",-1),("pound",-1)] + [(a,a) for a in range(0,65536,4096)]
        cases = [(str(broad[i]["old"])+"/"+str(i),broad[i],menu)
                 for i in sorted(set(fast_cases(broad)))]
    for held in (True,False):
        g,s = fw.opening(movie,held,"982")
        root = g.save_state()
        stats, best = Counter(), {}
        def log(key,score,payload):
            if key not in best or score > best[key][0]:
                best[key] = (score,payload)
        for tag,drop,opts in cases:
            group=tag.split("/")[0] if fast else tag[0]
            g.load_state(root)
            t=drop["sample"]
            if drop["file"]=="side1026/walk":
                cam,x,y,u,v=map(int,drop["seed"][2:7])
                pads=_driver()["S"]["paths"]()["fast44"][:40]+[(0,x,y),(8,u,v),MOVE]
                if cam:
                    pads[cam-3585]=(2,*pads[cam-3585][1:])
            else:
                pads=list(schedule(drop))
            pads += [CENTER]*(t-3584-len(pads))
            p=list(fw.run_suffix(g,s,held,3585,pads))[-1]
            assert (p["sample"]==t and p["action"]=="freefall" and
                    all(p[k]==v for k,v in drop["start"].items())), (drop,p)
            stats[group+" verified"]+=1
            cp = g.save_state()
            for a,b in opts:
                g.load_state(cp)
                q=p
                stats[group+" trials"]+=1
                history=[]
                for k in range(1,50):
                    if isinstance(a,str):
                        pad=(B if a=="dive" else Z,0,0) if k==1 else CENTER
                    else:
                        pad=aim(g,q,a if k<=3 else b)
                    history.append(pad)
                    q=next(fw.run_suffix(g,s,held,t+k,[pad]),None)
                    if q is None or q["y"] < -4050 or "air" not in q["events"]:
                        break
                what=group+(" "+a if isinstance(a,str) else " stick")
                if q is None or "air" in q["events"]:
                    stats[what+" no land"]+=1
                    continue
                stats[what+" "+q["action"]]+=1
                key=what+" "+str(q["floor"])
                case=[tag,a,b,t,p,history.copy(),q]
                log(key+" fast",abs(q["speed"]),case)
                log(what+" high",q["y"],case)
                if abs(q["speed"]) < 50:
                    continue
                land=g.save_state()
                for off in (-1,0,16384,32768,49152):
                    g.load_state(land)
                    pad=aim(g,q,off)
                    post=list(fw.run_suffix(g,s,held,t+k+1,[pad,CENTER,CENTER]))
                    stats[what+" post"]+=1
                    hit=next((r for r in post if r["action"]=="butt slide air"),None)
                    if hit:
                        stats[what+" air slide"]+=1
                        log(what+" slide high",hit["y"],case+[post])
                        log(what+" slide speed",abs(hit["speed"]),case+[post])
                        log(what+" slide xz",math.hypot(hit["vx"],hit["vz"]),case+[post])
            if not fast and sum(stats[g+" verified"] for g in ("b","n"))%40==0:
                print(held,tag,stats,flush=True)
        print(held,stats,{k:round(v[0],4) for k,v in best.items()},flush=True)
        label="fast" if fast else "jp"
        (OUT/f"{label}-{held}.json").write_text(json.dumps(dict(stats=stats,best=best),indent=2))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("mode",choices=("screen","jp","fast","quarters"))
    args=parser.parse_args()
    if args.mode=="screen":
        screen()
    elif args.mode=="quarters":
        quarters()
    else:
        jp(args.movie,args.mode=="fast")

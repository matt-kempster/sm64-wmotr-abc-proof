// Local calculator join on controller observations only. Each candidate
// keeps the archive's history, sample, action and signs. No replay is run.
'use strict';
const fs=require('node:fs'), path=require('node:path'), assert=require('node:assert/strict');
function read(f){
    const v=fs.readFileSync(path.join(__dirname,f+'.csv'),'utf8').trim().split(/\r?\n/);
    const names=v.shift().split(',');
    return v.map(line=>{
        const row=line.split(',');
        assert.equal(row.length,names.length);
        return Object.fromEntries(row.map((s,i)=>[names[i],s!==''&&Number.isFinite(+s)?+s:s]));
    });
}
const data=JSON.parse(fs.readFileSync('../../../build/pss-tyler/bidirectional/timers/forward.json','utf8'));
assert.equal(data.schema,1);
const visits=[];
for(const r of data.routes){
    if(!r.controller||!r.detailed)continue;
    function keep(id,p){
        assert.ok(p.slide&&Number.isFinite(p.x)&&Number.isFinite(p.y)&&Number.isFinite(p.z));
        visits.push({id,held:r.held,p});
    }
    for(const p of r.rows)keep(r.id,p);
    for(const seq of r.transitions)seq.branches.forEach((branch,i)=>{
        for(const p of branch.rows)keep(r.id+'@'+seq.sample+'.'+i,p);
    });
}
const boxes=read('t11-cuboids'), links=read('t11-links');
const stages=Array.from(new Set(boxes.map(r=>r.stage)));
const within=(v,l,h)=>l<=v&&v<=h;
const distance=(v,l,h)=>Math.max(l-v,0,v-h);
const d=(p,b)=>Math.hypot(...['x','y','z'].map(k=>distance(p[k],b[k+'_min'],b[k+'_max'])));
const sameState=(p,b)=>p.action===(b.butt_slide==='airborne'?'butt slide air':'butt slide')&&
    p.slide.timer===b.timer&&p.slide.state===b.action_state;
const sameYaw=(p,b)=>within(p.yaw,b.facing_min,b.facing_max)&&String(b.stored_yaw_options).split('|').map(Number).includes(p.slide.stored);
function match(p,b){
    return d(p,b)===0&&p.floor===b.floor&&sameState(p,b)&&sameYaw(p,b)&&p.speed===b.speed&&
        p.vy===b.vy&&p.vx===b.vx&&p.vz===b.vz&&p.slide.sx===b.slide_vx&&p.slide.sz===b.slide_vz&&
        (b.camera_min===''||within(p.cam,b.camera_min,b.camera_max));
}
const result=[];
for(const held of [true,false]){
    const a=visits.filter(v=>v.held===held);
    for(const stage of stages){
        const both=boxes.filter(b=>b.stage===stage);
        const b=both[0], pairs=links.filter(v=>v.stage===stage);
        const action=a.filter(v=>sameState(v.p,b));
        const actfloor=action.filter(v=>v.p.floor===b.floor);
        const signed=a.filter(v=>v.p.speed>=b.speed);
        for(const [subset,list] of [['all',a],['signed',signed],['action_clock',action],['action_clock_floor',actfloor]]){
            const hits=list.filter(v=>d(v.p,b)===0);
            const raw=hits.filter(v=>pairs.some(p=>p.x===v.p.x&&p.z===v.p.z));
            const good=hits.filter(v=>both.some(c=>match(v.p,c)));
            const nearest=list.reduce((best,v)=>!best||d(v.p,b)<d(best.p,b)?v:best,null);
            const p=nearest?.p;
            result.push({stage,history:held?'held':'released',subset,rows:list.length,
                max_speed:list.length?Math.max(...list.map(v=>v.p.speed)):'',
                in_box:hits.length,in_column:raw.length,all_fields:good.length,
                nearest_3d:p?d(p,b):'',prefix:nearest?.id,sample:p?.sample,floor:p?.floor,action:p?.action,
                x:p?.x,y:p?.y,z:p?.z,speed:p?.speed,yaw:p?.yaw,stored:p?.slide.stored,vy:p?.vy,
                timer:p?.slide.timer,state:p?.slide.state,camera:p?.cam,vx:p?.vx,vz:p?.vz,slide_vx:p?.slide.sx,slide_vz:p?.slide.sz});
        }
    }
}
const a=read('aimboxes');
for(const held of [true,false]){
    const v=visits.filter(r=>r.held===held);
    const candidate=v.filter(r=>a.some(b=>b.floor===r.p.floor&&within(r.p.x,b.x_min,b.x_max)&&
        within(r.p.z,b.z_min,b.z_max)&&r.p.y===b.feet_y));
    const n=candidate.filter(r=>r.p.action==='butt slide'&&r.p.slide.timer===0&&r.p.slide.state===0);
    console.log(held?'held':'released',new Set(v.map(r=>r.id.split('@')[0])).size,'routes,',v.length,
        'observations. 1541/1220 position and floor',candidate.length,'also fresh slide',n.length);
    for(const r of result.filter(r=>r.history===(held?'held':'released')&&r.subset==='all')){
        console.log(r.stage,'in box',r.in_box,'full',r.all_fields,'nearest',r.nearest_3d.toFixed(3),r.prefix,r.sample,r.action,r.speed);
    }
}
const csv=[Object.keys(result[0]),...result.map(r=>Object.values(r))].map(r=>r.join(',')).join('\n')+'\n';
const file=path.join(__dirname,'t11-forward.csv');
if(process.argv.includes('--check'))assert.equal(fs.readFileSync(file,'utf8').replace(/\r\n/g,'\n'),csv);
else fs.writeFileSync(file,csv);

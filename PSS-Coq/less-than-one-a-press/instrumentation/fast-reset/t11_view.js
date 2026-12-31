// Offline PSS calculator, run with Node from any working directory.
// No data is fetched. All the inputs are existing project CSVs.
'use strict';
const fs=require('node:fs'), path=require('node:path'), assert=require('node:assert/strict');
const docs=path.resolve(__dirname,'../../docs');
function read(file) {
    const a=fs.readFileSync(path.join(__dirname,file+'.csv'),'utf8').trim().split(/\r?\n/);
    const keys=a.shift().split(',');
    // These calculator exports contain no quoted or embedded commas.
    return a.map(line=>{
        const cells=line.split(',');
        assert.equal(cells.length,keys.length,file);
        return Object.fromEntries(cells.map((s,i)=>[keys[i],s!==''&&Number.isFinite(+s)?+s:s]));
    });
}
const rows=read('t11-cuboids'), links=read('t11-links'), q=read('t11-quarters');
const cols=read('t11-columns');
const stages=Array.from(new Set(rows.map(r=>r.stage)));
assert.equal(stages.length,7);
assert.equal(q.length,9);
const reference=read('finish_targets').filter(r=>r.evidence==='JP from prepared start');
const groups=stages.map(stage=>links.filter(p=>p.stage===stage));
assert.deepEqual(groups.map(x=>x.length),[50,50,97,170,1,1,1]);
assert.equal(cols.length,50);
for(const [i,p] of cols.entries()){
    const b=groups[0][i];
    assert.equal(b.pair,p.column);
    for(const k of ['x','y_min','y_max','z'])assert.equal(p[k],b[k]);
    assert.equal((b.x-cols[0].x)*8192,p.x_steps);
    assert.equal((b.z-cols[0].z)*2048,p.z_steps);
}
for(let i=0;i<stages.length;i++){
    const box=rows.find(r=>r.stage===stages[i]), g=groups[i];
    for(const [j,p] of g.entries()){
        assert.equal(p.pair,j+1);
        assert.ok(p.x>=box.x_min&&p.x<=box.x_max&&p.z>=box.z_min&&p.z<=box.z_max);
        assert.equal(p.y_min,box.y_min);assert.equal(p.y_max,box.y_max);
        assert.equal(p.next,stages[i+1]||'');
    }
    for(const lane of ['lower','reference']){
        const key=lane+'_incoming_pairs';
        assert.equal(g.reduce((n,p)=>n+p[key],0),50);
        assert.equal(g.filter(p=>p[key]).length,[50,50,50,43,1,1,1][i]);
        if(i===6) continue;
        const next=groups[i+1], counts=next.map(()=>0);
        for(const p of g){
            const k=p[lane+'_next_pair']-1;
            assert.ok(next[k]);
            counts[k]+=p[key];
        }
        assert.deepEqual(counts,next.map(p=>p[key]));
    }
}
for(const lane of ['lower','reference']){
    let k=1;
    for(let i=0;i<7;i++){
        const p=groups[i][k-1], b=rows.find(b=>b.stage===stages[i]&&(b.lane===lane||b.lane==='both'));
        const a=reference.find(t=>t.line==='T11-1510'&&t.update===i-3);
        if(a){
            assert.deepEqual([p.x,p.z,b.floor,b.vy,b.timer,b.action_state],[a.x0,a.z0,a.floor,a.vy,a.timer,a.state]);
            assert.ok(a.y0>=p.y_min&&a.y0<=p.y_max);
            assert.ok(b.facing_min<=a.yaw&&a.yaw<=b.facing_max);
            assert.ok(String(b.stored_yaw_options).split('|').map(Number).includes(a.stored_yaw));
            if(lane==='reference')for(const f of ['speed','vx','vz','slide_vx','slide_vz'])assert.equal(Math.fround(b[f]),Math.fround(a[f]),b.stage+' '+f);
        }
        k=p[lane+'_next_pair'];
    }
}
const ends=reference.filter(r=>r.stage==='before Z');
assert.equal(ends.length,9);
assert.equal(ends.filter(r=>r.bbmaths_inner).length,8);
const pick=read('aimboxes');
assert.equal(pick.length,15);
assert.equal(pick.reduce((s,r)=>s+r.accepted_pairs,0),495296512);
const forward=read('t11-forward');
for(const history of ['held','released'])for(const stage of stages){
    const subset=forward.filter(r=>r.history===history&&r.stage===stage);
    assert.equal(subset.length,4);
    assert.equal(subset.find(r=>r.subset==='all').rows,history==='held'?10243:5314);
    for(const r of subset)assert.equal(r.all_fields,0);
}
const inside=forward.filter(r=>r.subset==='all'&&r.in_box);
assert.equal(inside.length,1);
const a=inside[0];
assert.deepEqual([a.stage,a.in_box,a.in_column,a.prefix,a.sample,a.timer,a.camera],
    ['land1510',1,0,'timer-pillar-held',2175,5,8991]);
assert.deepEqual([a.x,a.y,a.z,a.speed,a.yaw,a.stored,a.slide_vx,a.slide_vz],
    [993.0001220703125,-2369.000244140625,-5614.00146484375,65.945709228515625,-26552,-14225,-64.53907012939453,13.547867774963379]);
const controls=read('t11-controls'),sticks=read('t11-sticks');
assert.equal(controls.length,4);
assert.equal(sticks.length,7808);
for(const [j,c] of controls.entries()){
    assert.equal(c.stage,stages[j+2]);
    const offsets=new Set(),phases=new Set();
    for(const r of sticks.filter(r=>r.adjusted_square===c.adjusted_square)){
        assert.ok(r.x>=-128&&r.y>=-128&&r.x<=127&&r.y<=127);
        const adj=n=>Math.abs(n)<8?0:n-Math.sign(n)*6;
        assert.equal(Math.min(4096,adj(r.x)**2+adj(r.y)**2),c.adjusted_square);
        offsets.add(r.offset);
        for(let k=0;k<16;k++)phases.add((c.direction+k-r.offset)&65535);
    }
    assert.equal(offsets.size,c.angles);
    assert.equal(phases.size,c.phases);
    assert.equal(c.phases,[384,63464,63464,63464][j]);
    const cam=[13234,13963,12939,12994][j];
    assert.ok(phases.has((cam-c.reference)&65535));
}
const db={rows,stages,groups,q,forward,controls,sticks:sticks.map(r=>[r.adjusted_square,r.offset,r.x,r.y])};
function put(name,tag,note,doc,file,records,bounds){
    const headers=Object.keys(records[0]);
    db.other.push({name,tag,note,doc,file,headers,bounds,data:records.map(r=>headers.map(h=>r[h]))});
}
db.other=[];
const xy=['x_min','x_max','y_min','y_max','z_min','z_max'];
const span=['x_lo','x_hi','y_lo','y_hi','z_lo','z_hi'];
const closed=['xlo','xhi','ylo','yhi','zlo','zhi'];
const cell=['x_min','x_exclusive','y_min','y_max','z_min','z_exclusive'];
const pickup=[
  ['Intact • low Z',-4424,-4370.00048828125,'Freefall or another action accepting Z. Stationary startup from below.'],
  ['Broken • fresh Z',-4435,-4096,'Fresh Z on a return. Star enabled by update 15. Upper bound is the study limit.'],
  ['Exposed • overlap',-4325,-4115,'Live overlap with the box star. No attack needed.']
].map(([goal,y_min,y_max,condition])=>({goal,x_min:-6467.7314453125,x_max:-6302.2685546875,y_min,y_max,z_min:5687.2685546875,z_max:5852.7314453125,condition}));
for(const r of ends){
    const inLow=r.x0>=pickup[0].x_min&&r.x0<=pickup[0].x_max&&r.z0>=pickup[0].z_min&&r.z0<=pickup[0].z_max&&r.y0>=-4424&&r.y0< -4370;
    assert.equal(+inLow,r.bbmaths_inner);
}
put('Box and star','Sufficient geometry','Use Mario’s feet. The inner square fits inside the radius-117 disk. A point outside can still work. The low window ends strictly below −4370.','pickup-windows','pickup_windows',pickup,xy);
put('Breaking the box on visit one','Controller example','These two rectangles cover a rising rollout contact with the intact box. They do not give Mario the exposed star.','two-visits','first_visit_window',[
    {shape:'Long strip',x_min:-6418,x_max:-6352,y_min:-4364,y_max:-4358,z_min:5658,z_max:5882,vertical_speed:'+2 to +6'},
    {shape:'Square',x_min:-6467,x_max:-6303,y_min:-4364,y_max:-4358,z_min:5688,z_max:5852,vertical_speed:'+2 to +6'}
],xy);
put('Waiting star • return','Sample bounds','These are envelopes of supplied second visits with inherited A. The connection from the controller climb is open.','two-visits','second_visit_bounds',read('second_visit_bounds'),['xMin','xMax','yMin','yMax','zMin','zMax']);
put('Nine pre-Z checkpoints','Prepared pickups','The higher T11 entry sits outside the low box in both X and Y. Each row gives one separate position on a supplied finish.','reset-chain','finish_targets',ends,['x0','x1','y0','y1','z0','z1']);
put('Other prepared movements','Prepared pickups','Individual points on the nine prepared lines. Read each line in order. A matching position alone cannot join two lines.','reset-chain','finish_targets',reference,['x0','x1','y0','y1','z0','z1']);
put('Landing on 1541 or 1220','Conditional cells','The floor sets the exact feet height. Require a fresh grounded butt slide, speed +291.264740, stored yaw +32573 and suitable facing and input. There were 300 sampled pickups from supplied landings.','aim-boxes','aimboxes',pick,['x_min','x_max','feet_y','feet_y','z_min','z_max']);
put('1585 rebound bands','Necessary filters','These bands are optimistic. Keep the direction, timing and wall allowance from each row. A surviving band does not certify flight.','pickup-windows','pickup1585',read('pickup1585'),span);
put('Earlier rebound • 19 examples','Prepared motion','A supplied rebound point can support a finish even when access to that point fails. The 19 rows include the additional 1601 case.','rebound19','rebound19forward',read('rebound19forward'),closed);
put('More rebounds on 1601','Calculator only','The other 22 post-bounce regions share the same landing schedule. Floor height and incoming motion must agree.','rebound19','rebound19extra',read('rebound19extra'),closed);
put('Earlier rebound • approach','Entry tests','41 incoming regions times four possible contact quarters. Use the screen field and the stated launch assumptions.','rebound19','rebound19entry',read('rebound19entry'),closed);
put('Rebound surface and timing','Necessary filters','Upper X and Z bounds are exclusive. The narrower flight screen leaves 19 groups after displacement. The subsequent ordinary entry and flight checks exclude all 19.','reset-chain','finish_groups',read('finish_groups'),cell);
put('1591 and neighboring edges','Mixed checks','Read the stage field for the point in the movement. The last ordinary launch from 1591 or 1592 fails the height test for the specified 15 cells.','edge-1591','edge1591',read('edge1591'),xy);
put('Earlier support • four quarters','Necessary filters','These are bounds on earlier launch points for the wider timing search. Keep the floor, clock, landing quarter and yaw conditions together. Empty or reversed intervals carry no positive claim.','reset-chain','resetentry',read('resetentry'),span);
put('Four arch relaunches','Scoped exclusion','These rows are retained boxes along the 93 schedules. The last required takeoff cannot be joined from the tested arch starts under the stated limits.','four-returns','four_cuboids',read('four_cuboids'),span);
put('Extra grounded movement','Scoped exclusion','Allowing a single extra controlled movement on landing four still fails in the tested model. Each row is one phase of a schedule.','fourth-landing','four_extra_cuboids',read('four_extra_cuboids'),span);
for(const b of db.other){
    for(const k of b.bounds)assert.ok(b.headers.includes(k));
    assert.ok(fs.existsSync(path.resolve(docs,b.doc+'.md')));
}
const page=fs.readFileSync(path.join(docs,'t11-cuboids.html.in'),'utf8').replace(/\r\n/g,'\n').trimEnd();
const output=path.join(docs,'t11-cuboids.html');
assert.equal(page.split('/*CSV*/').length,2);
const html=page.replace('/*CSV*/',()=>JSON.stringify(db).replace(/</g,'\\u003c'))+'\n';
if(process.argv.includes('--check'))assert.equal(fs.readFileSync(output,'utf8').replace(/\r\n/g,'\n'),html);
else fs.writeFileSync(output,html);
console.log(stages.length+' boxes, '+links.length+' linked pairs, '+db.other.length+' related tables. Reference path and both sets of links verified.');

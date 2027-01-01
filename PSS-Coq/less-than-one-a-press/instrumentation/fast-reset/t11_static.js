// Reconstruct the calculator's two local inputs from the same generated
// data initializers named in the PSS Rocq project. No replay required.
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const pss = path.resolve(__dirname, '../..');
const shared = path.join(pss,'../../SSL-Coq/less-than-one-a-press/generated');
const out = path.join(pss,'build/t11-static');
function words(file,name,length){
    const v=fs.readFileSync(file,'utf8');
    const start=v.indexOf('Definition v_'+name+' :=');
    assert.ok(start>=0);
    const end=v.indexOf('gvar_readonly',start);
    assert.ok(end>start);
    const fields=v.slice(start,end);
    const values=[...fields.matchAll(/\(Int\.repr \(?(-?\d+)\)?\)/g)].map(m=>Number(m[1]));
    assert.equal(values.length,length,name);
    assert.equal((fields.match(/Init_/g)||[]).length,length);
    return values;
}
function both(dir,unit,name,length){
    const get=region=>words(path.join(dir,region+'_'+unit+'.v'),name,length);
    const data=get('jp');
    assert.deepEqual(data,get('us'),name);
    return data;
}
const collision=both(path.join(pss,'generated'),'pss_collision','pss_seg7_collision',5432);
const sine=both(shared,'math_util','gSineTable',5120);
const arc=both(shared,'math_util','gArctanTable',1025);
const toFloat=i=>new Float32Array(new Int32Array([i]).buffer)[0];
const f=Math.fround;
function dot(a,b){
    return f(f(f(a[0]*b[0])+f(a[1]*b[1]))+f(a[2]*b[2]));
}
function normal(a,b,c){
    const r=b.map((v,i)=>v-a[i]),s=c.map((v,i)=>v-a[i]);
    const n=[0,1,2].map(i=>{
        const j=(i+1)%3,k=(i+2)%3;
        return f(r[j]*s[k]-r[k]*s[j]);
    });
    const length=f(Math.sqrt(dot(n,n)));
    assert.ok(length>0&&Number.isFinite(length));
    const k=f(1/length);
    return n.map(x=>f(k*x));
}
let offset=0;
function take(n){
    const v=collision.slice(offset,offset+n);
    assert.equal(v.length,n);offset+=n;
    return v;
}
assert.deepEqual(take(2),[64,677]);
const points=Array.from({length:677},()=>take(3));
const surfaces=[];
for(const [kind,n,start] of [[0,968,683],[10,2,1652],[51,2,1655],[52,2,1658],[118,120,1661],[121,32,1782]]){
    assert.deepEqual(take(2),[kind,n]);
    for(let i=0;i<n;i++){
        const p=take(3).map(x=>points[x]);
        const u=normal(...p),o=-dot(u,p[0]);
        surfaces.push([start+i,...u,o,...p.flat()]);
    }
}
assert.equal(surfaces.length,1126);
assert.deepEqual(take(9),[65,67,1,0,5632,6656,-5631,192,66]);assert.equal(offset,collision.length);
const bits=x=>new Uint32Array(new Float32Array([x]).buffer)[0];
// Fresh, descending airborne butt slide (RailFirst.passes). Check the
// first rebound slopes and every second-flight contact in rail_drop33.
for(const id of [1512,1514,1516,1020,1021,1028,1032]){
    const ny=surfaces.find(t=>t[0]===id)[2];
    assert.equal(ny>=toFloat(1065098332),[1512,1514,1516].includes(id),String(id));
}
assert.deepEqual(surfaces.find(t=>t[0]===903).slice(1,5).map(bits),[3203347948,0,1063409530,1168545949]);
const floor=surfaces.find(t=>t[0]===1510);
assert.deepEqual(floor.slice(5),[1375,-2280,-5309,1142,-2369,-5755,993,-2369,-5614]);
assert.equal(bits(f(-f(f(f(993*floor[1])+f(-5614*floor[3]))+floor[4])/floor[2])),3306426369);
function array(type,name,v){
    const lines=[];
    for(let i=0;i<v.length;i+=8)lines.push(v.slice(i,i+8).join(', '));
    return 'static constexpr '+type+' '+name+'[] = {\n'+lines.join(',\n')+'\n};\n';
}
const header=array('f32','gSineTable',sine.map(x=>toFloat(x).toExponential(9)+'f'))+array('s16','gArctanTable',arc);
const rows=surfaces.map(t=>t.map(n=>Object.is(n,-0)?'-0':n).join(' ')).join('\n')+'\n';
if(!process.argv.includes('--check'))fs.mkdirSync(out,{recursive:true});
for(const [file,content] of [['surfaces',rows],['trig_tables.inc.c',header]]){
    if(process.argv.includes('--check'))assert.equal(fs.readFileSync(path.join(out,file),'utf8'),content);
    else fs.writeFileSync(path.join(out,file),content);
}
console.log('PSS calculator inputs agree between JP and US. Checked 1126 triangles, 5120 sine and 1025 arctan entries.');

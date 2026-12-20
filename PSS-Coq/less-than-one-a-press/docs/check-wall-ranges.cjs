// Run after wall-ranges.py. Check every normal against direct enumeration,
// then drive the generated page without a game or a listening server.
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const g=require("./wall-ranges.js");
const src=fs.readFileSync(path.resolve(__dirname,"../../../../build/pss-tyler/wall-ranges/index.html"),"utf8");
const ids=[...src.matchAll(/ id="([^"]+)"/g)].map(m=>m[1]);
const f=Object.fromEntries(ids.map(k=>[k,{value:"",add(){},scrollIntoView(){}}]));
assert.equal(Object.keys(f).length, ids.length);
f.goal.value="-14033";
const page=Function("document","Option",src.match(/<script>([\s\S]*?)<\/script>/)[1]+
    "\nreturn {data,inspect,render,check,get:()=>matches};")({getElementById:k=>f[k]},function(){});
const {walls,traces,orders,angles}=page.data;
assert.equal(Object.keys(walls).length,606);
const covered=new Set();
function expand(runs,step) {
    const set=new Set();
    for(const [lo,hi] of runs){
        assert(lo>=-32768 && hi<32768 && lo<=hi && lo%step===0 && hi%step===0);
        for(let a=lo;a<=hi;a+=step)set.add(a);
    }
    return set;
}
for(const [n,y,p,m] of Object.values(walls)) {
    if(covered.has(n))continue;
    covered.add(n);
    const valid=expand(y,1),plus=new Set(),minus=new Set();
    assert.equal(valid.size,43688);
    for(let h=-32768;h<=32767;++h){
        const d=Math.abs(g.wrap(h-n)), b=g.reflect(h,n);
        assert.equal(valid.has(h),d<10922 || d>21845);
        if(!valid.has(h)){assert.equal(b,null);continue}
        assert(valid.has(b) && g.reflect(b,n)===h);
        plus.add(g.bin(h,false));minus.add(g.bin(h,true));
    }
    assert.deepEqual(expand(p,16),plus);assert.deepEqual(expand(m,16),minus);
}
assert.equal(g.reflect(10922,0),null);
assert.notEqual(g.reflect(g.wrap(10922+32768),0),null);
assert.equal(g.bin(-14033,false),-14048);
assert.equal(g.bin(18735,true),-14048);
assert(f.answer.textContent.includes("Excluded at turn 3 on 770"));
assert(f.edits.innerHTML.includes("20153"));
const r=traces["batch2-1181-held"];
const hist=g.history(r,r.findIndex(p=>p[0]===3702),walls);
assert.equal(hist.entry,-5463);
assert.deepEqual(g.exits(hist.order,walls),[[-13643,-10266],[19125,22501]]);
assert.equal(g.reverseOrder(hist.order,walls,-13643).need[0],-5463);
assert.equal(g.reverseOrder(hist.order,walls,-13644).block,2);
const edits=g.corrections(hist.order,walls,angles,-14033,hist.entry,hist.negative);
assert.equal(edits.length,10);
assert.deepEqual(edits.filter(q=>q.vector!=null).map(q=>[q.gap,q.vector,q.delta]),[[5,20153,390]]);
assert.deepEqual(g.slide(-13005,20153),[-12615,true]);
assert.equal(page.get().length,17);
f.yaw.value="-13643";f.heading.value="-5792";page.render();
assert.equal(page.get().length,0); // Both measured separately, never together.
f.heading.value="-13648";page.render();
assert.equal(page.get().length,1);
f.held.value="up";page.render();
assert.equal(page.get()[0].name,"batch2-1181-up");
f.kick.onclick();assert(page.get().some(({p})=>p[5]!==p[12] || p[6]!==p[13]));
f.air.onclick();assert(page.get().some(({p})=>p[5]!==p[12]));
f.steer.onclick();
assert.equal(page.get().length,8);
for(const {name,p} of page.get()){
    const [,dir,units]=name.match(/(plus|minus)(390|512)/);
    assert.equal(g.wrap(p[5]-p[12]),(dir==="plus"?1:-1)*Number(units));
    assert(p[4] < -350);
}
f.held.value="up";page.render();
assert.equal(page.get().filter(({p})=>Math.abs(p[4])<100).length,2);
f.reset.onclick();page.inspect(0);
assert(f.answer.textContent.includes("+8241"));
f.sign.value="-";page.check();assert(f.edits.textContent.includes("wrong entry speed sign"));
f.order.value="999999";page.check();assert(f.answer.textContent.includes("Choose"));
if(orders.length) {
    assert.equal(orders.length,24);
    const tally=orders.map(q=>g.options(q,walls,angles,q.negative?18735:-14033));
    const totals=["total","exact","walk","slide","air"].map(k=>tally.reduce((s,t)=>s+t[k],0));
    assert.deepEqual(totals,[498,0,38,31,31]);
    assert.equal(tally.filter(t=>t.walk).length,3);
    assert.equal(tally.filter(t=>t.slide).length,2);
    let witnesses=0;
    for(const q of orders) {
        assert.deepEqual(g.exits(q.order,walls),q.ranges);
        for(const [h,answer] of Object.entries(q.goals)){
            const test=g.reverseOrder(q.order,walls,+h);
            assert.deepEqual(test.block<0?{entry:test.need[0]}:{block:test.block},answer);
        }
        if(q.goals[-14033]?.entry!=null){
            assert.deepEqual(q.observed,[[-5792,-5792]]);
            assert.equal(q.goals[-14033].entry,8241);
            witnesses++;
        }
    }
    assert.equal(witnesses,2);
    const idx=orders.findIndex(q=>q.negative);
    f.sign.value="+";f.list.onclick({target:{dataset:{order:String(idx)}}});
    assert.equal(+f.goal.value,18735);
    assert.equal(f.sign.value,"-");
    f.list.onclick({target:{dataset:{jp:"2"}}});
    assert.equal(+f.goal.value,-14033);
    assert(f.answer.textContent.includes("Excluded at turn 3 on 770"));
    for (const held of ["held","up"]) {
        const seen=new Set();
        for (const {name,i,p} of g.lookup(page.data,1189,held,"turn",0)) {
            const h=g.history(traces[name],i,walls);
            const index=orders.findIndex(q=>q.negative===(p[4]<0) && String(q.order)===String(h.order));
            seen.add(String(h.order));
            if(index<0)assert.equal(g.reverseOrder(h.order,walls,-14033).block,3);
        }
        assert.equal(seen.size,10);
    }
}
console.log("Passed",covered.size,"normal directions, both speed signs, JP pair filters, technique bounds and",orders.length,"projected orders.");

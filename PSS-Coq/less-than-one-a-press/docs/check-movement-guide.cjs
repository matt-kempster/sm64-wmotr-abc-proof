// Offline unit checks for the data, rendering functions and filter logic.
// No browser, external libraries, web server or emulator required.
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const src = fs.readFileSync(path.resolve(__dirname,'../../../../build/pss-tyler/techniques.html'),'utf8');
const rows = JSON.parse(fs.readFileSync(path.join(__dirname,'movement-guide.json'),'utf8'));
assert(!src.includes('@@'));
assert.equal((src.match(/<article class="basic">/g)||[]).length,rows.length);
assert(!/<(?:link|iframe|img|script\b[^>]*\bsrc=)|fetch\(|@import/i.test(src));
const elements = new Map();
function stub(id) {
    return {id,hidden:false,checked:false,value:'',innerHTML:'',textContent:'',dataset:{},
        classList:{toggle(){}},setAttribute(){},insertAdjacentHTML(){},focus(){},
        showModal(){this.open=true},close(){this.open=false}};
}
for (const match of src.split('<script id="card-data"')[0].matchAll(/\bid="([^"]+)"/g)) {
    assert(!elements.has(match[1]),match[1]);
    elements.set(match[1],stub(match[1]));
}
for(const m of src.matchAll(/<script id="([^"]+)" type="application\/json">([\s\S]*?)<\/script>/g)){
    elements.set(m[1],{...stub(m[1]),textContent:m[2]});
    assert(!m[2].includes('<'));
}
assert.deepEqual(JSON.parse(elements.get('card-data').textContent),rows);
const el=id=>{assert(elements.has(id),'Unknown static element '+id);return elements.get(id)};
const history={value:'all'};
const handlers={};
const document={
    body:{classList:{remove(){}}},
    getElementById:el,querySelectorAll:()=>[],
    querySelector:q=>q.includes('history')?history:stub(q),
    addEventListener:(name,fn)=>{handlers[name]=fn}
};
el('evidence').value='all';
const js=src.match(/<script>([\s\S]*?)<\/script>/)[1];
const ui=Function('document','window','location',js+'\nreturn {rows,actions,reports,study,card,reset,render,list:()=>visible,selected,compare};')(
    document,{addEventListener(){}},{hash:''});
const click=dataset=>handlers.click({target:{closest:()=>({dataset})}});
assert.equal(ui.list().length,rows.length);
assert.equal(new Set(rows.map(r=>r.id)).size,rows.length);
for(const r of rows){
    assert(!elements.has(r.id),r.id);
    const card=ui.card(r);
    for(const part of ['How it works','Steering','Speed and travel','Limitations','Study notes']) assert(card.includes(part));
    assert(!card.includes('undefined'));
    assert(card.includes('data-open="'+r.id+'"'));
    assert(card.includes('aria-controls="d-'+r.id+'"'));
    for(const ref of r.refs){
        const note=ui.reports[ref];
        assert(note && note[2].length>20,ref);
        ui.study(ref);
        assert(el('content').innerHTML.includes(note[0]));
        assert(!/<script|<iframe|<img |href=|src=/i.test(el('content').innerHTML),ref);
    }
}
for(const id of ['actionList','actionCount','lookup','legend'])elements.set(id,stub(id));
el('guide').onclick();
assert(el('legend').innerHTML.includes('Prepared'));
el('code').onclick();
assert.equal((el('actionList').innerHTML.match(/<tr>/g)||[]).length,233);
el('lookup').value='butt slide air';
el('lookup').oninput();
assert(el('actionList').innerHTML.includes('ACT_BUTT_SLIDE_AIR'));
assert(!el('actionList').innerHTML.includes('ACT_IDLE'));
for(const [q,name] of [['982','east'],['fixed camera','fixed'],['c up','lock'],['cup','lock'],['C-up','lock'],['(71, -13)','late390'],['1,005','brakeb'],['T11 1034','pair'],['6144','fixed']]){
    el('q').value=q;
    el('q').oninput();
    assert(ui.list().some(r=>r.id===name),q);
}
el('q').value='unknownsearchtext';
el('q').oninput();
assert.equal(ui.list().length,0);
assert(el('items').innerHTML.includes('No matching techniques'));
ui.reset();
for(const group of new Set(rows.map(r=>r.group))){
    click({group});
    assert.equal(ui.list().length,rows.filter(r=>r.group===group).length);
    assert(ui.list().every(r=>r.group===group));
}
click({group:'all'});
let runs=0;
for(const kind of ['all','source','replay','prepared','model']){
    for(const a of ['all','u','h']){
        for(const fast of [false,true])for(const precise of [false,true]){
            el('evidence').value=kind;
            history.value=a;
            el('fast').checked=fast;
            el('precise').checked=precise;
            ui.render();
            const expect=rows.filter(r=>(kind==='all'||kind===r.evidence)&&(a==='all'||r.a==='b'||r.a===a)&&(!fast||r.fast)&&(!precise||r.precise));
            assert.deepEqual(ui.list().map(r=>r.id).sort(),expect.map(r=>r.id).sort());
            runs++;
        }
    }
}
history.value='all';
ui.reset();
click({demo:''});
assert.equal(ui.selected.size,3);
for(const name of ['Fixed Camera with R','Crouch slide into braking','Two-stick dive adjustment'])assert(el('content').innerHTML.includes(name));
click({remove:'fixed'});
ui.compare();
assert(!el('content').innerHTML.includes('Fixed Camera with R'));
click({clear:''});
assert.equal(ui.selected.size,0);
console.log('Checked',rows.length,'entries,',Object.keys(ui.reports).length,'study notes,',Object.keys(ui.actions).length,'actions,',runs,'filter combinations and two comparisons.');

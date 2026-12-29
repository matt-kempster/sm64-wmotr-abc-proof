// Fails unless every assumption, action, call site and object condition in the proof has a line on the page.
const fs=require("fs"),P=__dirname+"/../",G=JSON.parse(fs.readFileSync(P+"out/gen.json"));
eval(fs.readFileSync(P+"gen.js","utf8").replace("const GEN","globalThis.GEN")+fs.readFileSync(P+"tree.js","utf8").replace(/^const (\w+)=/gm,"globalThis.$1="));
const N={},err=[];let refs={c:new Set,q:new Set};
(function f(n){if(N[n.id])err.push("duplicate id "+n.id);N[n.id]=n;(n.c||[]).forEach(x=>refs.c.add(x));(n.q||[]).forEach(x=>refs.q.add(x));if(!n.kids&&!n.uses&&!n.def&&!n.s)err.push("no status "+n.id);if(n.kids&&n.s)err.push("both "+n.id);(n.kids||[]).forEach(f)}).call(0,{id:"_",kids:ROOTS});
for(const n of Object.values(N)){for(const m of(n.w||"").matchAll(/\[\[([\w-]+)\]\]/g))if(!N[m[1]])err.push(n.id+" links to missing "+m[1]);for(const r of[...(n.r||[]),...(n.uses||[])])if(!N[r])err.push(n.id+" refers to missing "+r)}
const A={H12:"m-link",HSafeB_syms:"m-safe",Hbm_sym:0,Hbc_sym:0,Hoc0:0,Hls:"input-audio",Hdma_floor:"input-hw",Hdma_anim:"ema-anim",Hsqrtf:"ema-sqrt",Hsqrtf_float:"ema-sqrt",Hcam_phi:"cam-phi",Hobj_cou_t:"terr",Hobj_cou_nt:"nont",Hcam_ow_res:"cam-ow",Hsqrtf_val:"ema-sqrt",Hobj_turns:"turns"};
const X=[["mem_ok_lp, Phi, plat_still, obj_w, lid_rule on the first memory","start"],["pif_a_real is false on every frame","goal2"],["seg_rest_spec, inside the definition of a frame","draw-rest"],["in_wmotr, inside the definition of a frame","goal2"]];
for(const p of G.prem)if(!(p in A))err.push("assumption with no line: "+p);for(const p in A)if(!G.prem.includes(p))err.push("stale assumption "+p);
const O={gol:"x-free",rings:"f5a",free:"f5a",part:"f5a",free_off:"x-free",mario:"f5b",script:"f5c",act:"x-act",red:"f6c",debug:"f5h",stale:"f5e",order:"x-order",dry12:"x-unimp",cmdtab:"f9b",vm:"f5c",spool:"f4e",surf_obj:"f4b",coll:"f5f",ctr:"f4d",ter:"x-ter",scr:"f9b",mact:"f5b",resp:"x-resp",gfx:"x-gfx",msurf:"f4c",par:"x-par",mvm:"f5b",anim:"x-tab",cls:"x-tie",dp:"x-tab",ncoll:"x-coll",mcoll:"x-coll",tie:"x-tie",pin:"f5d",coin2:"f6",bhv:"x-tie",mc2:"f6b",flg:"f5g",n24:"x-gfx",pca:"x-pole",fix:"x-fix"};
for(const w of G.ow)if(!N[O[w.slice(3)]])err.push("object condition with no line: "+w);for(const k in O)if(!G.ow.includes("ow_"+k))err.push("stale condition "+k);
for(const x of GEN.sites){const k=N[x.id]?[x]:Object.values(N).filter(n=>n.script===x.script&&!/^n-/.test(n.id)&&(n.c||[]).includes(x.c[0]));if(k.length!==1)err.push("call site on "+k.length+" lines: "+x.c[0]+" / "+x.script)}
const acts=Object.values(GEN.acts).flat();for(const a of acts)if(N[a.id]!==a)err.push("action with no line "+a.t);if(acts.length!==G.nacts||G.nacts!==73)err.push("action count");
// terrain sites really are spawner / surface objects and the others are not
const B=fs.readFileSync(G.vendor+"data/behavior_data.c","utf8");const under=(id,a)=>{for(const k of(N[a].kids||[]))if(k.id===id||under(id,k.id))return true;return false};
for(const n of Object.values(N))if(n.script){const l=new RegExp("const BehaviorScript "+n.script+"\\[\\] = \\{\\s*(?:\\w+\\([^)]*\\),\\s*)*?BEGIN\\((\\w+)\\)").exec(B)?.[1];const t=/SPAWNER|SURFACE/.test(l);if(!l||t!==under(n.id,"terr"))err.push("list of "+n.script+": "+l)}
if(err.length){console.log(err.join("\n"));process.exit(1)}
fs.writeFileSync(P+"out/refs.json",JSON.stringify({c:[...refs.c],q:[...refs.q]}));
fs.writeFileSync(P+"checks.js","const CHECKS="+JSON.stringify({prem:[...G.prem.map(p=>[p,A[p]]),...X],acts:acts.length,sites:GEN.sites.length,ow:G.ow.length})+";\n");
console.log("ok: nodes",Object.keys(N).length,"assumptions",G.prem.length+X.length,"actions",acts.length,"sites",GEN.sites.length,"object conditions",G.ow.length);

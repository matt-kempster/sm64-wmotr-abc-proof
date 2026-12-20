// All angles are signed 16-bit. A target is a question about an exit,
// never an input to a running replay.
const wrap = h => ((h + 32768) & 65535) - 32768;
const bin = (h, negative) => wrap((h & ~15) + (negative ? 32768 : 0));
function reflect(h, n) {
    const d = Math.abs(wrap(n-h));
    return d >= 10922 && d <= 21845 ? null : wrap(2*n-h);
}
function reverseOrder(order, walls, goal) {
    const need = new Array(order.length + 1);
    need[order.length] = goal;
    for (let j=order.length-1; j>=0; --j) {
        const n = walls[order[j]][0];
        need[j] = reflect(need[j+1], n);
        if (need[j] === null) return {need, block:j};
    }
    return {need, block:-1};
}
// Exact ordinary final domain for any initial facing. Never bridge missing yaws.
function exits(order, walls) {
    const runs = [], normals = order.map(k=>walls[k][0]).reverse();
    outer: for (let h=-32768; h<32768; ++h) {
        let a = h;
        for (const n of normals) {
            a = reflect(a,n);
            if (a===null) continue outer;
        }
        const last = runs[runs.length-1];
        if (last && last[1]===h-1) last[1]=h;
        else runs.push([h,h]);
    }
    return runs;
}
function slide(h, vector) {
    let d = wrap(h-vector);
    if (0<d && d<=16384) d=Math.max(0,d-512);
    else if (-16384<d && d<0) d=Math.min(0,d+512);
    else if (16384<d) d=Math.min(32768,d+512);
    else if (-32768<d && d< -16384) d=Math.max(-32768,d-512);
    return [wrap(vector+d), Math.abs(d)>16384];
}
// Only allow one edit in a gap between required turns, with sign retained.
// Walking and air are upper bounds. Slide also checks arctan-table membership.
function corrections(order, walls, angles, goal, entry, negative) {
    const {need} = reverseOrder(order,walls,goal);
    const rows = [];
    let h=entry;
    for(let j=0;j<order.length;++j) {
        h = reflect(h,walls[order[j]][0]);
        if (h===null || j===order.length-1) break;
        negative = !negative;
        const want=need[j+1];
        if (want==null) continue;
        const delta=wrap(want-h), size=Math.abs(delta);
        if (!size || size>2048) continue;
        const vector=size>512 ? undefined : angles.find(v=>{
            const [out,back]=slide(h,v);
            return out===want && back===negative;
        });
        rows.push({gap:j,delta,negative,vector,airBound:size<=514});
    }
    return rows;
}
// Consecutive sign-reversing deceleration matches only. An unrelated action
// or change in yaw/sign breaks the ordinary chain. Do not merge JP histories.
function history(path, i, walls) {
    const order=[];
    let j=i;
    for (;j>=0;--j) {
        const p=path[j];
        if (p[2]) {
            if (reflect(p[12],walls[p[2]][0])!==p[5]) break;
            order.unshift(p[2]);
        } else if (p[3]!=="decelerating" || p[15]!==p[3] ||
                   p[5]!==p[12] || p[4]*p[14]<=0) break;
    }
    const start=path[j+1];
    return {order,entry:start[12],negative:start[14]<0};
}
function lookup(data, wall, held, kind, speed, yaw, heading, action) {
    const rows=[];
    for(const [name,path] of Object.entries(data.traces)) {
        if (held!=="both" && !name.endsWith("-"+held)) continue;
        for(let i=0;i<path.length;i++) {
            const p=path[i];
            if (wall && !p[1].includes(wall)) continue;
            if (kind==="turn" && !(wall ? p[2]===wall : p[2])) continue;
            if (kind==="change" && p[5]===p[12] && p[6]===p[13] && p[3]===p[15]) continue;
            if (Math.abs(p[4])<speed || (yaw!=null && p[5]!==yaw) ||
                (heading!=null && p[6]!==heading) || (action && p[3]!==action)) continue;
            rows.push({name,i,p});
        }
    }
    return rows;
}
// Count distinct projected exit facings by order and sign. Each corresponds
// to a unique ordinary entry. A correction is a constraint, never a replay.
function options(q, walls, angles, target) {
    const out={total:0,exact:0,walk:0,slide:0,air:0};
    const negative=q.negative!==Boolean(q.order.length%2);
    for(const [lo,hi] of q.observed) for(let h=lo;h<=hi;h++) {
        out.total++;
        const error=Math.abs(wrap(target-h));
        if (error===0) {out.exact++; continue}
        if (error>2048) continue;
        const start=reverseOrder(q.order,walls,h);
        if (start.block>=0) throw Error("Unexpected glancing projection");
        const gaps=corrections(q.order,walls,angles,target,start.need[0],negative);
        if (gaps.some(e=>e.negative)) out.walk++;
        if (gaps.some(e=>e.vector!=null)) out.slide++;
        if (gaps.some(e=>e.airBound)) out.air++;
    }
    return out;
}
if (typeof module!=="undefined") module.exports = {wrap,bin,reflect,reverseOrder,exits,slide,corrections,history,lookup,options};

// Conditional position limits for repeated returns to the east end of 982.
// Inputs are static PSS tables and archived measurements, no game state.
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const f = Math.fround;
function read(file) {
    return fs.readFileSync(path.join(__dirname, file), 'utf8').trim().split(/\r?\n/);
}
const mesh = read('../../build/t11-static/surfaces').map(l => l.split(' ').map(Number));
const trig = read('../../build/t11-static/trig_tables.inc.c').join('\n');
const arc = trig.split('gArctanTable[] = {')[1].split('}')[0].split(',').map(Number);
const sine = trig.split('gSineTable[] = {')[1].split('}')[0].split(',')
    .map(v => f(parseFloat(v)));
assert.equal(sine.length,5120);
assert.equal(arc.length, 1025);
assert(arc.every((n,i) => !i || n >= arc[i-1]));
const tri = mesh.find(t => t[0] === 982);
const wall = mesh.find(t => t[0] === 768);
assert.deepEqual(wall.slice(1, 5), [0, 0, -1, -1778]);
const z = wall[4] - 50;
const points = [5, 8, 11].map(i => [tri[i], tri[i+2]]);
const columns = new Map();
// Integer triangle tests and height of this specific support in find_floor_from_list.
for (let x = Math.min(...points.map(p => p[0])); x <= Math.max(...points.map(p => p[0])); x++) {
    if (!points.every(([a, b], i) => {
        const [c, d] = points[(i+1)%3];
        return (b-z)*(c-a) >= (a-x)*(d-b);
    })) continue;
    columns.set(x, f(-f(f(f(x*tri[1]) + f(z*tri[3])) + tri[4])/tri[2]));
}
const first = Math.min(...columns.keys()), edge = Math.max(...columns.keys());
assert.deepEqual([first, edge, columns.size], [-5837, -5742, 96]);
const top = columns.get(edge), increments = new Set();
for (let x = first+1; x <= edge; x++) {
    increments.add((columns.get(x) - columns.get(x-1))*4096);
}
assert.deepEqual(increments, new Set([4, 5, 6]));
assert.equal(top, -3925.2431640625);
console.log('982 at Z', z, 'columns', first, 'through', edge, 'rise per column', increments, '/ 4096');
console.log('Zero vertical speed at Y', top, 'requires first-update landing X in', '('+(edge-1)+', '+edge+']');

// Oblique982.combine_bounds, intermediate J, incl. speed_err's squared error.
// For |t| >= k/1000 the upper bound on lim * 10^7 is 4011250000 - 35 k².
// Test an exact rational cutoff. All lim bounds here are positive.
function envelope(speedMillionths) {
    const r = BigInt(speedMillionths)*10n;
    let k = 1n;
    while ((4011250000n - 35n*k*k)**2n + 25000000000000n >= r*r) k++;
    assert(k <= 1000n);
    // Each upper endpoint is rounded monotonically in game order. A negative
    // t cannot enlarge X. Allow x_in = 0, m = 1, old = 401, new = 300,
    // nonpositive slope X and loss <= 1. These independent bounds are loose.
    const t = f(Number(k)/1000 + 1e-7);
    assert(t*1000 >= Number(k));
    const a = f(f((400 + 1/4096)*t)*f(0.05));
    const vx = f(f(401*a)/300);
    const over = f(edge + f(tri[2]*f(vx/4))) - edge;
    // In the +Z branch, the speed squared error leaves vz > 399.
    assert(speedMillionths >= 400000000 && vx <= 16 && 400**2 - 1/4 - 16**2 > 399**2);
    const i = Math.trunc(f(f(vx/399)*1024 + 0.5));
    return {speed: speedMillionths/1e6, sineBelow: Number(k)/1000, vx, over, yaw:arc[i]};
}
const limits = [400000000, 400500000, 400849000, 401000000, 401100000, 401120727].map(envelope);
for (const l of limits) console.log('Speed >=', l.speed, '|sine| <', l.sineBelow,
    'X speed <=', l.vx, 'overshoot <=', l.over, 'slide yaw at +Z <=', l.yaw);
assert(limits.at(-1).vx < 0.99);
assert.equal(limits.at(-1).over, 0.24560546875);
assert.equal(limits[0].yaw, 397);
assert.equal(limits.at(-1).yaw, 31);

// Expect floor 982 at each indicated landing, and use air/ground X increments
// to recover the final crossing quarter directly from the measured points.
function trace(name) {
    const [header, ...lines] = read('../'+name+'/observations.csv');
    const keys = header.split(',');
    const rows = new Map();
    for (const line of lines) {
        const fields = line.split(',');
        const row = Object.fromEntries(keys.map((key,i) => [key,fields[i]]));
        if (row.history === 'held') continue; // Sparse opening-only rows.
        rows.set(+row.sample,row);
    }
    return rows;
}
function check(rows, i) {
    const air = rows.get(i-1), landed = rows.get(i), out = rows.get(i+1);
    assert.deepEqual([air.action, landed.action, out.action], ['0100088c','04000471','0100088c']);
    assert.deepEqual([+air.z, +landed.z, +out.z, +air.vy, +out.vy], [z,z,z,0,0]);
    assert.deepEqual([+air.y, +landed.y, +out.y, +landed.floor], [top,top,top,982]);
    assert(+air.x > edge && +landed.vx < 0 && +out.vx > 0);
    let x = +air.x, qa = 0, qg = 0;
    do {
        x = f(x + f(landed.vx/4));
        assert(++qa <= 4);
    } while (x > edge);
    assert.equal(x, +landed.x);
    assert.equal(columns.get(Math.trunc(x)), top);
    do {
        x = f(x + f(tri[2]*f(out.vx/4)));
        assert(++qg <= 4);
    } while (x <= edge);
    assert.equal(x, +out.x);
    for (const l of limits) if (-out.forward >= l.speed) {
        assert(+out.vx <= l.vx && x-edge <= l.over);
        assert(+out.vz > 399 && +out.slide_yaw >= 0 && +out.slide_yaw <= l.yaw);
        assert.equal(+out.slide_yaw, arc[Math.trunc(f(f(out.vx/out.vz)*1024 + 0.5))]);
        assert.equal(+out.face_yaw, +out.slide_yaw - 32768);
    }
    console.log('Landing', i, 'air quarter', qa, 'next takeoff quarter', qg, 'overshoot', x-edge);
}
const main = trace('east-charge'), side = trace('oblique-982');
for (const i of [917, 3581, 3583]) check(main, i);
for (const i of [3581, 3583, 3590, 3592, 3594, 3596, 3598, 3600]) check(side, i);
// The delayed return leaves the invariant before landing on a lower column.
for (const i of [3585,3586]) {
    const s = side.get(i);
    assert.equal(+s.floor_height, columns.get(Math.trunc(+s.x)));
}
assert.equal(+side.get(3585).y - side.get(3585).floor_height, 18/4096);
assert.equal(+side.get(3586).y, top - 5/4096);
console.log('Delayed return clears the floor by 18/4096 then lands 5/4096 below the top.');

// First air quarter only. No other horizontal correction before the
// upper probe. Each edge expression is monotone separately in X, Y,
// including the rounded products. Its minimum is attained at a corner.
const vertices = [5, 8, 11].map(i => [wall[i],wall[i+1]]);
const cell = x => (Math.trunc(x)+8192)>>10;
function margins(x,y) {
    return vertices.map(([a,b],i) => {
        const [c,d] = vertices[(i+1)%3];
        return f(f(f(b-y)*(c-a)) - f(f(a-x)*(d-b)));
    });
}
const xRange = [f(edge - f(401/4)), f(-5700 + f(401/4))];
assert.deepEqual(xRange.map(cell),[2,2]);
assert.deepEqual([z, z+100, wall[4]].map(cell),[6,6,6]);
assert(vertices.some(([x]) => cell(x)===2));
let least = Infinity;
for (const x of xRange) for (const y of [-4000,-3900]) for (const h of [30,150]) {
    const heights = vertices.map(p=>p[1]);
    assert(y+h >= Math.min(...heights)-5 && y+h <= Math.max(...heights)+5);
    least = Math.min(least,...margins(x,y+h));
}
assert(least>0);
console.log('768 projection covers probe X',xRange,'Y -3970 to -3750, minimum determinant',least);

// Test all static walls without pruning by collision cell or surface type.
// Each radius test keeps the original query coordinates for every triangle.
function staticWalls(x,y,w,r) {
    return mesh.filter(t => {
        if (Math.abs(t[2])>0.01) return false;
        const d = f(f(f(f(x*t[1])+f(y*t[2]))+f(w*t[3]))+t[4]);
        if (Math.abs(d)>r) return false;
        const alongX = Math.abs(t[1])>0.707;
        const points = [5,8,11].map(k => [alongX ? -t[k+2] : t[k],t[k+1]]);
        const sign = Math.sign(alongX ? t[1] : t[3]), u = alongX ? -w : x;
        return points.every(([a,b],k) => {
            const [c,e] = points[(k+1)%3];
            return sign*f(f(f(b-y)*(c-a))-f(f(a-u)*(e-b))) <= 0;
        });
    }).map(t=>t[0]);
}

// Reconstruct the two ground quarters on 3584 from the preceding landing.
// The east-charge trace agrees through 3584. The inherited-A near pass uses
// a different stick on 3585, so read that continuation from skip-1008.
function wallTakeoff() {
    const start = main.get(3583), out = main.get(3584);
    const bin = (a,b) => arc[Math.trunc(f(f(a/b)*1024+0.5))];
    const length = (a,b) => f(Math.sqrt(f(f(a*a)+f(b*b))));
    const slope = -bin(-tri[1],tri[3]);
    assert.equal(slope, -102);
    assert.equal(slope - start.face_yaw, 32656);
    // (+8,-128) after the dead zone. Camera yaw zero, full stick, very slippery.
    const scale = f(64/length(2,-122));
    const intended = bin(f(2*scale),f(122*scale));
    assert.equal(intended,173);
    const i = ((intended-start.slide_yaw)&65535)>>4, j = (slope&65535)>>4;
    const loss = f(f(sine[i+1024]*f(0.02))+f(0.98));
    const u = f(+start.vx+f(f(start.vz*sine[i])*f(0.05)));
    const v = f(+start.vz-f(f(u*sine[i])*f(0.05)));
    const old = length(+start.vx,+start.vz), turned = length(u,v);
    const accel = f(10*length(tri[1],tri[3]));
    const move = (a,k) => f(f(f(f(a*old)/turned)+f(accel*sine[k]))*loss);
    const vx = move(u,j), vz = move(v,j+1024);
    assert.deepEqual([vx,vz,-length(vx,vz),bin(vx,vz)],
        [+out.vx,+out.vz,+out.forward,+out.slide_yaw]);
    assert.equal(wall[4] - start.z, 50); // initial upper probe moves nothing
    assert.deepEqual(staticWalls(+start.x,f(top+60),z,50),[768]);
    assert.deepEqual(staticWalls(+start.x,f(top+30),z,24),[]);
    assert.deepEqual([out.vx,out.vz].map(v => f(f(v*100)/-out.forward)),
        [0.027591386809945107,99.99999237060547]);
    let x = +start.x;
    for (const expected of [[982,1653],[1653]]) {
        x = f(x + f(tri[2]*f(out.vx/4)));
        const probe = f(z + f(tri[2]*f(out.vz/4))), offset = f(wall[4]-probe);
        assert.equal(offset,-49.6475830078125); // misses radius 24, hits 50
        assert.deepEqual(staticWalls(x,f(top+30),probe,24),[]);
        assert.deepEqual(staticWalls(x,f(top+60),probe,50),[768]);
        assert(margins(x,f(top+60)).every(m => m > 0));
        assert.equal(f(probe-f(50-offset)), z);
        const ix = Math.trunc(x), floors = [], ceilings = [];
        for (const t of mesh) {
            if (Math.abs(t[2]) <= 0.01) continue;
            const p = [5,8,11].map(j => [t[j],t[j+2]]);
            if (!p.every(([a,b],j) => {
                const [c,d] = p[(j+1)%3];
                return Math.sign(t[2])*((b-z)*(c-a)-(a-ix)*(d-b)) >= 0;
            })) continue;
            const h = f(-f(f(f(ix*t[1])+f(z*t[3]))+t[4])/t[2]);
            if (t[2] < 0) ceilings.push(h);
            else if (Math.trunc(top) >= f(h-78)) floors.push(t);
        }
        floors.sort((a,b) => b[6]-a[6]); // first vertex height
        assert.deepEqual(floors.map(t => t[0]),expected);
        assert.deepEqual(ceilings,[ix === -5742 ? 4337.0400390625 : 4337.01513671875]);
        console.log('3584 ground X',x,'Z',probe,'to',z,'first static floor',floors[0][0]);
    }
    assert.equal(x,+out.x);
    const [header, row] = read('../skip-1008/observations.csv');
    const values = row.split(',');
    const next = Object.fromEntries(header.split(',').map((k,i) => [k,values[i]]));
    assert.deepEqual([next.trial,+next.sample,next.action],['controller',3585,'0100088c']);
    // update_air_without_turn with (-15,-120), camera 0, facing -32768.
    assert.equal(+out.face_yaw,-32768);
    const strength = f(64/length(-9,-114));
    const angle = -bin(f(9*strength),f(114*strength));
    const k = (angle-out.face_yaw)>>4;
    const air = f(f(f(-length(vx,vz)+f(0.35))+f(1.5*sine[k+1024]))+2);
    const airX = f(-10*sine[k]), airZ = -air;
    assert.deepEqual([air,airX,airZ],[+next.speed,+next.vx,+next.vz]);
    assert.equal(f(z+f(airZ/4)),-1727.9334716796875);
    let px = x, pz = z;
    for (let q=1; q<=4; ++q) {
        px = f(px+f(airX/4));
        pz = f(pz+f(airZ/4));
        for (const h of [150,30]) assert.deepEqual(staticWalls(px,f(top+h),pz,50),[]);
    }
    assert.deepEqual([px,pz],[+next.x,+next.z]);
    const travel = Math.hypot(px-x,pz-z);
    assert(travel>400);
    console.log('3585 intended yaw',angle,'freefall speed',air,'horizontal travel',travel);
}
wallTakeoff();

// Ordinary westward returns which align facing exactly opposite the
// outgoing slide. Lower speeds are covered by DelayedWindow.exit_window.
// Q is a fixed-point scale. A binary32 significand times 5^12 has at most
// 52 bits, so sine*1e12 below is exact. Positive quantities only.
const Q = 1000000000000n;
const up = (a,b) => (a*b+Q-1n)/Q;
const down = (a,b) => a*b/Q;
// The normalized strength of the stick lies in [0,1]. Rounding a
// scaled binary32 coefficient cannot increase its magnitude beyond
// that of the original table value. Check the joint budget on all bins.
for (let i=0; i<4096; i++) {
    const upper = x => BigInt(Math.ceil(Math.abs(x)*Number(Q)));
    const a = upper(sine[i]), b = upper(sine[i+1024]);
    assert(a<=Q && b<=Q && up(a,a)+up(b,b)<=1000001000000n);
}
console.log('All 4096 angle bins meet the joint control squared norm limit.');
let highest = 0n, closest, tested = 0;
for (let lo = 400938; lo < 401126; lo++) {
    const maxBin = envelope(lo*1000).yaw >> 4;
    const b = BigInt(lo+1)*1000000000n - 849700000000n;
    for (let j=0;j<=maxBin;j++) {
        const sin = -sine[2048+j], cos = -sine[3072+j];
        assert(sin>=0 && sin<=1 && cos>0 && cos<=1);
        assert(sin===sine[j] && cos===sine[j+1024]);
        const hi = BigInt(Math.ceil(sin*Number(Q))), low = BigInt(Math.floor(sin*Number(Q)));
        const co = BigInt(Math.ceil(cos*Number(Q)));
        // At positive X speed >=8.45 we need -side >= m. The same
        // sideways term reduces Z and costs longitudinal velocity.
        const m = 8450000000000n - up(b,hi) - 200000000n;
        assert(m>62000000n);
        const t = (m - 62000000n)/10n; // 0.000062 > 1/16384
        const cost = down(750000000000n, down(t,t));
        const vz = up(b-cost,co) - down(m,low) + 200000000n;
        if (vz > highest) { highest = vz; closest = [lo,j]; }
        tested++;
    }
}
assert(highest < 400000000000000n);
console.log('At air X >= 8.45:',tested,'speed/heading bins, Z <=',Number(highest)/Number(Q),
    'at lower speed in thousandths and sine index',closest);
// The opposite direction needs side >= 8.45 - 0.0002 since the
// longitudinal term contributes nonnegative X. Hence t >= 0.8449.
const yawCap = envelope(400849000).yaw;
for (let j=0; j<=(yawCap>>4); j++) {
    assert(sine[2048+j]<=0 && sine[2048+j]>=-0.01841);
    assert(sine[3072+j]<=0 && sine[3072+j]>=-1);
}
const west = 400276300000000n - down(750000000000n,down(844900000000n,844900000000n))
    + up(10001000000000n,18410000000n) + 200000000n;
assert(west < 399926000000000n);
console.log('At air X <= -8.45: Z <=',Number(west)/Number(Q));

// Independent controls for the two combined lines. Read the observed
// columns preceding the list-valued fields. No new replay is required.
function checkCombined(name,launch) {
    const [header, ...lines] = read('../../build/paired-982/'+name+'.csv');
    const keys = header.split(',');
    const rows = new Map();
    for (const l of lines) {
        const fields = l.split(',');
        const row = Object.fromEntries(keys.slice(0,keys.indexOf('pushes')).map((key,i)=>[key,fields[i]]));
        rows.set(+row.sample,row);
    }
    for (const i of [4061,launch]) {
        const from=rows.get(i), air=rows.get(i+1);
        assert(+from.x>edge && +from.x<=-5700 && +from.y>=-4000 && +from.y<=-3900);
        assert(+from.z===z && +from.vy===0 && +from.yaw===+from.slide-32768);
        const qx=f(+from.x + f(air.vx/4)), qz=f(z + f(air.vz/4));
        assert(Math.abs(+air.vx)<=401 && Math.min(...margins(qx,f(+from.y+150)))>0);
        const hit=Math.abs(f(-qz+wall[4]))<=50;
        assert.equal(hit, i===4061);
        if (hit) {
            assert(+air.z===z && +air.vz<399.955 && -from.speed<400.678);
        } else {
            assert(-from.speed>400.849 && +air.vz>400+1/4096);
            assert(Math.hypot(+air.vx,+air.vz)<-from.speed-0.849);
            assert(+air.vx<8.45 && +from.vx<=envelope(400849000).vx);
            if (name==='wide') assert(-from.speed<=400.875428 && +air.vx<4.577);
        }
        console.log(name,i,'movement X',from.vx,'stored X',from.sx,
            'air X',air.vx,'Z',air.vz,'query Z',qz,'inside 768 slab',hit);
    }
}
if (process.argv.includes('--combined')) {
    checkCombined('delayed',4075);
    checkCombined('wide',4077);
}

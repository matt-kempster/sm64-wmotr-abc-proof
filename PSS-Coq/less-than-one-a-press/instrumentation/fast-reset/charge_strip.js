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
const limits = [400000000, 400500000, 401000000, 401100000, 401120727].map(envelope);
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

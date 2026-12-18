// Prepared static JP screen, after an assumed 1135/1136 turn.
// Run with Node after generating docs/wall-orders.py. The input is a grid
// of supplied points on the offset plane. No controller access is assumed.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const page = path.resolve(__dirname, "../../../../../build/pss-tyler/wall-orders.html");
const html = fs.readFileSync(page, "utf8");
const code = html.match(/<script>([\s\S]+?)<\/script>/)[1];
const fields = Object.fromEntries(Array.from(html.matchAll(/ id="([^"]+)"/g), ([,id]) => [id, {value:""}]));
const {planner, mesh, records} = Function("document", "setTimeout", code + ";return {planner,mesh,records};")(
  {getElementById:k=>fields[k]}, ()=>{});
const step = planner.stepGround, f = Math.fround;
const reference = records.cases.find(r => r.name === "5057-1130");

// Cross-check the unmodified calculator on the known assisted row.
const real = {...reference.turns[0]};
for (let i = 1; i < reference.turns.length; ++i) {
  const target = reference.turns[i];
  let turn;
  for (let n = reference.turns[i-1].sample; n < target.sample; ++n) {
    turn = step(real);
    assert.equal(turn, n + 1 === target.sample ? target.wall : 0);
  }
  for (const k of ["x","y","z","floor","speed","yaw"]) assert.equal(real[k], target[k], k);
}

// Query the *uncorrected* point first. The setup of stepGround can push
// Mario before its own floor query, especially near the ends of this wall.
// All triangles are available. Use integer XZ containment, priority by first
// vertex Y, and Float32 floor evaluation as in docs/wall-ground.js.
const floors = Object.keys(mesh).map(Number).filter(k => mesh[k][1] > 0.01)
  .sort((a,b) => mesh[b][4][0][1] - mesh[a][4][0][1]);
function ground(x, y, z) {
  x = Math.trunc(x);
  z = Math.trunc(z);
  for (const floor of floors) {
    const [a,b,c,d,v] = mesh[floor];
    if (!v.every(([u,,w],i) => {
      const [X,,Z] = v[(i+1)%3];
      return (Z-w)*(x-u) - (X-u)*(z-w) >= 0;
    })) continue;
    const height = f(-f(f(f(a*x)+f(c*z))+d) / b);
    if (Math.trunc(y) >= f(height-78)) return {floor, y:height};
  }
  throw Error("Missing road at " + [x,z]);
}

function starts() {
  const [nx,,nz,b] = mesh[1135], [fx,fy,fz,d] = mesh[1414];
  assert.deepEqual(mesh[1136].slice(0,4), mesh[1135].slice(0,4));
  const points = [], counts = {};
  let shifted = 0, worstHeight = 0;
  for (let x = -6564; x <= -5756; x += 2) {
    const z = f((50 - b - nx*x) / nz);
    // The 1414 plane only seeds the vertical query. Use the actual local
    // road height for every point, including the other four triangles.
    const seed = f(-(fx*x + fz*Math.trunc(z) + d) / fy);
    const {floor, y} = ground(x, seed, z);
    worstHeight = Math.max(worstHeight, Math.abs(y-seed));
    counts[floor] = (counts[floor] || 0) + 1;
    let drift;
    step({x,y,z,speed:354,yaw:14384}, null, e => {
      if (e.kind !== "floor" || e.quarter !== 0) return;
      assert.deepEqual(ground(e.x,y,e.z), {floor:e.floor, y:e.height});
      drift = Math.hypot(e.x-x,e.z-z);
    });
    assert(Number.isFinite(drift));
    if (drift > 0.01) shifted++;
    points.push({x,y,z,floor,drift});
  }
  console.log("Supplied points", points.length, counts, {shifted,worstHeight});
  return points;
}

// At initial facing h, 1135/1136 leaves 15514-h and 1008/1009
// leaves 1532+h. Via 1205,1014,1201 the next facing is 20904-h.
// Via 1200 alone it is 21564-h. To enter 1191/1192 at 19744..19808
// requires h in 1096..1160 or 1756..1820 respectively.
function screen(points, low) {
  const summary = {};
  const v = {};
  const isLong = low === 1096;
  let checked = 0;
  const chain = isLong ? [[1008,1009],[1195,1205],[1014],[1201,1202],[1191,1192]]
                       : [[1008,1009],[1199,1200],[1191,1192]];
  function record(key, p, speed) {
    const r = summary[key] ??= {n:0, minX:Infinity, maxX:-Infinity, minV:Infinity, maxV:-Infinity, shifted:0};
    r.n++;
    r.minX = Math.min(r.minX, p.x);
    r.maxX = Math.max(r.maxX, p.x);
    r.minV = Math.min(r.minV, speed);
    r.maxV = Math.max(r.maxV, speed);
    if (p.drift > 0.01) r.shifted++;
  }

  let nearest = null;
  const target = reference.end;
  for (const p of points) for (let speed = 318; speed <= 359; ++speed) {
    for (let h = low; h <= low + 64; ++h) {
      ++checked;
      Object.assign(v, p);
      v.speed = speed;
      v.yaw = 15514 - h;
      let k = 0;
      for (let t = 1; t <= 44; ++t) {
        const wall = step(v);
        if (wall < 0) break;
        if (!wall) continue;
        if (k === 1) record("then " + wall, p, speed);
        if (!chain[k].includes(wall)) break;
        record("turn " + wall, p, speed);
        ++k;
        if (k !== chain.length) continue;
        assert.equal(v.yaw, h - (isLong ? 33174 : 33834));
        record("complete", p, speed);
        const distance = Math.hypot(v.x-target.x, v.z-target.z);
        if (!nearest || distance < nearest.distance)
          nearest = {distance, h, start:{...p,speed,yaw:15514-h}, steps:t, end:{...v}};
        break;
      }
    }
  }
  assert.equal(checked, 1105650);
  console.log("Incoming yaw", low, low + 64, "trials", checked);
  console.table(summary);
  console.log("Closest XZ to row 5057 at 1191/1192", nearest);
  return summary;
}
const points = starts();
const long = screen(points, 1096), short = screen(points, 1756);
assert.deepEqual([long["turn 1009"].n, long["turn 1008"].n, long["then 1200"].n],
                 [285958, 6702, 285758]);
assert.deepEqual(long["then 1205"],
                 {n:6902,minX:-6028,maxX:-5894,minV:341,maxV:354,shifted:0});
assert.equal(long.complete.n, 6592);
assert.deepEqual([short["turn 1009"].n, short["then 1205"].n, short["then 1204"].n],
                 [3354, 2375, 979]);
assert.equal(short.complete, undefined);

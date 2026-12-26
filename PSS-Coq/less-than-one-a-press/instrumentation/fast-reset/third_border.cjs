'use strict';
// Run from the workspace root with Node and Python 3 on PATH.
// These are supplied first-person deceleration states, not a controller route.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {execFileSync} = require('node:child_process');
const docs = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/docs';
const data = execFileSync(process.env.PYTHON || 'python', ['-B', '-c', `
import csv, json, wall_geometry as geometry
with open('wall-ranges.csv') as f:
    rows = {int(r['wall']): [int(r['normal'])] for r in csv.DictReader(f)}
print(json.dumps([geometry.read_mesh(), rows, geometry.read_sines()]))
`], {cwd: docs, encoding: 'utf8'});
const [mesh, rows, sines] = JSON.parse(data);
const makeGround = Function(fs.readFileSync(docs + '/wall-ground.js', 'utf8') + '\nreturn makeGround')();
const step = makeGround(mesh, rows, sines);

function trace(m) {
  const events = [];
  const result = step(m, [], e => events.push(e));
  return {result, state: {...m}, events};
}

const x = 1573.1923828125;
const ulp = 1 / 8192;
const start = {x, y: -1867.07568359375, z: -2029.5517578125, speed: 301, yaw: -4196};
const trials = [-ulp, 0, ulp].map(dx => trace({...start, x: x + dx}));
assert.deepEqual(trials.map(t => t.result), [-1, 1690, 0]);
assert.deepEqual(trials.map(t => t.state.floor), [1653, 1220, 1220]);
assert.deepEqual(trials.map(t => t.events.filter(e => e.ids).map(e => e.ids)), [[[1690]], [[1690]], []]);
const edge = trials[1].state;
assert.deepEqual(edge, {x: 1456, y: -1841.13427734375, z: -1769, speed: -300, yaw: 4196, floor: 1220});
const next = trace({...edge});
assert.equal(next.result, -1);
assert.equal(next.events.at(-1).quarter, 1);
for (const t of [...trials, next]) console.log(JSON.stringify(t));

// Take all headings that pass the two ordinary guards. Supply each third
// reflection at the same edge and test just the next ground update.
const wrap = n => (n << 16) >> 16;
function turn(wall, yaw) {
  const normal = rows[wall][0];
  const d = Math.abs(wrap(normal - yaw));
  if (d >= 0x2aaa && d <= 0x5555) return null;
  return wrap(2 * normal - yaw);
}
for (const sign of [1, -1]) {
  const exits = [];
  for (let a = -32768; a < 32768; a++) {
    if (wrap((a & ~15) + (sign < 0 ? 32768 : 0)) <= 16384) continue;
    const b = turn(1193, a);
    if (b === null) continue;
    const c = turn(1188, b);
    if (c === null) continue;
    const exit = turn(1690, c);
    assert.notEqual(exit, null);
    exits.push(exit);
  }
  assert.equal(exits.length, 1956);
  for (const magnitude of [240, 288, 300, 315, 350, 400]) {
    const xs = [];
    for (const yaw of exits) {
      const t = trace({...edge, yaw, speed: -sign * magnitude});
      assert.equal(t.result, -1);
      assert.equal(t.events.at(-1).quarter, 1);
      assert.equal(t.state.floor, 1653);
      xs.push(t.state.x);
    }
    console.log({sign, magnitude, firstQuarterDrops: xs.length, xRange: [Math.min(...xs), Math.max(...xs)]});
  }
}

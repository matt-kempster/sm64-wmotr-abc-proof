// Port of instrumentation/late-1042/search/motion.h for a static PSS road.
// The caller supplies the current signed speed and facing during ordinary
// first-person deceleration. Stop on a negative result. This code does not
// simulate the camera, controller, action changes, airborne steps or objects.
function makeGround(mesh, rows, sines) {
  const f = Math.fround;
  const signed = n => (n << 16) >> 16;
  const inRange = n => n > -8192 && n < 8192;
  const cell = n => (n + 8192) >> 7;
  const box = (x, z) => cell(x) + 128 * cell(z);
  const floors = Array.from({length: 128 * 128}, () => []);
  const walls = Array.from({length: 128 * 128}, () => []);

  // Keep source order within each wall list and on ties in floor height.
  // Each 128-unit bin also respects the source game's 1024-unit partitions.
  for (const [key, [nx, ny, nz, offset, v]] of Object.entries(mesh)) {
    if (ny < -0.01) continue;
    const id = Number(key), isFloor = ny > 0.01;
    const projectZ = Math.abs(nx) > 0.707;
    const positive = (projectZ ? nx : nz) > 0;
    const u = v.map(p => projectZ ? -p[2] : p[0]);
    const y = v.map(p => p[1]);
    const dx = [], dz = [], cross = [], du = [], dy = [];
    for (let i = 0; i < 3; ++i) {
      const j = (i + 1) % 3;
      dx.push(v[j][0] - v[i][0]);
      dz.push(v[j][2] - v[i][2]);
      cross.push(v[i][2] * dx[i] - v[i][0] * dz[i]);
      du.push(u[j] - u[i]);
      dy.push(y[j] - y[i]);
    }
    const tri = {id, nx, ny, nz, offset, projectZ, positive, u, y, dx, dz, cross, du, dy,
                 low: Math.min(...y) - 5, high: Math.max(...y) + 5};
    const xs = v.map(p => p[0]), zs = v.map(p => p[2]);
    const x0 = Math.min(...xs), x1 = Math.max(...xs);
    const z0 = Math.min(...zs), z1 = Math.max(...zs);
    const pad = isFloor ? 0 : 80;
    for (let i = Math.max(0, cell(x0 - pad)); i <= Math.min(127, cell(x1 + pad)); ++i) {
      if ((i >> 3) < ((x0 - 50 + 8192) >> 10) || (i >> 3) > ((x1 + 49 + 8192) >> 10)) continue;
      for (let j = Math.max(0, cell(z0 - pad)); j <= Math.min(127, cell(z1 + pad)); ++j) {
        if ((j >> 3) < ((z0 - 50 + 8192) >> 10) || (j >> 3) > ((z1 + 49 + 8192) >> 10)) continue;
        const k = i + 128 * j;
        if (isFloor) {
          floors[k].push(tri);
        } else {
          const cx = 128 * i - 8128, cz = 128 * j - 8128;
          if (ny === 0 && Math.abs(f(f(f(nx * cx) + f(nz * cz)) + offset)) > 144) continue;
          walls[k].push(tri);
        }
      }
    }
  }
  for (const list of floors) list.sort((a, b) => b.y[0] - a.y[0]);

  // Reuse the quarter-step position and floor result across calls.
  const probe = {x: 0, z: 0};
  let height = 0;
  function floorAt(x, y, z) {
    const xp = Math.trunc(x), yp = Math.trunc(y), zp = Math.trunc(z);
    if (!inRange(xp) || !inRange(zp)) return null;
    candidates: for (const t of floors[box(xp, zp)]) {
      for (let i = 0; i < 3; ++i) {
        if (t.cross[i] + t.dz[i] * xp - t.dx[i] * zp < 0) continue candidates;
      }
      const dot = f(f(xp * t.nx) + f(zp * t.nz));
      const h = f(-f(dot + t.offset) / t.ny);
      if (yp < f(h - 78)) continue;
      height = h;
      return t;
    }
    return null;
  }

  function push(pos, y, radius, contacts, observe, quarter) {
    // All candidates see the same input point. Accumulate displacements
    // separately, even for pushes beyond the four remembered by the game.
    const x = pos.x, z = pos.z;
    const xp = Math.trunc(x), zp = Math.trunc(z);
    if (!inRange(xp) || !inRange(zp)) return 0;
    let count = 0, wall = 0, ids;
    candidates: for (const t of walls[box(xp, zp)]) {
      if (y < t.low || y > t.high) continue;
      const dot = f(f(f(t.nx * x) + f(t.ny * y)) + f(t.nz * z));
      const distance = f(dot + t.offset);
      if (Math.abs(distance) > radius) continue;
      const p = t.projectZ ? -z : x;
      for (let i = 0; i < 3; ++i) {
        const a = f(f(t.y[i] - y) * t.du[i]);
        const b = f(f(t.u[i] - p) * t.dy[i]);
        if (t.positive ? a > b : a < b) continue candidates;
      }
      if (contacts) contacts.push(t.id);
      if (observe) (ids ||= []).push(t.id);
      const d = f(radius - distance);
      pos.x = f(pos.x + f(t.nx * d));
      pos.z = f(pos.z + f(t.nz * d));
      if (++count <= 4) wall = t.id;
    }
    if (ids) observe({kind:"push", quarter, radius, y, ids, wall,
                      rawX:x, rawZ:z, x:pos.x, z:pos.z});
    return wall;
  }

  // Return the deciding turning wall, 0 for coasting or glancing,
  // -1 for a drop, -2 for missing floor, -3 for an unsupported turn.
  // The optional observer receives nonempty queries separately, then the
  // floor result after both radii. Quarter 0 is setup, 1–4 are movement.
  // A floor below a drop is queried but Mario does not land on it here.
  return function step(state, contacts, observe) {
    // Typed decimal starting points enter the same binary32 fields as a
    // replayed state. Subsequent steps already have this precision.
    state.x = f(state.x);
    state.y = f(state.y);
    state.z = f(state.z);
    state.speed = f(state.speed);
    // The JP FLT_WALL_PUSH log covers the four movement queries only.
    // Apply both initial position corrections without adding to that log.
    push(state, f(state.y + 60), 50, null, observe, 0);
    push(state, f(state.y + 30), 24, null, observe, 0);
    let floor = floorAt(state.x, state.y, state.z);
    if (observe) observe({kind:"floor", quarter:0, x:state.x, y:state.y, z:state.z,
                          floor:floor?.id, height:floor ? height : null, drop:false});
    if (!floor) return -2;
    state.speed = f(state.speed + (state.speed < 0 ? 1 : -1));
    const i = (state.yaw & 65535) >> 4;
    const vx = f(f(state.speed * sines[i]) * 0.25);
    const vz = f(f(state.speed * sines[(i + 1024) & 4095]) * 0.25);
    let wall = 0;
    for (let q = 0; q < 4; ++q) {
      probe.x = f(state.x + f(floor.ny * vx));
      probe.z = f(state.z + f(floor.ny * vz));
      push(probe, f(state.y + 30), 24, contacts, observe, q+1);
      wall = push(probe, f(state.y + 60), 50, contacts, observe, q+1);
      floor = floorAt(probe.x, state.y, probe.z);
      const drop = !!floor && state.y > f(height + 100);
      if (observe) observe({kind:"floor", quarter:q+1, x:probe.x, y:state.y, z:probe.z,
                            floor:floor?.id, height:floor ? height : null, drop});
      if (!floor) return -2;
      state.x = probe.x;
      state.z = probe.z;
      state.floor = floor.id;
      if (drop) return -1;
      state.y = height;
    }
    if (!wall) return 0;
    const normal = rows[wall][0];
    const incidence = Math.abs(signed(normal - state.yaw));
    if (incidence >= 0x2aaa && incidence <= 0x5555) return 0;
    if (state.floor >= 1781) return -3;
    state.yaw = signed(2 * normal - state.yaw);
    state.speed = -state.speed;
    return wall;
  };
}
if(typeof module!=="undefined"&&module.exports)module.exports=makeGround;

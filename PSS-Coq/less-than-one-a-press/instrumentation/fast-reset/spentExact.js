// Invert the supplied pose before movement 31 of direct_tail_jp.py.
// The timer, descent and binary32 Y are exact constraints in this test.
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const read = name => fs.readFileSync(path.join(__dirname, name), 'utf8');
const f = Math.fround;
const bits = new Uint32Array(1);
const real = new Float32Array(bits.buffer);
function asFloat(i) { bits[0] = i; return real[0]; }
const xyz = read('../../generated/jp_pss_collision.v');
const data = [...xyz.matchAll(/Init_int16 \(Int\.repr \(?(-?\d+)/g)].map(m => +m[1]);
assert.deepEqual(data.slice(0,2), [64,677]);
const util = read('../../../../SSL-Coq/less-than-one-a-press/generated/jp_math_util.v');
const table = util.split('Definition v_gSineTable :=')[1].split('gvar_readonly')[0];
const trig = [...table.matchAll(/Init_float32 \(Float32\.of_bits \(Int\.repr \(?(-?\d+)/g)]
    .map(m => asFloat(+m[1]));
assert.equal(trig.length,5120);
assert.equal(trig[1024],1);

// Match Plane32.make and Height868.height. The floor query truncates
// positions to integer cells before testing the triangle and its plane.
function plane(id, points) {
    const [[x,y,z],[d,e,g],[u,v,w]] = points;
    const a = f((e-y)*(w-z)-(g-z)*(v-y));
    const b = f((g-z)*(u-x)-(d-x)*(w-z));
    const c = f((d-x)*(v-y)-(e-y)*(u-x));
    const inv = f(1/f(Math.sqrt(f(f(f(a*a)+f(b*b))+f(c*c)))));
    const nx=f(a*inv), ny=f(b*inv), nz=f(c*inv);
    const origin = -f(f(f(nx*x)+f(ny*y))+f(nz*z));
    function height(X,Z) { return f(-f(f(f(X*nx)+f(Z*nz))+origin)/ny); }
    function contains(X,Z) {
        return points.every(([px,,pz],j) => {
            const [qx,,qz] = points[(j+1)%3];
            return (pz-Z)*(qx-px) >= (px-X)*(qz-pz);
        });
    }
    const xs=points.map(p=>p[0]), zs=points.map(p=>p[2]);
    return {id, ny, nz, height, contains, xl:Math.min(...xs), xh:Math.max(...xs),
            zl:Math.min(...zs), zh:Math.max(...zs)};
}
const mesh=[];
let offset=2+3*677;
for (const [group,count] of [[0,968],[10,2],[51,2],[52,2],[118,120],[121,32]]) {
    assert.deepEqual(data.slice(offset,offset+2),[group,count]);
    offset+=2;
    for(let j=0;j<count;j++){
        const i=mesh.length;
        const id=683+i+[968,970,972,974,1094].filter(k=>i>=k).length;
        const points=data.slice(offset,offset+3).map(k=>data.slice(2+3*k,5+3*k));
        mesh.push(plane(id,points));
        offset+=3;
    }
}
assert.equal(mesh.length,1126);
assert.deepEqual(data.slice(offset,offset+2),[65,67]);
const floors=mesh.filter(t=>t.ny>=asFloat(1065098332));
const target={x:f(2181.14306640625),z:f(-2227.62353515625),yaw:-23584,speed:295};

// With no further contacts, quarter-step additions are monotone in Y.
// Integer vertical velocities make each quarter delta exact.
function advance(y, lift, moves) {
    for(let k=0;k<moves;k++){
        const dy=Math.max(-75,lift-4*k)/4;
        for(let q=0;q<4;q++)y=f(y+dy);
    }
    return y;
}
function first(lo,hi,pred) {
    while(lo<hi) {
        const mid=Math.floor((lo+hi)/2);
        if(pred(mid))hi=mid;
        else lo=mid+1;
    }
    return lo;
}
function* cells(goal,i) {
    const after=h=>advance(h,2*i,30-i);
    for(const t of floors) {
        // Reject only if even the bounding rectangle misses the height.
        const corners=[t.xl,t.xh].flatMap(x=>[t.zl,t.zh].map(z=>t.height(x,z)));
        if(after(Math.min(...corners))>goal||after(Math.max(...corners))<goal)continue;
        for(let x=t.xl;x<=t.xh;x++) {
            // For a fixed X the rounded floor height is monotone in Z.
            const sense=t.nz>0?-1:1;
            const compare=z=>sense*(after(t.height(x,z))-goal);
            const lo=first(t.zl,t.zh+1,z=>compare(z)>=0);
            const hi=first(lo,t.zh+1,z=>compare(z)>0);
            for(let z=lo;z<hi;z++)if(t.contains(x,z)) {
                const h=t.height(x,z);
                assert.equal(after(h),goal);
                yield {i,id:t.id,x,z,h};
            }
        }
    }
}

// Inverse travel along one axis. Allow a different heading anywhere
// within the total turning budget on each step, at independent speeds.
// 0.01 covers four rounded additions and velocity rounding on the map.
function displacement(n,cosine) {
    let low=0,high=0;
    for(let k=0;k<n;k++){
        const a=target.speed-.16*k, b=target.speed+2.86*k;
        let min=Infinity,max=-Infinity;
        for(let y=(target.yaw-513*k)&~15;y<=target.yaw+513*k;y+=16){
            const t=trig[((y&65535)>>>4)+(cosine?1024:0)];
            min=Math.min(min,a*t,b*t);
            max=Math.max(max,a*t,b*t);
        }
        low+=min-.01; high+=max+.01;
    }
    return [low,high];
}
function shortage(cell,goal,[low,high]){
    // Include both endpoints of every truncation cell, also for negatives.
    const a=cell-(cell<=0?1:0), b=cell+(cell>=0?1:0);
    return Math.max(0,a+low-goal,goal-b-high);
}
// For every facing-table entry, price a possible turn against the cost
// of slowing down. See Rebound14.loss and RorySteering.tick. A nonnegative
// linear combination reaches its maximum at zero or full stick magnitude.
const fares=[.0005,.001,.002,.003,.004,.006,.008,.010,.012,.016,.020,.025,.030].map(price=>{
    let cost=0;
    for(let j=0;j<4096;j++)cost=Math.max(cost,
        price*512*Math.abs(trig[j])-1.5*trig[j+1024]);
    return {price,cost:cost+1.354+1.01*price};
});
function diagonal(c){
    // Upper bound on travel in the direction 0.22 X - Z.
    let budget=0;
    for(let k=0;k<30-c.i;k++){
        let best=-Infinity;
        for(let a=(target.yaw-513*k)&~15;a<=target.yaw+513*k;a+=16){
            const j=(a&65535)>>>4;
            const turn=Math.max(0,a-target.yaw,target.yaw-a-15);
            let high=target.speed+2.86*k;
            for(const r of fares)high=Math.min(high,target.speed+r.cost*k-r.price*turn);
            const t=.22*trig[j]-trig[j+1024];
            best=Math.max(best,high*t,(target.speed-.16*k)*t);
        }
        budget+=best+.02;
    }
    assert(c.x>0&&c.z>0);
    return (.22*(target.x-c.x-1)+c.z-target.z)-budget;
}

// The last remaining first-movement rebound would need a takeoff near
// 1599 with zero vertical velocity. Reverse every approach direction
// into two containing rectangles. Test the intervening drop and that a
// nearby earlier floor can support Mario at a consistent height.
function firstJump(c){
    assert.equal(c.i,1);
    const domains=[[4850,5055,5798,6185],[5055,5440,5535,6185]];
    for(let a=(target.yaw-29*513)&~15;a<=target.yaw+29*513;a+=16){
        const j=(a&65535)>>>4;
        const speed=295+29*2.86;
        const dx=-trig[j]*speed, dz=-trig[j+1024]*speed;
        const xl=c.x+Math.min(0,dx)-.01, xh=c.x+1+Math.max(0,dx)+.01;
        const zl=c.z+Math.min(0,dz)-.01, zh=c.z+1+Math.max(0,dz)+.01;
        for(const [x0,x1,z0,z1] of domains){
            if(xh<x0||xl>=x1+1)continue;
            assert(zl>=z0&&zh<z1+1);
        }
        assert(xl>=4850&&xh<5441);
    }

    // For every possible preceding support make its height available
    // to all cells up to 131 integer coordinates away along either axis.
    const stride=1024, minX=4700, minZ=5400, tile=8;
    const low=new Float64Array(128*128).fill(Infinity);
    const road=new Float64Array(stride*stride).fill(-Infinity);
    const bottom=new Float64Array(stride*stride).fill(Infinity);
    for(const t of mesh){
        if(t.ny<.01)continue;
        for(let x=Math.max(t.xl,minX);x<=Math.min(t.xh,5440+131);x++)
        for(let z=Math.max(t.zl,minZ);z<=Math.min(t.zh,6185+131);z++){
            if(!t.contains(x,z))continue;
            const height=t.height(x,z);
            const u=x-minX,v=z-minZ;
            const k=(u>>3)*128+(v>>3);
            if(height>=c.h-82&&height<=c.h+2)low[k]=Math.min(low[k],height);
            if(height>-8000){
                road[u*stride+v]=Math.max(road[u*stride+v],height);
                bottom[u*stride+v]=Math.min(bottom[u*stride+v],height);
            }
        }
    }
    const near=new Float64Array(128*128).fill(Infinity);
    for(let x=(4850-minX)>>3;x<=((5440-minX)>>3);x++)
    for(let z=(5535-minZ)>>3;z<=((6185-minZ)>>3);z++){
        const k=x*128+z,r=Math.ceil(131/tile);
        for(let u=x-r;u<=x+r;u++)for(let v=Math.max(0,z-r);v<=z+r;v++)
            near[k]=Math.min(near[k],low[u*128+v]);
    }
    let rise=-Infinity,drop=-Infinity;
    for(const [xl,xh,zl,zh] of domains)
    for(let x=xl;x<=xh;x++)for(let z=zl;z<=zh;z++){
        const u=x-minX,v=z-minZ;
        const h=road[u*stride+v];
        assert(Number.isFinite(h));
        drop=Math.max(drop,c.h+.01-bottom[u*stride+v]);
        rise=Math.max(rise,h-near[(u>>3)*128+(v>>3)]+1);
    }
    console.log('1599 max rise from source',rise,'max possible drop',drop);
    return rise<76 && drop<99;
}
const launches=read('direct_rom.csv').trim().split(/\r?\n/).slice(1)
    .map(line=>line.split(',')).filter(r=>r[0].startsWith('fall_')&&r[1]==='0');
assert.equal(launches.length,6);
let total=0,open=0,unresolved=0;
for(const row of launches){
    const goal=advance(f(+row[4]),0,30);
    // Only Y comes from the launch. The hypothetical first rebound
    // needs its own earlier history. The timer counts from zero.
    console.log(row[0], 'start 31 Y', goal);
    for(let i=1;i<=30;i++) {
        if(Math.min(37.5,2*i)-4*(30-i)>-75)continue;
        assert(i<=7);
        const X=displacement(30-i,false), Z=displacement(30-i,true);
        for(const c of cells(goal,i)){
            total++;
            const dx=shortage(c.x,target.x,X),dz=shortage(c.z,target.z,Z);
            console.log('age',i,'floor',c.id,'cell',c.x,c.z,'Y',c.h,
                        'shortfall X Z',dx.toFixed(3),dz.toFixed(3));
            if(!dx&&!dz){
                open++;
                const gap=diagonal(c);
                console.log('diagonal shortfall',gap);
                if(gap<=0 && !(c.id===1599&&firstJump(c)))unresolved++;
            }
        }
    }
}
console.log('height matches',total,'axis survivors',open,'unresolved',unresolved);

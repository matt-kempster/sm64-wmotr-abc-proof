// Controller prefix screen using the project's offline PSS ground calculator.
// See steer1026.md. Only JP replays can validate the predicted approaches.
const fs=require("fs"), path=require("path"), assert=require("assert").strict
const work="build/pss-tyler/"
function text(name){return fs.readFileSync(work+name,"utf8")}
const html=text("wall-orders.html")
const data=name=>JSON.parse(html.split(name+"=")[1].split(";")[0].split(", sines=")[0].split(", records=")[0])
const rows=data("const rows"),mesh=data("const mesh"),sines=data(", sines")
assert.equal(Object.keys(rows).length,606)
assert.equal(Object.keys(mesh).length,1126)
assert.equal(sines.length,4096)
const model=fs.readFileSync(path.resolve(__dirname,"../../docs/wall-ground.js"),"utf8")
const step=Function(model+";return makeGround")()(mesh,rows,sines)
const signed=x=>(x<<16)>>16
let total=0
const stats={},angles={},westAngles={},directAngles={}
function screen(batch,id,t,m){
    total++
    let near=0,far=0,via=0,last=0,returns=0
    const hits=[]
    for(t++;t<=3795&&Math.abs(m.speed)>=260;t++){
        hits.length=0
        let w=step(m,hits)
        if(w< -1)break
        let outer=0
        for(let h of hits){
            if(h===1026||h===1022)near=h
            if(h===1184||h===1196)far=outer=h
        }
        if(w===1201)via=t
        let i=(m.yaw&65535)>>4
        let vx=Math.fround(m.speed*sines[i]), vz=Math.fround(m.speed*sines[(i+1024)&4095])
        function keep(key,cost){
            const r=stats[key]??={n:0,cost:Infinity}
            r.n++
            if(cost<r.cost)Object.assign(r,{cost,batch,id,t,w,last,near,far,via,...m,vx,vz})
        }
        if(w===1184||outer===1184){
            keep("touch",-Math.abs(m.speed))
            if(vx<0)keep("westTouch",-Math.abs(m.speed))
            if(w===1184){
                keep("turn",-Math.abs(m.speed))
                const travel=signed(m.yaw+(m.speed<0?32768:0))
                if(last===1026)directAngles[travel]=(directAngles[travel]||0)+1
                if(vx<0){
                    keep("west",-Math.abs(m.speed))
                    if(!returns)keep("firstWest",-Math.abs(m.speed))
                    if(last===1026)keep("directWest",-Math.abs(m.speed))
                    keep("mostWest",vx)
                    westAngles[travel]=(westAngles[travel]||0)+1
                }
                returns++
                if(near===1026)keep("1026turn",-Math.abs(m.speed))
                if(near===1026&&vx<0)keep("1026west",-Math.abs(m.speed))
                if(Math.abs(m.speed)>=306){
                    keep("fast",vx)
                    if(near===1026)keep("fast1026",vx)
                    const a=signed(m.yaw+(m.speed<0?32768:0))
                    angles[a]=(angles[a]||0)+1
                }
            }
        }
        if(m.floor===1509&&vx<0){
            keep("floor",-Math.abs(m.speed))
            if(returns)keep("floor1184",-Math.abs(m.speed))
            if(returns&&near)keep("floorCross",-Math.abs(m.speed))
            if(returns&&via)keep("floorVia",-Math.abs(m.speed))
            if(Math.abs(m.speed)>=306)keep("close",Math.hypot(m.x-1221.522,m.z+5667.026))
        }
        if(w===-1){
            if(near||far||via){
                keep("drop",-Math.abs(m.speed))
                if(near===1026&&far===1184)keep("dropafter",t)
                if(Math.abs(m.speed)>=306)keep("fastDrop",Math.hypot(m.x-1221.522,m.z+5667.026))
            }
            break
        }
        if(w>0)last=w
    }
}
function read(name){return text(name).trim().split(/\n/).map(l=>l.trim().split(/\s+/).map(Number))}
function report(label){
    console.log(label,total,angles,"west",westAngles,"direct",directAngles)
    for(let [k,v] of Object.entries(stats))console.log(k,JSON.stringify(v))
}
if(process.argv.includes("--walk")){
    const prefix=read("drop-direction/seeds"),angles=read("joint3603/angles")
    assert.equal(angles.length,7784)
    for(let [b,t,x,y,z,speed,yaw,floor,cam] of prefix){
        const seen=new Uint8Array(4097)
        for(let [a,sx,sy] of angles){
            const delta=Math.max(-2048,Math.min(2048,signed(a+cam-yaw)))
            if(seen[delta+2048])continue
            seen[delta+2048]=1
            const value=Math.fround(speed+Math.fround(1.1))
            const m={x,y,z,speed:value-1,yaw:signed(yaw+delta),floor}
            let last=0
            const result=step(m,null,q=>{if(q.kind==="push"&&q.radius===50&&q.quarter===4)last=q.wall})
            if((result!==0&&result!==-3)||mesh[m.floor][1]<.9998477)continue
            if(result===-3&&Math.abs(signed(rows[last][0]-m.yaw))<0x71c8)m.yaw=signed(rows[last][0]+32768)
            screen(b+12,(sx+128)*256+sy+128,t+1,m)
        }
    }
}else{
    for(let file of ["bend1200/bank","bend1200/aim","fixed-r/held.starts"]){
        for(let [b,id,t,x,y,z,speed,yaw,floor] of read(file))screen(b,id,t,{x,y,z,speed,yaw,floor})
    }
}
report("total")

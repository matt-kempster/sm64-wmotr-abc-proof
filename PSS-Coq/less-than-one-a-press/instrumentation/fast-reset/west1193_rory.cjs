const fs=require('fs'),path=require('path')
const root=path.resolve("build/pss-tyler"),dir=path.join(root,'west1193')
const html=fs.readFileSync(path.resolve(root,"wall-orders.html"),"utf8");
const fields=Object.fromEntries(Array.from(html.matchAll(/ id="([^"]+)"/g),([_,id])=>[id,{value:""}]));
const code=html.match(/<script>([\s\S]+?)<\/script>/)[1];
const api=Function("document","setTimeout",code+
  ";return {planner,rows};")({getElementById:id=>fields[id]},()=>{});
const s16=n=>(n<<16)>>16
function scan(file){
const stats={},examples={},yaw=new Set()
function observe(name,cost,o){
   stats[name]=(stats[name]||0)+1
   if(!(name in examples)||examples[name][0]>cost)examples[name]=[cost,...o]
}
for(let line of fs.readFileSync(path.join(dir,file),'utf8').trim().split(/\r?\n/)){
 const [t,k,n,x,y,z,speed,a,floor]=line.split(' ').map(Number)
 const m={x,y,z,speed,yaw:a,floor}
 const turns=[]
 for(let i=n+1;i<=3800&&Math.abs(m.speed)>=240;i++){
   let w=api.planner.stepGround(m)
   if(w>0)turns.push(w)
   const data=[t,k,i,w,m.x,m.y,m.z,m.speed,m.yaw,m.floor,s16((m.yaw&~15)+(m.speed<0?32768:0)),turns.join('-')]
   if(w==1193||w==1188||w==1194||w==1187||w==894||w==881)observe('wall'+w,-Math.abs(m.speed),data)
   if(m.y>=-2024&&m.x>=1100&&m.x<=2500&&m.z>=-3000&&m.z<=-1300){
      const d=Math.hypot(m.x-1480,m.z+2786.16)
      observe('closest',d,data)
      if(data[10]<-16384)observe('sw',d,data)
      if(data[10]<-16384||data[10]>16384)observe('down',d,data)
      if(w===-1){observe('drop',-Math.abs(m.speed),data);yaw.add(data[10])}
   }
   if(w<0)break
 }
}
console.log(file,stats,examples,'drop heading',yaw.size,Array.from(yaw).slice(0,16))
}
for(let f of process.argv.slice(2))scan(f)

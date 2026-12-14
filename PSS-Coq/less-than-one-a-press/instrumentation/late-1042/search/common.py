from pathlib import Path
import runpy,struct,csv,math,itertools,collections,sys,time,json,random
P=Path('reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press').resolve()
D=Path('build/pss-tyler/corner-study')
V=runpy.run_path(str(P/'instrumentation/bypass-1192/verify.py'))
E=V['EAST']
PAIR=V['ENTRY']['pair']
F=V['AIR'];L=V['LAND'];DCL=V['DECEL'];A=V['A'];N=(0,0,0)
m=D.parent/'hsg/private-cases/exact-incoming-room.m64'
intro=E['pads'](m)[:3584]
fs,ws=runpy.run_path(str(P/'hsg/upper-alternatives/mesh-survey.py'))["mesh"]()
def dump(tag,obj): (D/(tag+'.json')).write_text(json.dumps(obj))
def get(tag): return json.loads((D/(tag+'.json')).read_text())
def rd(f):return g.read('gMarioState.'+f)
def acts():return rd('action')
def floor():return floors.get(rd('floor'),-1)
def init(hold=True):
 global g,base,floors,h
 h=A if hold else 0
 g=E['STAGE']['enter_slide'](hold)
 floors={g.address(f'sSurfacePool[{i}]'):683+i+sum(i>=c for c in (968,970,972,974,1094)) for i in range(1126)}
 for n,q in E["inputs"](intro,hold):E["advance"](g,hold,q)
 base=g.save_state()
def step(q=N):E['STAGE']['advance'](g,h|q[0],q[1],q[2])
def log():return [e['surface']+683 for e in g.frame_log() if e['type']=='FLT_WALL_PUSH']
def state():return [*rd('pos'),*rd('vel'),rd('forwardVel'),rd('faceAngle[1]'),acts(),floor()]
def fmt(s):return ' '.join(str(round(v,3)) if i!=8 else hex(v) for i,v in enumerate(s))
def out(n):print(n,fmt(state()),log(),rd('area.camera.yaw'),rd('slideYaw'),rd('actionTimer'))
def run(q,end=None,pr=1e6):
 if isinstance(q,str):q=V['PADS'][q]
 if end==None:end=3584+len(q)
 g.load_state(base)
 for n in range(3585,end+1):
  step(q[n-3585] if n-3585<len(q) else N)
  if n>=pr:out(n)
 return g.save_state()
def arrow(yaw,w=110,b=0):
 a=math.tau*(yaw-rd('area.camera.yaw'))/65536
 return b,round(w*math.sin(a)),round(-w*math.cos(a))

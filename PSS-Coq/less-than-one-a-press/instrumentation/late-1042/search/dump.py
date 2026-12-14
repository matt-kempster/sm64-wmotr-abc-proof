from pathlib import Path;exec(Path(__file__).with_name('common.py').read_text())
init()
with (D/'surfaces').open('w') as f:
 for i in range(1126):
  key='sSurfacePool[%d].'%i
  j=floors[g.address(key[:-1])]
  n=[g.read(key+'normal.'+k) for k in 'xyz']
  v=[g.read(key+'vertex%d'%k) for k in range(1,4)]
  offset=g.read(key+'originOffset')
  if i==0 or j in (1023,1038,1189,1652,1780):print(j,n,offset,v)
  if j in fs:assert tuple(map(tuple,v))==fs[j][1],j
  if j in ws:assert tuple(map(tuple,v))==ws[j][1],j
  print(j,*n,offset,*sum(v,[]),file=f)
with (D/'compare').open('w') as f:
 for name,qs in V['PADS'].items():
  g.load_state(base)
  for n in range(3585,3748):
   step(qs[n-3585] if n-3585<len(qs) else N)
   if acts()==DCL or n>3650:
    print(name,n,*state(),file=f)
    if acts()!=DCL:break

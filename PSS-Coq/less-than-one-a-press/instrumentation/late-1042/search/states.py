from pathlib import Path;exec(Path(__file__).with_name('common.py').read_text())
q=V['ENTRY']['controls'](P/'instrumentation/incoming-1189/inputs.csv',3585)['angle']
init()
with (D/'snaps').open('w') as fp:
 for k,pads in [("angle",q),*V['PADS'].items(),*[(k+'89',v) for k,v in V['ENTRY']['controls'](P/'instrumentation/incoming-1189/inputs.csv',3585).items()]]:
  run(pads,3650)
  for n in range(3651,3730):
   step()
   if acts()!=DCL: break
   x,y,z,_,_,_,s,a,_,f=state()
   print(k,n,x,y,z,s,a,f,file=fp)
   if k=='angle' and n==3699:print(state())

# Source excerpts for the names the page cites; fails if one is gone from the source.
import re,glob,json,os,subprocess
from paths import *
c={}
for f in sorted(glob.glob(V+'src/game/**/*.c',recursive=True)+glob.glob(V+'src/engine/*.c')+[V+'data/behavior_data.c']):
    L=open(f,errors='replace').read().split('\n');i=0;rel=f[len(V):]
    while i<len(L):
        m=re.match(r'^[A-Za-z].*?\b(\w+)\s*\(.*(\{|,)\s*$',L[i]) or re.match(r'^const BehaviorScript (\w+)\[\]',L[i])
        if m and not L[i].startswith(('typedef','#')):
            j=i
            while j<len(L) and not L[j].startswith('}') and j-i<900: j+=1
            c.setdefault(m[1],[rel,i+1,'\n'.join(L[i:j+1])[:16000]]);i=j
        i+=1
q={}
fs=subprocess.run(['git','ls-files','proofs'],cwd=R,capture_output=True,text=True).stdout.split()
pri=['HeightFrame.v','HeightInvariant.v']
fs=sorted([f for f in fs if f.endswith('.v') and 'Unwired' not in f],key=lambda f:(os.path.basename(f) not in pri,'WMotRRequiresA' not in f,f))
pat=re.compile(r'^ *(Theorem|Lemma|Definition|Fixpoint|Record|Inductive|Hypothesis|Axiom|Parameter) (\w+)',re.M)
for f in fs:
    t=open(R+f).read()
    for m in pat.finditer(t):
        n=m[2]
        if n in q: continue
        big=m[1] in('Definition','Record','Inductive','Hypothesis','Theorem','Fixpoint')
        e=re.compile(r'\.(?=\s)').search(t,m.end())
        if not e: continue
        body=t[m.start():e.end()][:6000 if big else 1200]
        if not big and len(body)<60: continue
        # comment just above
        pre=t[max(0,m.start()-1500):m.start()].rstrip();cm=''
        if big and pre.endswith('*)'):
            k=pre.rfind('(*'); 
            if k>=0: cm=pre[k:]+'\n'
        q[n]=[f,t.count('\n',0,m.start())+1,cm+body]
def out(p,d):
    with open(p,'w') as h: h.write('[\n'+',\n'.join(json.dumps([k]+v,ensure_ascii=False) for k,v in d.items())+'\n]\n')
    print(p[len(P):],len(d),os.path.getsize(p))
out(O+'c.json',c);out(O+'coq.json',q)      # used only by the claude.ai copy
ref=json.load(open(O+'refs.json'));cur={};miss=[]
for k,m in (('c',c),('q',q)):
    for n in ref[k]:
        if n in m: cur[k+':'+n]=m[n]
        else: miss.append(k+':'+n)
out(O+'cited.json',cur)
out(P+'cited.json',{k:v if k[0]=='q' else [v[0],v[1],''] for k,v in cur.items()})  # the site links to the game's C, it doesn't copy it
if miss: print('MISSING',miss);raise SystemExit(1)

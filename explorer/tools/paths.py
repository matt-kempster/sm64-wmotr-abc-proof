# Where things are, for gen.py and build.py.
import os,subprocess
T=os.path.dirname(os.path.abspath(__file__))+'/';P=os.path.dirname(T[:-1])+'/';O=P+'out/';os.makedirs(O,exist_ok=True)
git=lambda *a:subprocess.run(['git',*a],cwd=T,capture_output=True,text=True,check=True).stdout.strip()
R=git('rev-parse','--show-toplevel')+'/'
V=R+'vendor/sm64/'                       # the pinned decomp; a linked worktree uses the main checkout's copy
if not os.path.exists(V+'src'): V=os.path.dirname(os.path.abspath(T+git('rev-parse','--git-common-dir')) if not git('rev-parse','--git-common-dir').startswith('/') else git('rev-parse','--git-common-dir'))+'/vendor/sm64/'

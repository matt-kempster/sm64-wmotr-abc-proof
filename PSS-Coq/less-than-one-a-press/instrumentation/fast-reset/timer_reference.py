"""Separate assisted regression fixture. Never adds a row to the controller bank."""
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from incoming1510 import start,initial,CENTER
from bidirectional_forward import run_suffix
from bidirectional_verify import schedule,difference,hit

def verify(path):
    targets={r['target']['id']:r['target'] for r in json.loads(path.read_text())['results']}
    land,reset=targets["land1510"],targets["resetT11"]
    _,pads=schedule(land)
    assert pads[1:]==schedule(reset)[1]
    g,s,cp=start(True)
    for prepared in (False,True):
        g.load_state(cp)
        if prepared:
            initial(g,cp,12,-2270.000244140625,-14216,-14216,0)
        events={}
        found=[]
        resets=[]
        for p in run_suffix(g,s,True,-2,(CENTER,CENTER)+pads,True):
            n=p['sample']
            if n in (-1,0):
                t=land if n==-1 else reset
                found.append(hit(difference(p,t),t))
            if p['slide']['reset']:
                resets.append(n)
            for k in ('box','child','pickup'):
                if k in p['events']:
                    events.setdefault(k,n)
        print('prepared',prepared,'matched',found,'resets',resets,'events',events)
        assert found==[prepared,prepared]
        assert events==({'box':62,'child':71,'pickup':174} if prepared else {})
        if prepared:
            assert resets[:2]==[0,3]

if __name__=='__main__':
    verify(Path(sys.argv[1]))

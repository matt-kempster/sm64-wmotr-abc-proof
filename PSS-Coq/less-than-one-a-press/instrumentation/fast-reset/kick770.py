"""JP controller comparison at the exact −5720 walk on the row 48 approach."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_observe import observe
from controller_starts import _driver, tick, B, Z, UP, CENTER, MOVE
from fast1198 import controls

# All entries omit A. Both branches use row 48 through 3606.
# Walk toward the west side, then turn around on the lip.
EARLY = [
    (-123,-126), (-124,-105), (-126,-88), (-128,-73), (-109,-50),
    (-120,-42), (-125,-31), (-128,-109), (-126,-65), (-125,-43),
    (-113,-28), (-124,-40), (-126,-28), (-127,-62), (-118,-45),
    (-126,-35), (-120,-88), (-115,-102), (-117,-125),
]
LATE = EARLY[:7] + [
    (-127,-92), (-128,-57), (-121,-34), (-121,-27), (-123,-33),
    (-124,-47), (-110,-31), (-112,-58), (-124,-50), (-128,-72),
    (-120,-83), (-124,-104), (-102,-103),
]


KICKS = {True:[(68,89),(21,110),(15,111),(12,111)], False:[(71,87),(62,93)]}


def walk(early):
    right = 3614 if early else 3611
    return [(1 if t == right else 0, x, y)
            for t,(x,y) in enumerate(EARLY if early else LATE, 3607)]


def play(movie, held, full):
    session = _driver()["S"]
    g,s = session["start"](movie, held)
    push = lambda p=CENTER: tick(g,p,held)
    read = lambda k: g.read("gMarioState."+k)
    def current(t):
        p = observe(g,s)
        print(held, t, p['action'], p['x'],p['y'],p['z'],p['speed'],p['yaw'],p['floor'],p['wall'])
        return p

    for pad in controls(48, session["paths"]()["fast44"])[:22]:
        push(pad)
    base = g.save_state()

    # Compare changing only the buttons on 3607 to B+C-up or Z+C-up.
    for buttons in (B|UP,Z|UP):
        g.load_state(base)
        push((buttons,-123,-126))
        current(3607)
        push(MOVE)
        for t in range(3609,3619):
            push()
        p = current(3618)
        assert p['yaw'] != -5720

    for early in (True, False):
        g.load_state(base)
        for pad in walk(early):
            push(pad)
        t = 3625 if early else 3626
        p = current(t)
        assert p['action']=='walking' and p['yaw']==-5720
        cp = g.save_state()
        print('kick')
        for j,xy in enumerate(KICKS[early],1):
            push((B|UP if j==1 else 0,*xy))
            p = current(t+j)
        if held:
            assert p['action']=='freefall land' and p['yaw']==-5720
        for j in (1,2):
            push()
            p = current(t+len(KICKS[early])+j)
        if held:
            assert p['action']=='butt slide' and abs(p['speed'])<100

        if early:
            for x,y in [(-97,-126),(-96,-128)]:
                g.load_state(cp)
                push((Z|UP,x,y))
                for j in range(3627,3632):
                    push()
                p=current(3631)
                assert p['action']=='braking' and p['yaw']>>4 == -5720>>4
                before = g.save_state()
                push()
                p=current(3632)
                assert p['wall']==770 and p['action']=='braking stop' and p['speed']==0
                if full and held and x==-97:
                    button(g,s,before,push,read)
            if full and held:
                screen(g,s,cp,push,read)

    # Move C-up to the final walk on the second prefix. Keep B and Z up.
    g.load_state(base)
    path = walk(False)
    path[-1] = (UP,*path[-1][1:])
    for pad in path:
        push(pad)
    p = current(3626)
    assert p['yaw']==-5720
    turns = []
    for t in range(3627,3696):
        prev = read('forwardVel')
        push(MOVE if t==3627 else CENTER)
        if t==3631:
            assert current(t)['yaw']==-5720
        if prev * read('forwardVel') < 0:
            p=current(t)
            turns.append(p['wall'])
    assert turns==[770,779,770,1128,1209,1055,1007,1201,1193,1188]


def screen(g,s,cp,push,read):
    first=Counter()
    braking=Counter()
    same_bin=Counter()
    for x,y in product(range(-128,128),repeat=2):
        g.load_state(cp)
        push((Z|UP,x,y))
        first[hex(read('action'))]+=1
        if read('forwardVel')>-310:
            continue
        push()
        assert read('action')==0x04000445
        h=read('faceAngle[1]')
        braking[h]+=1
        if h>>4 != -5720>>4:
            continue
        for t in range(3628,3633):
            push()
        assert s.get(read('wall'))==770 and read('action')==0x0C00023D and read('forwardVel')==0
        same_bin[h]+=1
    print('Z+C-up',first,sum(braking.values()),braking[-5720],same_bin,flush=True)
    assert sum(braking.values())==21979 and braking[-5720]==0
    assert same_bin=={-5723:556,-5716:429}


def button(g,s,cp,push,read):
    actions=Counter()
    vmax=0
    for x,y in product(range(-128,128), repeat=2):
        g.load_state(cp)
        push((B,x,y))
        k=hex(read('action')),s.get(read('wall')),int(abs(read('forwardVel'))>310)
        push()
        actions[k+(hex(read('action')),)] += 1
        vmax=max(vmax,abs(read('forwardVel')))
    print('B on 3632',actions,vmax,flush=True)
    assert actions=={('0x840452',770,1,'0x840452'):65536}
    assert vmax==97.20265197753906


if __name__=='__main__':
    for a in (True,False):
        play(Path(sys.argv[1]),a,'--full' in sys.argv)

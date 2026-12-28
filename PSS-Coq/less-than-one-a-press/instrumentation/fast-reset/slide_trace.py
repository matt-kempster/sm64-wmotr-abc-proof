"""Measurements on an actual controller edge, never inferred from speed alone."""
AIR, BUTT = 0x0300088e, 0x00840452
BRAKE, PUNCH, CROUCH = 0x04000445, 0x00800457, 0x04808459

def detail(g,s,prev,p):
    read=lambda k:g.read("gMarioState."+k)
    log=g.frame_log()
    actions=[e for e in log if e["type"]=="FLT_EXECUTE_ACTION"]
    ids=[e["action"] for e in actions]
    timer,spent=read("actionTimer"),read("actionState")
    pair=False
    last=None
    q=0
    for e in log:
        if e["type"]=="FLT_BEGIN_MOVEMENT_STEP":
            q,last=e["stepNum"],None
        if q and e["type"]=="FLT_WALL_PUSH":
            w=s.get(g.address(f"sSurfacePool[{e['surface']}]"))
            if q==1 and last==(903,e["from"]) and w==1034:
                pair=True
            last=(w,e["to"])
    before=prev["act"]
    ground=BUTT in ids
    fresh=ground and (before!=BUTT or prev.get("slide",{}).get("land",False))
    clear=timer==spent==0
    land=(before==AIR and AIR in ids and p["act"]==BUTT and not ground and clear)
    # A first dispatch after freefall land is useful too, but it isn't an
    # air-slide timer reset. Rebounds that stay in the air fail both tests.
    launch=ground and p["act"]==AIR and clear
    reset=launch and before==BUTT and prev.get("slide",{}).get("land",False)
    e=actions[ids.index(BUTT)] if ground else None
    return dict(timer=timer,state=spent,stored=read("slideYaw"),sx=read("slideVelX"),
                sz=read("slideVelZ"),dispatch=ids,land=land,fresh=fresh,launch=launch,
                reset=reset,pair=pair,brakeB=ids==[BRAKE,PUNCH,BUTT],
                rebuild=before==CROUCH and p["act"]==BRAKE and abs(p["speed"])>100
                        and read("slideVelX")**2+read("slideVelZ")**2>100.1**2,
                entry=None if not e else [*e["pos"],e["forwardVel"],e["faceAngle"][1]])

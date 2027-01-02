// Static air-quarter inverse for in-bounds, uninterrupted movement.
// Requires twin1510.cpp. The input velocity intervals are quarter
// displacements, including rounding slack, not controller choices.
#pragma once
namespace airprobe {
using namespace twin;
// A miss in one part of the box must not license a miss everywhere.
// Keep every sub-box with at least one possible cell list containing no
// compulsory hit. Large unresolved boxes and hulls only add possibilities.
void prune(Step a,int up,int radius,Step& out){
    if(!identity(a,up,radius))return;
    Step b=a;
    I *p=&a.x,*q=&b.x;
    if(a.z.w()>p->w()){p=&a.z;q=&b.z;}
    if(p->w()<=1.f){unite(out,a);return;}
    float m=(p->l+p->h)*.5f;
    assert(m>p->l&&m<p->h);p->h=m;q->l=m;
    prune(a,up,radius,out);prune(b,up,radius,out);
}

Step misses(Step t,int up,int radius){
    Step id=none;
    if(t.x.w()<175&&t.z.w()<175)prune(t,up,radius,id);
    else if(identity(t,up,radius))id=t;
    return id;
}

V invert(const V &v,int up,int radius,bool trace=false,int lo=0,int hi=0,bool force=false){
    V out;
    for(auto t:v){
        Step id=misses(t,up,radius);
        if(valid(id)){
            if(trace&&(t.x.w()-id.x.w()>1||t.z.w()-id.z.w()>1)){
                printf("  no-contact branch at +%d r%d",up,radius);id.show();puts("");
            }
            insert(out,id);
        }
        // Keep the entire source tile of every possible ordered list of
        // contacts. Optional angle rejection is for upper hits only
        // when the caller requires a continuing air movement.
        Inverse b;b.run(t,up,radius,1.f,lo,hi,force);
        for(auto &[w,a]:b.contacts){
            if(trace){
                printf("  +%d r%d contact (%d,%d)",up,radius,w.first,w.second);
                a.show();puts("");
            }
            insert(out,a);
        }
    }
    return out;
}

I product(I a,I b){return hull(a*b.l,a*b.h);}

// True only if an active lower-only ledge check must succeed.
// The floor is probed from the corrected point using the wall returned
// by this query. Leave ambiguous and excessively broad boxes unresolved.
bool mustGrab(Step intended,Step end,int wallId,Vec dir,I dy){
    if(dy.h>0)return false;
    I dot=product(end.x-intended.x,dir.x*4)+product(end.z-intended.z,dir.z*4);
    if(dot.h>0)return false;
    auto &f=ts[wallId];
    I x=end.x-f.x*60.f,z=end.z-f.z*60.f,y=end.y+160.f;
    if(!inrange(int(x.l),int(z.l))||!inrange(int(x.h),int(z.h))||
       y.l< -32000||y.h>32000||(x.w()+2)*(z.w()+2)*(y.w()+2)>65536)return false;
    for(int px=int(x.l);px<=int(x.h);px++)
    for(int pz=int(z.l);pz<=int(z.h);pz++)
    for(int py=int(y.l);py<=int(y.h);py++){
        float h;
        if(!floorAt(px,py,pz,h)||h-end.y.h<=100.f)return false;
    }
    return true;
}

// Restrict the lower hit to an upper miss at the same intended point.
// Check the accumulated displacement of every ordered lower list.
// When more than four walls were hit, the last wall need not be the one
// reported by the game. Grant continuation in that case.
void lowerOnly(Step a,Step want,Vec dir,I dy,Step &out){
    if(!identity(a,150,50))return;
    Step b=a;I *p=&a.x,*q=&b.x;
    if(a.z.w()>p->w()){p=&a.z;q=&b.z;}
    if(p->w()>175){unite(out,a);return;}
    if(p->w()>1.f){
        float m=(p->l+p->h)*.5f;assert(m>p->l&&m<p->h);
        p->h=m;q->l=m;
        lowerOnly(a,want,dir,dy,out);lowerOnly(b,want,dir,dy,out);
        return;
    }
    for(int i=cell(int(a.x.l));i<=cell(int(a.x.h));i++)
    for(int j=cell(int(a.z.l));j<=cell(int(a.z.h));j++){
        Side s[128];bool clear=true;
        int n=hits({a.x,a.y+30,a.z},50,grid[i+dim*j].w,want,s,clear);
        if(n<0){unite(out,a);return;}
        for(int k=0;k<n;k++){
            auto &t=s[k];
            Step end=cut({t.x,a.y,t.z},want);
            if(!valid(end))continue;
            if(t.count>4||!mustGrab(a,end,t.w?t.w:t.u,dir,dy)){
                unite(out,a);return;
            }
        }
    }
}

// On a landing, the floor snap takes priority over the grab. During
// a still-airborne quarter, an upper hit takes priority over the lower
// one. Only a lower hit with no upper hit invokes the ledge test.
V freefall(const V &v,Vec dir,I dy,int lo,int hi,bool force,bool airborne){
    if(!airborne)return invert(invert(v,30,50),150,50,false,lo,hi,force);
    V out;
    for(auto t:v){
        Step id=misses(t,30,50);
        if(valid(id))
            for(auto q:invert({id},150,50,false,lo,hi,force))insert(out,q);
        Inverse low;low.run(t,30,50,1.f,0,0,false);
        for(auto &[walls,raw]:low.contacts){
            Inverse high;high.run(raw,150,50,1.f,lo,hi,force);
            for(auto &e:high.contacts)insert(out,e.second);
            Step possible=none;
            lowerOnly(raw,t,dir,dy,possible);
            if(valid(possible))insert(out,possible);
        }
    }
    return out;
}
}

// First-drop steering screen for Approach B and its nearby freefall launches.
// Starts and ground motion come from the existing return calculator.
// Position boxes are deliberately enlarged; an overlapping test is unresolved.
#include "return_bank.h"

struct Range{
    float lo,hi;
    Range(float v):lo(v),hi(v){}
    Range(float a,float b):lo(a),hi(b){assert(a<=b);}
    Range plus(Range a)const{return {lo+a.lo,hi+a.hi};}
    Range times(float v)const{return v<0?Range(hi*v,lo*v):Range(lo*v,hi*v);}
    Range trunc()const{return {float(int(lo)),float(int(hi))};}
    Range neg()const{return {-hi,-lo};}
    bool apart(float a,float b)const{return hi<a||lo>b;}
    bool bounded()const{return lo>-8191 && hi<8191;}
};

struct Box{Range x,z;float y;};
// Every elementary operation here is monotone on the signed intervals.
// Same operation order as find_wall_collisions_from_list and no contraction.
bool candidate(const Tri& t,Box p,float y,float radius){
    if(y<t.low||y>t.high)return false;
    Range w=t.proj?p.z.neg():p.x;
    Range d=p.x.times(t.x).plus(y*t.y).plus(p.z.times(t.z)).plus(t.o);
    if(d.apart(-radius,radius))return false;
    for(int i=0;i<3;i++){
        float l=(t.h[i]-y)*t.du[i];
        Range r=w.neg().plus(t.u[i]).times(t.dh[i]);
        if(t.pos ? l>r.hi : l<r.lo)return false;
    }
    return true;
}

struct Slab{Tri* t;int x0,x1,z0,z1;};
vector<Tri*> walls;
vector<Slab> platforms;
void setup(){
    init();
    for(auto& t:ts)if(t.id&&t.id!=1652&&t.id!=1653){
        if(fabsf(t.y)<=.01f){
            if(t.high>=-2024)walls.push_back(&t);
        }else{
            Slab c{&t,8192,-8192,8192,-8192};
            for(auto a:t.v){
                c.x0=min(c.x0,a.x);c.x1=max(c.x1,a.x);
                c.z0=min(c.z0,a.z);c.z1=max(c.z1,a.z);
            }
            platforms.push_back(c);
        }
    }
}
// Reject a trajectory box if any potential floor contact, obstructing
// ceiling or wall appears. No push, bonk or ledge outcome is assumed.
int sweep(Box p,float y,float radius){
    if(!p.x.bounded()||!p.z.bounded())return -1;
    for(auto t:walls)if(candidate(*t,p,y,radius))return t->id;
    return 0;
}
int land(Box p){
    if(!p.x.bounded()||!p.z.bounded())return -1;
    Range x=p.x.trunc(),z=p.z.trunc();
    for(auto [t,x0,x1,z0,z1]:platforms){
        if(x.apart(x0,x1)||z.apart(z0,z1))continue;
        bool inside=true;
        for(int j=0;j<3;j++){
            Pt a=t->v[j],b=t->v[(j+1)%3];
            int dx=b.x-a.x,dz=b.z-a.z;
            auto side=[&](int i,int k){return (a.z-k)*dx+(i-a.x)*dz;};
            if(t->y>0 ? side(dz>0?x.hi:x.lo,dx>0?z.lo:z.hi)<0
                      : side(dz>0?x.lo:x.hi,dx>0?z.hi:z.lo)>0){inside=false;break;}
        }
        if(!inside)continue;
        Range h=x.times(t->x).plus(z.times(t->z)).plus(t->o).neg();
        float a=h.lo/t->y,b=h.hi/t->y;
        if(t->y<0){if(b<=p.y+160)return -t->id;}
        else if(b>=p.y && a-78<=int(p.y))return t->id;
    }
    return 0;
}

struct Flight{
    int outcome=0,q=0;
    float minup=1e9f,minout=1e9f;
    Box p{0,0,0};
};
Flight flight(M m,bool dive){
    Flight r;
    Box &p=r.p;p={m.x,m.z,m.y};
    Range v(m.s);
    float plainHi=m.s;
    float vy=0;
    for(int i=0;i<20;i++){
        if((r.outcome=sweep(p,p.y+60,50)))return r;
        if((r.outcome=sweep(p,p.y+30,24)))return r;
        if(v.lo>32){
            v=v.plus(-.35f).plus({-1.5f,1.5f});
            assert(v.lo>32);v=v.plus(-1);
        }else {
            // Negative freefall can keep speed through B. Include the +15
            // from dive initiation at any one input (or none).
            if(dive)v.hi=max(v.hi,plainHi+15.f);
            v=v.plus(.35f).plus({-1.5f,1.5f});
            assert(v.hi<-16);v=v.plus(2);
            plainHi=plainHi+.35f+1.5f+2.f;
        }
        Range side(-10,10);
        Range vx=v.times(sn(m.a)).plus(side.times(sn(m.a+16384)));
        Range vz=v.times(cs(m.a)).plus(side.times(cs(m.a+16384)));
        r.minup=min(r.minup,vz.lo);
        r.minout=min(r.minout,m.x<1850?-vx.hi:vx.lo);
        for(int q=0;q<4;q++){
            r.q++;
            p.x=p.x.plus(vx.times(.25f));p.z=p.z.plus(vz.times(.25f));p.y+=vy*.25f;
            if((r.outcome=sweep(p,p.y+150,50)))return r;
            if((r.outcome=sweep(p,p.y+30,50)))return r;
            if((r.outcome=land(p)))return r;
            if(p.y< -2024)return r;
        }
        vy=max(-75.f,vy-4.f);
    }
    abort();
}

struct Bucket{
    int n=0;
    float top=-1e6f,minup=1e9f,minout=1e9f,maxs=0,mind=1e9f;
    int mina=32768,maxa=-32768,closest=-1,maxq=0;
    map<int,int> status;
    void add(M m,Flight f,int index){
        n++;top=max(top,m.y);mina=min(mina,m.a);maxa=max(maxa,m.a);maxs=max(maxs,abs(m.s));
        float d=hypotf(m.x-1462.250122f,m.z+2784.938477f);
        if(d<mind)mind=d,closest=index;
        minup=min(minup,f.minup);minout=min(minout,f.minout);maxq=max(maxq,f.q);
        status[f.outcome]++;
    }
    void show(int k)const{
        printf("group %d n %d highest %.9g max |s| %.9g yaw %d..%d closest %.6g row %d min vz %.9g outward %.9g max q %d\n",
          k,n,top,maxs,mina,maxa,mind,closest,minup,minout,maxq);
        for(auto [a,n]:status)printf("%d:%d ",a,n);
        puts("");
    }
};
int main(){
    setup();
    for(int a=0;a<65536;a+=16)assert(abs(sn(a))<=1&&abs(cs(a))<=1);
    // Check positive wall and floor controls before the archive's disjoint boxes.
    assert(sweep({1449.f,-2840.f,-1942.f},-1882.f,50.f)!=0);
    assert(land({1460.f,-2782.f,-1943.f})==1220);
    auto records=readStarts();int total=0,broad=0,pos=0,west=0,sw=0,lower=0;
    int maxUpdates=0; float highest=-1e9f,ceiling=0;
    map<int,Bucket> bins;
    set<int> shown;
    for(int i=0;i<(int)records.size();i++){
        const auto& r=records[i];
        M m=r.m;
        for(int t=r.t+1;t<=3795&&abs(m.s)>=240;t++){
            int step=frame(m);
            if(step>=0)continue;
            if(step!=-1)break;
            total++;
            if(m.y< -2024)break;
            broad++;
            if(m.s>=290)pos++;
            bool w=m.s*sn(m.a)<0,down=m.s*cs(m.a)<0;
            if(m.s>=290&&w)west++;
            if(w&&down)sw++;
            if(abs(m.s)<290){
                if(m.y>=-1943&&down)lower++;
                // Bound freefall gain on slower starts before crossing the altitude cutoff.
                // For negative starts, getting even +15 from B still leaves the
                // speed negative throughout 30 updates (+3.85 each at most).
                if(m.s<0)assert(m.s<=-239.f);
                float y=m.y,vy=0,v=max(48.f,m.s);
                highest=max(highest,y);
                int n=0;
                while(y>=-2024){
                    for(int q=0;q<4;q++)y+=vy*.25f;
                    vy=max(-75.f,vy-4.f);
                    v=v-.35f+1.5f-1.f;n++;
                }
                maxUpdates=max(maxUpdates,n);ceiling=max(ceiling,v);
                break;
            }
            int key=(m.s<0)*100+down*10+w;
            Flight f=flight(m,false);
            if(m.s<0)bins[2000+key].add(m,flight(m,true),i);
            bins[key].add(m,f,i);
            if(m.y>=-1943)bins[1000+key].add(m,f,i);
            if(f.outcome && shown.insert(f.outcome).second){
                printf("first unresolved %s %d t%d",r.src.c_str(),r.id,t); m.print();
                printf(" q%d id%d x %.3f:%.3f y %.3f z %.3f:%.3f\n",f.q,f.outcome,f.p.x.lo,f.p.x.hi,f.p.y,f.p.z.lo,f.p.z.hi);
            }
            break;
        }
    }
    assert(records.size()==402571 && total==217819 && broad==213343 && pos==54781 && west==32186);
    printf("drops %d eligible %d +290 %d west %d southwest %d slower downhill %d\n",total,broad,pos,west,sw,lower);
    printf("slower highest %.9g max updates %d upper speed %.9g\n",highest,maxUpdates,ceiling);
    for(const auto& [k,b]:bins){
        b.show(k);
        assert(b.maxq<=37 && b.minup>167.f && b.minout>57.f);
        assert(b.status.size()==1&&b.status.at(0)==b.n);
    }
    assert(bins.size()==7 && bins.at(0).n==22595 && bins.at(1).n==32186);
    assert(bins.at(101).n==17718 && bins.at(2101).n==17718);
    assert(sw==0 && maxUpdates==30 && ceiling<291.05f);
}

// Predecessors of crossing770.cpp's 543 fast 770 entries.
// Grounded first-person deceleration only. Run with the JP surfaces table.
#include "pair1198.h"

constexpr float out=356.783843994140625f;
M ground(float x,float z,float s,int a){
    M m{x,0,z,s,a,0};
    m.f=floorAt(m.x,-4100,m.z,m.y);
    assert(m.f);
    return m;
}

void bounds(){
    for(int a=-5855;a<=-5841;a++){
        assert(sn(a)==sn(-5841) && cs(a)==cs(-5841));
        for(int w:{758,770}){
            int d=abs(int(s16(ts[w].ang-a)));
            assert(d<0x2AAA || d>0x5555);
        }
    }
    printf("sin %.12f cos %.12f\n",sn(-5841),cs(-5841));
    // Use .001 per quarter for upward and downward rounding margins.
    // Z uses six updates to 3619. X uses only five, to 3618.
    double dx=0,dz=0;
    for(int i=0;i<6;i++){
        double s=out+i;
        dz+=s*cs(-5841)+.004;
        if(i)dx+=-s*sn(-5841)*.9954-.004;
    }
    printf("Z advance <= %.6f X advance >= %.6f X/q <= %.6f\n",
           dz,dx,-(out+5.)*sn(-5841)*.25+.001);
    assert(dz<1825 && dx>924);
    map<int,int> fs,turns;
    int trials=0;
    for(int z=2015;z<=3877;z++)for(int x=-6819;x<=-5895;x++){
        auto m=ground(x,z,-(out+6),-5841);
        assert(ts[m.f].y>=.9954);
        fs[m.f]++;
        // Also replay the top part of the strip as a finite cross-check.
        if(z<3500)continue;
        trials++;
        int w=0;
        for(int t=3614;t<=3618 && !w;t++){
            w=frame(m);
            if(w)turns[w]++;
        }
        assert(w==758 || w==770);
    }
    for(auto [f,c]:fs)printf("floor %d %.9g count %d\n",f,ts[f].y,c);
    for(auto [w,c]:turns)printf("turn by 3618 %d count %d / %d\n",w,c,trials);
}

bool feed(M m,int start,M &entry,bool show=false){
    if(show){printf("%d 0",start);m.print();puts("");}
    for(int t=start+1;t<=3619;t++){
        int w=frame(m);
        if(w!=(t==3614?779:t==3619?770:0))return false;
        if(show){printf("%d %d",t,w);m.print();puts("");}
    }
    entry=m;
    return true;
}
bool carry(M m,bool show=false,M *finish=nullptr){
    int ids[]={779,770,1130,1139,997,1198,1191};
    int i=0;
    float initial=m.s;
    for(int t=3620;t<=3685;t++){
        int w=frame(m);
        if(!w)continue;
        if(w!=ids[i])return false;
        if(i<2 && t!=3624+5*i)return false;
        if(show){printf("%d %d",t,w);m.print();puts("");}
        if(++i==7){
            if(finish){*finish=m;return true;}
            return t==3673 && abs(initial)==out && m.s==(initial>0 ? -(out-54) : out-54);
        }
    }
    return false;
}

bool t11Drop(M m, M &before, M &result){
    if(frame(m) || frame(m) || m.f!=1508)return false;
    for(int a=-7680;a<=-7152;a+=16){
        M b=m;
        b.a=s16(a+32768); // Supply a facing on 1508 with the speed sign reversed.
        before=b;
        if(frame(b)!=1189)continue;
        for(int k=1;k<=5;++k){
            Pair p;
            int w=frame(b,p);
            if(p.pair && w==-1 && b.x>=919 && b.s<0){
                result=b;
                return true;
            }
            if(w<0)break;
        }
    }
    return false;
}

void speeds(){
    for(int i=-2;i<=17;i++){
        // Include the existing fast rear departure magnitude as a separate row.
        const float s=i==17?-376.783966064453125f:-(out+7+i);
        int launches=0;
        int trials=0,pass=0,amin=9999,amax=0,zmin=9999,zmax=0;
        M best{},finish{};
        for(int a=5616;a<=5888;a++)for(int z=4072;z<=4600;z+=4){
            auto p=ground(-6500,z,s,a);
            M e{},f{};
            trials++;
            if(!feed(p,3612,e) || !carry(e,false,&f))continue;
            pass++;
            amin=min(amin,a);amax=max(amax,a);zmin=min(zmin,z);zmax=max(zmax,z);
            if(f.s>finish.s){best=p;finish=f;}
            M before{},drop{};
            if(t11Drop(f,before,drop)){
                if(++launches>1)continue;
                printf("first");p.print();printf(" at1191");f.print();
                printf(" aimed");before.print();printf(" drop");drop.print();puts("");
            }
        }
        printf("speed %.6f %d/%d drops %d",s,pass,trials,launches);
        if(pass){
            printf(" yaw %d..%d Z %d..%d best",amin,amax,zmin,zmax);
            best.print();printf(" to");finish.print();
        }
        puts("");
    }
}

void earlier(int start,float x,float shift,bool reverse){
    int total=0,matched=0,passed=0,exact=0;
    float worst=0,low=1e5,high=-1e5;
    for(int a=-5855;a<=-5841;a++)for(int z=2015;z<=(a<=-5847?2049:2052);z++){
        total++;
        float guess=z+shift;
        M e{};
        for(int i=0;i<3;i++){
            float s=out+(3619-start);
            M m=ground(x,guess,reverse?-s:s,reverse?-a:s16(-32768-a));
            if(!feed(m,start,e))break;
            // Correct initial Z twice, then re-run to 1191 with no adjustments.
            if(i<2){guess+=z-e.z;continue;}
            if(e.a!=m.a || e.s!=(reverse?-out:out) || e.x!=-5895 || abs(e.z-z)>.001)break;
            matched++;
            worst=max(worst,abs(e.z-z));
            exact+=e.z==z;
            low=min(low,guess);high=max(high,guess);
            if(!carry(e))break;
            passed++;
            if(a==-5841 && z==2052 && (start==3605)==reverse){
                feed(m,start,e,true);carry(e,true);
            }
        }
    }
    assert(total==543 && passed==total && exact==48 && worst<=1.f/8192);
    printf("sample %d reverse %d targets %d matched %d exact %d worst %.9f passed %d Z %.9f..%.9f\n",
           start,reverse,total,matched,exact,worst,passed,low,high);
}

void ranges(){
    for(int t=3605;t<=3613;t++){
        const int yaw=5841;
        auto m=ground(-5178,6351.07373046875f,-(out+14),yaw);
        for(int i=3605;i<t;i++){int w=frame(m);assert(!w);}
        int low=0,high=0,pass=0;
        for(int x=-7536;x<=-5178;x++){
            if(m.z<4067 && (x<-6819 || x>-5895))continue;
            M e{};
            auto p=ground(x,m.z,m.s,yaw);
            if(!feed(p,t,e) || e.z!=2052 || !carry(e))continue;
            if(!pass)low=x;
            high=x;
            pass++;
        }
        assert(pass==high-low+1);
        printf("%d yaw %d speed %.9f Z %.9f X %d..%d count %d\n",t,yaw,m.s,m.z,low,high,pass);
    }
}

int main(){
    init();
    bounds();
    for(bool reverse:{false,true}){
        earlier(3612,-6500,2120,reverse);
        earlier(3605,-5178,4300,reverse);
    }
    ranges();
    speeds();
}

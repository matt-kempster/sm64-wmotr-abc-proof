// Earliest incoming binary32 speed for which a fixed program succeeds
// everywhere on the small patch. Missing one position rejects a speed.
#define T11_FURTHER_LIBRARY
#include "t11_further.cpp"

namespace fixed271 {
using namespace further;
struct Input {float first,last; Policy p; int target;};
// Replay only the rejected movement. Check the remaining quarters for
// a landing that could replace an earlier hard wall contact.
void diagnose(Run prior,const Run& failed){
    auto& [x,y,z,s,a,f]=prior.m;
    wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
    float h;f=floorAt(x,y,z,h);
    assert(f&&y>h&&y+160<ceiling(x,z,h)&&!prior.ff);
    a=failed.m.a;s=failed.m.s;
    float dx=.25f*(s*sn(a)),dz=.25f*(s*cs(a));
    for(int q=1;q<=4;q++){
        x+=dx;z+=dz;y+=.25f*prior.vy;
        int u=wall(x,y+150,z,50,q),l=wall(x,y+30,z,50,q);
        f=floorAt(x,y,z,h);
        assert(f&&max(y,h)+160<ceiling(x,z,h));
        int w=u?u:l,turn=w?abs(int(s16(ts[w].ang-a))):0;
        printf(" q%d upper %d lower %d turn %d floor %d gap %.4f",q,u,l,turn,f,y-h);
        if(y<=h)break;
    }
    puts("");
}
struct Test{
    M m;
    const Turns& schedule;
    bool project,disk;
    int ground,target;
    float contact=0;
    int count=0,other=0;
    Run center{};
    Bounds x,y,z;
    float far=0;
    bool pass(int i,int j,bool explain=false){
        M q=m;q.x+=i/16384.f;q.z+=j/2048.f;
        Run r{};
        Meter l;
        auto reject=[&](int tick){
            if(explain){
                printf("rejected %.12f offset %d %d tick %d bounce %d q%d ff %d",
                       m.s,i,j,tick,r.b,r.quarter,r.ff);
                r.m.print();puts("");
            }
            return false;
        };
        // Freeze the program once, including all raw stick
        // choices. Never pick a new stick when a bounce occurs early.
        int g=project?s16(schedule[0]+landingCamera-stored):schedule[0];
        assert((g&~15)==ground);
        if(!exitAt(q,slide303(q,g,1),r.m))return reject(0);
        for(int t=1;t<=58;t++){
            int d=project?s16(schedule[t]+flight::ref[t-1].camera-r.m.a):schedule[t];
            Run prior=r;
            if(!r.step(t,d,l)||(t<58&&r.m.z>=5653)){
                if(explain&&t==23)diagnose(prior,r);
                return reject(t);
            }
            if(t==r.b)l.atBounce=l.total;
        }
        if(!hit(r,disk))return reject(59);
        if(!disk)assert(hit(r,true));
        if(!i&&!j)center=r;
        x.take(r.m.x);y.take(r.m.y);z.take(r.m.z);
        float dx=r.m.x+6385,dz=r.m.z-5770;
        far=max(far,sqrtf(dx*dx+dz*dz));
        count++;
        contact=max(contact,float(l.total));
        if(!(r.b==33&&r.quarter==4&&r.ff==48&&r.bounce.f==target&&r.atFreefall==1585&&
              l.total==l.atBounce))other++;
        return true;
    }
};
void trial(bool project,bool disk,Input in){
    auto [first,last,p,target]=in;
    int uu=int((last-first)*32768);
    M m=middle::cell(first);
    Turns program{};
    Run origin{};
    assert(fly(middle::cell(last),p,origin,project,&program)&&hit(origin,disk));
    printf("ground %d ",p.ground);
    vector<int> good(uu+1,0);
    #pragma omp parallel for schedule(dynamic,64) num_threads(4)
    for(int k=0;k<=uu;k++){
        Test a{m,program,project,disk,p.ground,target};a.m.s+=k/32768.f;
        if(!a.pass(0,0)) continue;
        good[k]=1;
        if(a.pass(-256,-64)&&a.pass(-256,64)&&a.pass(256,-64)&&a.pass(256,64))good[k]=2;
    }
    int center=find_if(good.begin(),good.end(),[](int a){return a>=1;})-good.begin();
    int corners=find(good.begin(),good.end(),2)-good.begin();
    assert(0<center&&center<=corners&&corners<=uu);
    if(p.ground==2640){
        assert(first+center/32768.f==271.23443603515625f);
        assert(first+corners/32768.f==271.23492431640625f);
    }
    if(p.ground==2624){
        assert(first+center/32768.f==270.853271484375f);
        assert(first+corners/32768.f==270.853790283203125f);
    }
    if(p.ground==2592){
        assert(first+center/32768.f==270.9866943359375f);
        assert(first+corners/32768.f==270.987548828125f);
    }
    if(disk){
        Test a{m,program,project,disk,p.ground,target};a.m.s+=(center-1)/32768.f;
        assert(!a.pass(0,0,true));a.m.s=first+(corners-1)/32768.f;
        assert(!a.pass(0,0,true)||!a.pass(-256,-64,true)||!a.pass(-256,64,true)||
               !a.pass(256,-64,true)||!a.pass(256,64,true));
    }
    int tested=0;
    for(int k=corners;k<=uu;k++)if(good[k]==2){
        Test a{m,program,project,disk,p.ground,target};a.m.s+=k/32768.f;
        assert(a.pass(0,0));tested++;
        bool ok=true;
        for(int i=-256;i<=256&&ok;++i)
            for(int j=-64;j<=64&&ok;++j)
                if(i||j)ok=a.pass(i,j);
        if(!ok)continue;
        assert(a.count==66177&&a.other==0&&a.contact<275&&corners==k);
        printf("project %d disk %d tested %d speeds, center hits %ld, corner+center %ld, first %.12f both %.12f whole %.12f full checks %d contacts %.8f other %d\n",
            project,disk,uu+1,long(count_if(good.begin(),good.end(),[](int a){return a>=1;})),
            long(count(good.begin(),good.end(),2)),first+center/32768.f,first+corners/32768.f,a.m.s,tested,a.contact,a.other);
        printf("bounce");a.center.bounce.print();printf(" end");a.center.m.print();puts("");
        printf("region");a.x.show();a.y.show();a.z.show();printf(" radius %.9f\n",a.far);fflush(stdout);
        return;
    }
    abort();
}
}
#ifndef T11_FIXED271_LIBRARY
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    using namespace fixed271;
    for(bool proj:{false,true}){
        trial(proj,true,{270.555450439453125f,270.875f,radius(),1417});
        for(bool disk:{false,true}){
            trial(proj,disk,{270.706024169921875f,271.f,phases(),1410});
            trial(proj,disk,{270.4803466796875f,271.25f,plan271(),1417});
        }
    }
}
#endif

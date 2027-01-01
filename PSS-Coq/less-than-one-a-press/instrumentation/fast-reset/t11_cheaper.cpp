// Lower incoming velocities at the same rail 1033 patch.
// Never advance a game or assume the incoming state is accessible.
#define T11_MIDDLE_LIBRARY
#include "t11_middle.cpp"
namespace cheaper {
using namespace middle;
bool test(M m,Fit p){
    return patch1033::bound(m,p,false)&&patch1033::bound(m,p,true);
}
bool grid(float speed){
    auto m=middle::cell(speed);
    M u;
    auto v=slide303(m,groundDir,1);
    printf("speed %.8f ",speed);
    if(!exitAt(m,v,u)){puts("no exit");return false;}
    int bounce=0,ready=0;
    for(int first=-4000;first<=1200;first+=192)
    for(int bend=0;bend<=10500;bend+=1024)
    for(int late=-4000;late<=6000;late+=1024){
        Fit p{speed,first,bend,late,0};
        Run r{u};
        if(!before(r,p.dirs())||r.b!=34||r.bounce.f!=1585)continue;
        ++bounce;
        if(!low(r.m.y-204))continue;
        ++ready;
        // Both signs of the forward component can provide the same
        // sideways steering. Search the faster side as well.
        for(p.post=0;p.post<=32768;p.post+=128){
            Run a=r;
            if(!after(a,24,p)||!hit(a))continue;
            if(!test(m,p))continue;
            assert(reaches(m,p,false)&&reaches(m,p,true));
            Best best{max(abs(a.m.x+6385),abs(a.m.z-5770)),p,a};
            best.print();fflush(stdout);return true;
        }
    }
    printf("bounce %d ready %d\n",bounce,ready);fflush(stdout);return false;
}
}
int main(int argc,char**argv){
    assert(argc>=2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    for(int s=289;s>=250;s--)cheaper::grid(s);
}

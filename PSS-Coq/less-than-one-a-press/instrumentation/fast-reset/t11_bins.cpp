// Speed needed to leave 1033 under an upper limit on the signed
// intended turn. Count bins in the 16-bit angle table, not raw inputs.
#define T11_LIP_LIBRARY
#include "t11_lip.cpp"
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    for(auto [a,b]:{pair{2048,4095},pair{0,171},pair{0,172}}){
        lip::record=285;
        lip::nodes=lip::closed=0;
        lip::scan({{0,271.25f},lip::dir(a,b),{0,1}});
        printf("bins %d..%d through +271.25: nodes %lld closed %lld",
               a,b,lip::nodes,lip::closed);
        if(lip::record==285){
            puts(" no exit");fflush(stdout);
            assert(a==2048);
            continue;
        }
        auto p=lip::possible;
        printf(" first unresolved %.14f bin %d magnitude %.9f\n",
               lip::record,p.d.a,p.mag.l);fflush(stdout);
        assert(p.speed.l==p.speed.h&&p.d.a==p.d.b&&p.mag.l==p.mag.h);
        M m=lip::start;
        m.x=lip::patch().x.l;m.z=lip::patch().z.h;m.s=p.speed.l;
        M out{};
        assert(flight::exitAt(m,slide303(m,16*p.d.a,p.mag.l),out));
        if(b==171)assert(lip::record==270.031402587890625f);
        if(b==172)assert(lip::record==269.956878662109375f);
    }
}

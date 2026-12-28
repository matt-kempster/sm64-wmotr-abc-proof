// Cross-check the horizontal witnesses in PinGap.v with both height
// tests and the existing wall and floor calculator. Start at a query,
// not a controller state. No conclusion about reaching this query.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"

static void check(int radius, float x, float z, float v, bool expect){
    float y = -1942.6053466796875f;
    Pin p;
    for(int q=1;q<=2;q++){
        printf("q%d query X %.9f Y %.9f Z %.9f ", q,x,y,z);
        wall(x,y+30,z,24,q,p);
        wall(x,y+60,z,50,q,p);
        float h=0;
        int fl=floorAt(x,y,z,h);
        printf("pairs %d last radius %.0f floor %d\n",p.pairs,p.radius,fl);
        if(q==2){
            assert(p.pairs==1+int(expect));
            if(expect)assert(p.radius==24);
            return;
        }
        assert(p.pairs==1 && p.radius==radius && deck(fl) && y<=h+100);
        y=h;
        x+=ts[fl].y*(sn(-24544)*v*.25f);
        z+=ts[fl].y*(cs(-24544)*v*.25f);
    }
}
// Longer chains from PinSustain.v. An individual check starts at the
// same proposed point even when the speed changes by one Float32 step.
static void chain(int count, float x, float z, float y, float v, bool expect){
    Pin p;
    for(int q=5-count;q<=4;q++){
        const int before=p.pairs;
        const float proposedZ=z;
        wall(x,y+30,z,24,q,p);
        wall(x,y+60,z,50,q,p);
        float h;
        int fl=floorAt(x,y,z,h);
        if(q==4){
            assert(p.pairs==before+int(expect));
            assert(expect ? proposedZ==-2810.f : proposedZ==nextafterf(-2810.f,0.f));
            printf("%d contacts v %.12f last proposed Z %.12f pairs %d floor %d\n",
                   count,v,proposedZ,p.pairs,fl);
            if(!expect)return;
        }
        assert(p.pairs==before+1 && p.radius==(q%2?50:24));
        assert(deck(fl) && y<=h+100);
        y=h;
        x+=ts[fl].y*(sn(-24544)*v*.25f);
        z+=ts[fl].y*(cs(-24544)*v*.25f);
    }
}

int main(){
    init();
    for(bool ok:{true,false}){
        const float u=282.6387939453125f,v=282.6429443359375f;
        chain(3,1431.8699951171875f,-2833.89990234375f,-1942.6053466796875f,
              ok?u:nextafterf(u,0.f),ok);
        chain(4,1406.1329345703125f,-2859.54296875f,-1944.9002685546875f,
              ok?v:nextafterf(v,0.f),ok);
    }
    for(bool upper:{false,true}){
        int r=upper?50:24;
        float x=upper?1405.72998046875f:1431.8699951171875f;
        float z=upper?-2859.97998046875f:-2833.89990234375f;
        float v=upper?281.8480224609375f:135.28662109375f;
        check(r,x,z,v,true);
        check(r,x,z,nextafterf(v,0),false);
    }
}

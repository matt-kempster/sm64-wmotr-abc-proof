// Exact local test for the 1597 candidates without a required net push.
// No controller history is asserted. Directions are ideal, relative, full.
#define PIN_SHIFT_FLIGHT_LIBRARY
#include "pin_shift_flight.cpp"
#include "first_slide.h"
struct Trial {
    M start,edge,bounce;int branch,dir;
    Air launch() const {
        Entry e{};assert(startPoint(start.f,start.x,start.z,e));
        e.input=start;
        auto m=slide303(start,0,1.f);
        Exit out;Contacts c{};assert(roll(e,m,c,out));
        auto match=[](M a,M b){return a.x==b.x&&a.y==b.y&&a.z==b.z&&a.a==b.a&&a.f==b.f&&a.s==b.s;};
        assert(match(out.end,edge));
        Air air{edge};
        if(branch==0){assert(air.test(dir)==2&&match(air.m,bounce));}
        return air;
    }
};
M readM(istringstream& s){
    M m{};s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;assert(s);return m;
}
// The previous slide has already bounced. A +2 or +4 rebound can
// supply each of these downward speeds under ordinary gravity.
// This checks just the landing update. It grants the incoming flight.
int approach1597(M p){
    int mask=0,hits=0;
    for(int q=1;q<=4;q++)for(int k=1;k<=38;k++){
        float vy=-min(75,2*k),step=vy*.25f;
        float x=p.x,z=p.z;
        for(int j=0;j<q;j++){x-=.25f*(p.s*sn(p.a));z-=.25f*(p.s*cs(p.a));}
        for(int j=0;j<=max(0,int(-4*step));j++){
            float y=p.y-q*step-.25f*j,h;
            int f=floorAt(x,y,z,h);
            if(!f||h>=y||y+160.f>=ceiling(x,z,h))continue;
            // Step j/4 below the target floor on the landing quarter.
            // With a full forward stick the prior speed is inferred.
            Air a{{x,y,z,p.s+1.f-1.5f+.35f,p.a,f}};
            a.vy=vy;a.bounce=k%2?1:2;
            a.t=a.bounce+(2*a.bounce-int(vy)+3)/4;
            if(a.test(0)!=-3||a.m.x!=p.x||a.m.z!=p.z||a.m.y!=p.y||
               a.m.a!=p.a||a.m.s!=p.s||a.m.f!=p.f)continue;
            if(!hits)printf(" local q%d vy%.0f x%.9g y%.9g z%.9g",q,vy,x,y,z);
            hits++;mask|=1<<(q-1);
        }
    }
    printf(" landings%d mask%d",hits,mask);return hits!=0;
}
// Can an actual preceding rebound produce the grounded landing on
// the *very next* movement? Test all supported earlier contact cells
// obtained by undoing a straight landing quarter without wall pushes.
void crest(M p){
    int hits=0,mask=0,latest=0;
    for(int q=1;q<=4;q++){
        float x=p.x,z=p.z;
        for(int j=0;j<q;j++){x-=.25f*(p.s*sn(p.a));z-=.25f*(p.s*cs(p.a));}
        for(auto t:grid[box(x,z)].f){
            if(!t->contains(x,z)||t->y<.9848077f)continue;
            float y=t->floor(x,z),h;
            if(floorAt(x,y,z,h)!=t->id||y+160.f>=ceiling(x,z,h))continue;
            M prev{x,y,z,p.s+1.f-1.5f+.35f,p.a,t->id};
            for(int i=1;i<=19;i++){
                Air a{prev};
                a.vy=min(37.5f,2.f*i);a.t=a.bounce=i;
                if(a.test(0)!=-3||a.m.x!=p.x||a.m.z!=p.z||a.m.y!=p.y||
                   a.m.a!=p.a||a.m.s!=p.s||a.m.f!=p.f)continue;
                if(!hits){printf(" prior i%d q%d",i,q);prev.print();}
                hits++;mask|=1<<(q-1);latest=max(latest,i);
            }
        }
    }
    printf(" preceding%d mask%d maxAge%d",hits,mask,latest);
}
// Transfer cases only. The first freefall movement already had its
// body queries at the timer check. Keep ordinary uncancelled travel.
bool finish1597(Air a,int turn,M &end){
    auto &[x,y,z,s,ang,f]=a.m;
    for(int j=0;j<=16;j++){
        float h;
        if(j){
            wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
            if(!floorAt(x,y,z,h))return false;
        }
        s-=.35f;s+=1.5f*cs(turn);s-=1.f;
        float side=10*sn(turn);
        float dx=.25f*(s*sn(ang)+side*sn(ang+16384)),dz=.25f*(s*cs(ang)+side*cs(ang+16384));
        bool hit=false;
        for(int k=1;k<=4;k++){
            x+=dx;z+=dz;y+=.25f*a.vy;
            int u=wall(x,y+150,z,50,k),l=wall(x,y+30,z,50,k);
            f=floorAt(x,y,z,h);
            if(!f||max(y,h)+160.f>=ceiling(x,z,h))return false;
            if(y<=h){y=h;end=a.m;return f==1541;}
            if((u||l)&&abs(int(s16(ts[u?u:l].ang-ang)))>24576)hit=true;
        }
        if(hit||y< -2060)return false;
        a.vy=max(-75.f,a.vy-4);
    }
    return false;
}
int main(int argc,char**argv){
    assert(argc==2);init();indexCeilings();
    ifstream in(argv[1]);assert(in);string line;int count=0;
    while(getline(in,line)){
        istringstream s(line);string tag;s>>tag;if(tag!="unforced")continue;
        Trial t; s>>t.branch>>t.dir;t.start=readM(s);t.edge=readM(s);
        assert(t.start.f==1597&&(t.branch==2||t.branch==0));
        if(t.branch==0)t.bounce=readM(s);
        auto a=t.launch();count++;printf("entry");t.start.print();printf(" branch%d",t.branch);
        approach1597(t.start);crest(t.start);
        int reached=0,flights=0,landed=0,goal=0,closest=INT_MAX,maxAir=0,overlapCount=0;
        M best{};
        // Two constant steering segments, split after 0..30 movements.
        // Stop counting once per schedule when the timer transfers.
        for(int d=-32768;d<32768;d+=1024){
            Air prefix=a;
            for(int split=0;split<=30;split++){
                if(split&&prefix.test(d)!=1)break;
                if(!split&&d!=-32768)continue;
                for(int e=-32768;e<32768;e+=512){
                    Air r=prefix;
                    flights++;
                    while(r.t<=46){
                        int result=r.test(e);
                        maxAir=max(maxAir,r.t);
                        if(result==1)continue;
                        if(result==3){
                            reached++;
                            for(int w:{13312,14848,16384,17920,19456}){
                                M m{};if(!finish1597(r,w,m))continue;
                                landed++;
                                int distance=int(1000*hypotf(m.x-1494,m.z+2786));
                                if(distance<closest)best=m,closest=distance;
                                if(m.x<1489||m.x>1512||m.z< -2788||m.z> -2765||
                                    m.s<288.390625||m.s>291.5||m.a< -23600||m.a> -23505)continue;
                                goal++;
                                Case c{{m.x,m.z,m.s,10*sn(w),m.a,-3376},18,13344,11760,7904,12240};
                                if(stage(c,ideal)==5)overlapCount++;
                            }
                        }
                        break;
                    }
                }
            }
        }
        printf(" schedules%d transfer%d latest%d on1541:%d target%d overlap%d",flights,reached,maxAir,landed,goal,overlapCount);
        if(landed){printf(" closest");best.print();}
        puts("");
    }
    assert(count);
}

// Eastern side of pillar 1393 in the ordinary 1033 flight.
// First test the front continuation, then the possible gap at its tip.
// See docs/t11-east.md. Uses the same binary32 interval operations and
// surface lists as t11_pillar. No controller access is assumed.
#define T11_PILLAR_LIBRARY
#include "t11_pillar.cpp"
namespace east {
using namespace pillar;
constexpr double N=307.37;
long long cells=0;
static_assert(N*N>=266*266+154*154);
static_assert(15300/N>49.77);
// D is positive outside the front-east diagonal. D/N is its
// perpendicular distance up to the rounding of N.
double D(double x,double z){return 266*(x+4588)-154*(z+3251);}
double rear(double x,double z){return 266*(x+4434)+154*(z+2985);}
bool covered(Region a,int face){
    bool all=true;
    lists(a,[&](auto& ws){
        bool one=false;
        for(auto t:ws)if(face==0?(t->id==1374||t->id==1388):
                         face==1?(t->id==1390||t->id==1392):
                         face==2?(t->id==1398||t->id==1399):
                         face==3?(t->id==772||t->id==779):
                                 (t->id==758||t->id==770))
            for(int k:{30,150})one|=contact({a.x,a.y+k,a.z},t,50)==always;
        all&=one;
    });
    return all;
}
void test(Region a,int face){
    ++cells;
    if(face==1&&(D(a.x.l,a.z.h)>15300||D(a.x.h,a.z.l)<-15300))return;
    if(face==2&&(rear(a.x.l,a.z.l)>15300||rear(a.x.h,a.z.h)<-15300))return;
    if(covered(a,face))return;
    B* v=&a.x;
    for(auto p:{&a.z,&a.y})if(p->h-p->l>(p==&a.y?12:1)*(v->h-v->l))v=p;
    auto high=v->h;
    if(!(v->l<high)){
        printf("open %f %f %f\n",a.x.l,a.y.l,a.z.l);fflush(stdout);abort();
    }
    float cut=min(nextafterf(high,-INFINITY),.5f*(v->l+high));
    v->h=cut;test(a,face);
    v->l=nextafterf(cut,INFINITY);v->h=high;test(a,face);
}
// For q79..83 the upper air probe can be above the triangle. Check
// every binary32 Z in this short strip at all possible launch heights.
// t11_q133start.cpp places the third supporting column in this box.
void seam(){
    constexpr float h0=-2397.600830078125f,z0=-2989.798095703125f;
    assert(D(-4510,-3000)<-15300&&D(-4360,-2985)>15300);
    lists({{-4510,-4360},{-3220,-3057},{-3000,-2985}},[&](auto& ws){
        for(int id:{1390,1392})assert(find(ws.begin(),ws.end(),&ts[id])!=ws.end());
    });
    long long checked=0,bad=0;
    for(int x=490;x<=499;x++)for(int col=-5727;col<=-5721;col++){
        float h=ts[1028].floor(x,col);
        for(int q=79;q<=83;q++){
            float y=h+741-18.75f*q+30;
            for(int id:{1390,1392})assert(y>=ts[id].low&&y<=ts[id].high&&ts[id].proj);
            for(float z=-3000;z<=-2985;z=nextafterf(z,INFINITY)){
                checked++;
                if(ts[1390].inside(0,y,z)||ts[1392].inside(0,y,z))continue;
                printf("lower seam q%d launch %d %d Y %.15f Z %.15f\n",q,x,col,h,z);
                assert(x==492&&col==-5725&&q==83&&h==h0&&z==z0);
                bool upper=false;
                for(int id:{1390,1392}){
                    auto& t=ts[id];
                    if(y+120<=t.high&&y+120>=t.low&&t.inside(0,y+120,z)){
                        printf("upper probe Y %.15f covered by %d\n",y+120,id);
                        upper=true;
                    }
                }
                assert(upper);
                bad++;
            }
        }
    }
    printf("seam %lld tests %lld lower misses, no paired misses\n",checked,bad);assert(bad==1);
    assert(D(-4461,z0)<15300-70*N-30);
}
void corridor(){
    // Z is bounded both from the impact and from the pickup.
    // All rows surviving the first road calculation through 270.961.
    Region r{{-6988,-5727},{-4310,-3845},{-1690,3596}};
    // Count back from impact. The looser 118-unit box allows
    // a few additional walls, all with Z component below +.028.
    // Thus even its earliest possible probe lies above Z=-1690.
    for(int z=-1786;z<=892;z+=32)for(int y=-4280;y<=-3890;y+=8){
        Region t{r.x,{float(y),float(y+8)},{float(z),float(z+32)}};
        lists(t,[&](auto& ws){
            for(auto m:ws)if(contact(t,m,50)!=never)assert(m->z<.028);
        });
    }
    assert(-1668.-.028*116.-2>-1690.);
    for(int z=-1690;z<=3596;z+=32)for(int y=-4280;y<=-3695;y+=4){
        Region t{r.x,{float(y),float(y+4)},{float(z),float(z+32)}};
        lists(t,[&](auto& ws){
            for(auto m:ws)if(contact(t,m,50)!=never){
                if(m->id==772||m->id==779)assert(m->x==1&&m->y==0&&m->z==0&&m->o==6869);
                else assert((m->id==758||m->id==770)&&m->x==-1&&m->y==0&&m->z==0&&m->o==-5845);
            }
        });
    }
    for(int n:{25,26}){
        cells=0;
        int lo=n==25?-1007:-1668,hi=n==25?774:-1083;
        for(int a=lo;a<hi;a+=80){
            int b=min(a+80,hi);
            double low=-4490.+(3047-b)*456./4825.-.5;
            double high=-4490.+(3047-a)*456./4825.+.5;
            for(int q=0;q<=40;q++){
                float z0=max(a-q*70.5,5653.-(4*n-q)*70.5)-1;
                float z1=b+q*70.5+1;
                if(z0>z1)continue;
                int m=q/4;
                double rise=39.5*m-2*m*m+(37.5-m*4)*.25*(q%4);
                float y0=low+(q?rise-.1:-32);
                if(n==26&&!q)y0=max(y0,-4114.f); // p <=131
                float y1=high+rise+.1;
                if(y0>y1)continue;
                assert(y0>=r.y.l&&y1<=r.y.h&&z0>=r.z.l&&z1<=r.z.h);
                test({{-6919,-6819},{y0,y1},{z0,z1}},3);
                test({{-5895,-5795},{y0,y1},{z0,z1}},4);
            }
        }
        printf("n %s first ten movements X in [-6819,-5895], paired coverage %lld cells\n",
               n==25?"23..25":"26",cells);
    }
}
void tip(){
    long long checked=0;
    lists({{-4594,-4588},{-3220,-3057},{-3270,-3251}},[&](auto& ws){
        for(int id:{1374,1388})assert(find(ws.begin(),ws.end(),&ts[id])!=ws.end());
    });
    for(int x=490;x<=499;x++)for(int col=-5727;col<=-5721;col++){
        float h=ts[1028].floor(x,col);
        for(int q=79;q<=83;q++){
            float y=h+741-18.75f*q+30;
            for(int id:{1374,1388})assert(y>=ts[id].low&&y<=ts[id].high&&!ts[id].proj);
            for(float xx=-4594;xx<=-4588;xx=nextafterf(xx,INFINITY)){
                checked++;
                if(ts[1374].inside(xx,y,0)||ts[1388].inside(xx,y,0))continue;
                printf("tip seam q%d launch %d %d Y %.15f X %.15f\n",q,x,col,h,xx);
                fflush(stdout);
                assert(y+120<=ts[1374].high&&y+120>=ts[1374].low);
                assert(ts[1374].inside(xx,y+120,0)||ts[1388].inside(xx,y+120,0));
            }
        }
    }
    printf("tip paired tests %lld\n",checked);
    cells=0;
    test({{-4594,-4588},{-4065,-3228},{-3270,-3251}},0);
    printf("tip late cells %lld\n",cells);
}
// Prior to the possible shortcut: stop at the first query capable
// of a westward or downhill push. Forward boxes permit every earlier
// push in the other directions. Backward boxes allow all 118 units.
void early(){
    set<int> possible;
    struct Limits {double x0=0,x1=0,z0=0,z1=0;};
    for(int m=79;m<=97;m++){
        Limits q[110];
        int last=(m+4)/4;
        for(int i=1;i<=last;i++){
            double v=260.116-2.86*i,w=270.961+.16*i;
            int lo=max(-13819-513*i,-7920-513*(last-i));
            int hi=min(-13440+513*i,-2913+513*(last-i));
            Limits s{0,-100,100,-100};
            for(int a=lo;a<=hi;a+=1){
                assert(sn(a)<0);
                s.x0=min(s.x0,.25*w*sn(a)-.001);
                s.x1=max(s.x1,.25*v*sn(a)+.001);
                for(auto t:{v,w}){
                    s.z0=min(s.z0,.25*t*cs(a)-.001);
                    s.z1=max(s.z1,.25*t*cs(a)+.001);
                }
            }
            assert(s.x1<0&&s.x0<=s.x1&&s.z0<=s.z1);
            for(int j=i*4-3;j<=4*i;j++)q[j]=s;
        }
        double later[110]={};
        for(int j=m-1;j>=0;j--)later[j]=later[j+1]+max(0.,-q[j+1].z0);
        Limits b{427.94,444.18,-5712.16,-5704.21};
        int dy=0;
        for(int j=0;j<=m;j++){
            if(j){
                b.x0+=q[j].x0;b.x1+=q[j].x1;b.z0+=q[j].z0;b.z1+=q[j].z1;
                dy+=min(75,4*((j-1)/4));
            }
            double x0=max(b.x0,-4588.-118),x1=min(b.x1+118,-4565.+70*(m-j)+118);
            double z0=max(b.z0-118,-3270.-70*(m-j)-118);
            assert(z0>-8190);
            double z1=min(b.z1,-3251.+later[j]+118);
            if(x0>x1||z0>z1)continue;
            B h=B(-2398.22f,-2394.35f)+(-.25f*dy);
            for(int u:{30,60,150}){
                if(!j&&u==150)continue;
                if(u==60&&j%4)continue;
                for(double x=x0;x<=x1;x+=24)for(double z=z0;z<=z1;z+=24){
                    if(hypot(max(0.,x+4565),max(0.,-3270-z-24))>70*(m-j)+118.1)continue;
                    Region r{{float(x-.001),float(min(x+24,x1)+.001)},h+u,
                              {float(z-.001),float(min(z+24,z1)+.001)}};
                    lists(r,[&](auto& ws){for(auto t:ws)if(contact(r,t,50)!=never){
                        possible.insert(t->id);
                        if(t->x<0||t->z>0){
                            fprintf(stderr,"m %d j %d id %d x %f z %f\n",m,j,t->id,x,z);
                            abort();
                        }
                    }});
                }
            }
        }
    }
    printf("corner predecessor by quarter 97: only east/uphill corrections");
    for(int i:possible)printf(" %d",i);
    puts("");fflush(stdout);
    for(int i=20;i<=25;i++){
        int lo=0,hi=-32768;
        double left=0,up=0,cap=0;
        for(int a=-7920;a<=-2913;++a){
            // Cauchy: total turn from the closest launch heading
            // forces a loss even granting every move its full speed.
            double t=(13440+a-1.01*i)/512.;
            double v=270.961+.16*i-.75*t*t/i;
            double dz=v*.25*cs(a),dx=-v*.25*sn(a);
            if(dz<49.99||266*dx+154*dz<15290)continue;
            double d=266*dx+154*dz-15290;
            left=max(left,d/266);
            up=max(up,min(d/154,dz-49.99));
            cap=max(cap,v);
            lo=min(lo,a);hi=max(hi,a);
        }
        printf("corner move %d yaw [%d,%d] predecessor X <= %.4f Z >= %.4f speed <= %.5f\n",
               i,lo,hi,-4588+left,-3251-up,cap);
    }
}
// Project each prefix into several directions. Condition the reachable
// heading at each movement on both the takeoff and final turn bin.
void approach(){
    for(int m=79;m<=97;m++){
        int last=(m+4)/4,lo=0,hi=-32768;
        double start=1e6;
        for(int a=-7728;a<=-3441;a+=16){
            double t=(13440+a-1.01*last)/512.;
            double v=270.961+.16*last-.75*t*t/last;
            double dz=v*.25*cs(a),dx=-v*.25*sn(a);
            if(dz<49.99||266*dx+154*dz<15290)continue;
            double d=266*dx+154*dz-15290;
            double loss=270.961-260.116;
            for(double r:{0.,.1,.2,.3,.4,.45,.5,.55,.6,.7,.8,1.}){
                double need=427.94+4588+r*(5704.21-3251)-
                    d/266-max(0.,r-154./266)*min(d/154,dz-49.99)-2*hypot(1.,r);
                double avail=0,slope=0;
                for(int i=1;i<=last;i++){
                    int l=max(-13819-513*i,a-513*(last-i));
                    int h=min(-13440+513*i,a+15+513*(last-i));
                    double best=0;
                    for(int c=l&~15;c<=h;c+=16){
                        double turn=max(0.,max(c+13440,-13819-c-15)-1.01*i)/512.;
                        double cap=270.961+.16*i-.75*turn*turn/i;
                        best=max(best,cap*(-sn(c)+r*cs(c)));
                    }
                    int count=clamp(m-4*i+4,0,4);
                    avail+=count*.25*best;
                    // Omitting a direct velocity price here only weakens
                    // a necessary test. Reduction by a common fraction
                    // is safe because every cap is below 275.
                    slope+=count*.25*best/275;
                }
                if(avail<need-.0001){loss=-1;break;}
                loss=min(loss,(avail-need+.0001)/slope);
            }
            if(loss<0)continue;
            lo=min(lo,a);hi=max(hi,a+15);
            start=min(start,270.961-loss);
        }
        if(lo>hi)printf("precursor q%d excluded\n",m);
        else printf("precursor q%d next yaw [%d,%d] launch >= %.5f\n",m,lo,hi,start);
    }
}
void run(){
    // Any endpoint violating the target X threshold, through the
    // first Z>=-2790, is reached from at least X=-4594 or is the
    // eastern crossing point itself. All probes in that quarter
    // fit within 70+118 of one of those coordinates.
    Region region={{-4782,-4180},{-4065,-2100},{-3488,-2602}};
    set<int> hits;
    for(int z=-3488;z<=-2602;z+=24){
        Region sub{region.x,region.y,{float(z),float(z+24)}};
        lists(sub,[&](auto& ws){
            for(auto t:ws)if(contact(sub,t,50)!=never){
                hits.insert(t->id);
                assert(t->y==0&&t->x>=0);
                if(t->id==1374||t->id==1388){
                    assert(t->x==0&&t->z==-1&&t->o==-3251);
                }else if(t->id==1400||t->id==1401){
                    assert(t->x==0&&t->z==1&&t->o==2719);
                    for(auto v:t->v)assert(v.x<=-4588);
                }else{
                    assert(t->id==1390||t->id==1392||t->id==1398||t->id==1399);
                    assert(t->z<=.58*t->x&&266*t->x-154*abs(t->z)>150);
                    bool back=t->id>=1398;
                    for(auto v:t->v)assert(back?v.z>=-2985:v.z<=-2985);
                    assert(abs(t->x-266/hypot(266.,154.))<1e-7);
                    assert(abs(t->z-(back?154:-154)/hypot(266.,154.))<1e-7);
                    assert(abs(t->o-(back?266*4434+154*2985:266*4588-154*3251)/hypot(266.,154.))<.001);
                }
            }
        });
    }
    printf("possible contacts");
    for(int id:hits)printf(" %d",id);
    puts("");
    // A contact on the diagonal gives D >= 15300. Front and
    // back contacts can only increase D. D/N uses the exact
    // integer normal here. Over |x|, |z| < 5000 the difference
    // from the game's scalar probe is <.01. Position additions
    // are allowed .0007 each in length. Even 22 contacts per
    // probe and four probes have ample margin.
    for(auto& g:grid)assert(g.w.size()<=22);
    assert((50-.01-.01-88*.0007)*hypot(266.,154.)>15300);
    // For Z in [-3251,-3000], D <=15300 implies this endpoint
    // lies at least the perpendicular distance from takeoff to
    // the outer edge of the strip, even if no collision occurred.
    double far=78./4*(271.75+20*.16)*1.00001+118;
    assert(far<hypot(427.59+4594,5704.06-3300));
    assert(far<(D(427.59,-5704.06)-15300)/N);
    // Any endpoint with max(D,rear) <= 15300 is west of -4376.
    // Consequently every input position for that step lies within
    // the X strip already checked, including dt along both axes.
    assert(D(-4376,-2985)>15300&&-4376+188<=-4180);
    assert(-2394.03+741-18.75*79< -3129);
    assert(-2398.25+741-18.75*128> -4065);
    test({{-4782,-4594},{-4065,-3129},{-3300,-3201}},0);
    printf("front %lld cells\n",cells);fflush(stdout);
    cells=0;
    test({{-4782,-4280},{-4065,-3129},{-3251,-3000}},1);
    assert(-2394.03+741-18.75*84<=-3228);
    test({{-4782,-4280},{-4065,-3228},{-3000,-2985}},1);
    test({{-4782,-4280},{-4065,-3129},{-2985,-2727}},2);
    printf("diagonal %lld cells\n",cells);
    seam();
    tip();
    // Crossing the band from a previously exterior point.
    assert((271.75+39*.16)*1.00001/4+.01<70);
    assert(15300-70*N-30> -15300);
    assert(D(-4468,-3000)<15300-70*N-30);
    // At the first Z>=-2790 the prior Z is at least -2978.
    // X at that previous point is then above -4490. Neither
    // the rear plate nor any negative-X wall can assist.
    assert(-2790-188>-2985&&rear(-4490,-2790)<15300);
    assert(-4490-70>-4588);
    // For X <= -4525, dx < -35. Any wall assistance adds at
    // most .58*dx to Z. Thus Z<-2727, still inside the
    // checked range. Higher Z already clears the diagonal.
    assert(-2790+70*hypot(1.,.58)-35*.58+.1<-2727);
    assert(rear(-4526,-2727)<15300&&rear(-4525,-2727)>15300);
    printf("ordinary first Z>=-2790 needs X>-4526, previous X>-4490, both rear>=15300\n");
    // Otherwise the first post-quarter behind the diagonal
    // starts with Z < -3251 and ends with Z > -3201.
    // Bound its possible predecessor for each interval of Z.
    for(int k=50;k<=70;k++){
        double x=(154*(k+1)-15300)/266.;
        assert(x<-16);
        assert(x+sqrt(70*70-k*k)<23);
        assert(k-sqrt(70*70-x*x)> -19);
    }
    int lo=1<<20,hi=-lo;
    for(int a=-32768;a<32768;++a){
        constexpr double vmax=(270.961+32*.16)/4;
        if(vmax*cs(a)<49.99||-vmax*sn(a)<15.99)continue;
        if(vmax*(154*cs(a)-266*sn(a))<15300-10)continue;
        lo=min(lo,a);hi=max(hi,a);
    }
    printf("corner predecessor X (-4588,-4565), Z (-3270,-3251), next yaw [%d,%d]\n",lo,hi);
    fflush(stdout);
    assert(lo>=-8144&&hi<0&&lo<=hi);
    corridor();
    early();
    approach();
}
}
int main(){init();east::run();}

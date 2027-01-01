// A heading-indexed affine upper envelope for the remaining flight.
// See docs/t11-price.md. Static calculation, no initial game state.
#define T11_ROAD_LIBRARY
#include "t11_road.cpp"
namespace price {
using namespace road;
constexpr int N=3700,C=1800;
constexpr int left=C,right=C+24;
constexpr double inf=1e8;
// From the quarter crossing the tunnel mouth to rebound, every
// correction has positive Z component at most .029 of its length.
// Inspect each wall already in the game grid at a radius-50 probe.
void projection(){
    set<int> ids;
    for(auto& cell:grid)for(auto t:cell.w){
        if(ids.count(t->id))continue;
        if(t->low> -2500||t->high< -4600)continue;
        bool outside=true;
        for(auto p:t->v)outside&=p.x> -4300;
        if(outside)continue;
        outside=true;
        for(auto p:t->v)outside&=p.z< -2300;
        if(outside)continue;
        outside=true;
        for(auto p:t->v)outside&=p.z>2400;
        if(outside)continue;
        assert(t->z<=.028&&hypot(t->x,t->z)>.999);
        ids.insert(t->id);
    }
    printf("Tunnel normals through rebound");
    for(auto x:ids)printf(" %d",x);
    puts("");
}
struct Entry { double x,z,xu,zl;int a,b;double s; };
vector<Entry> entries;
double caps[3][N];
void load_caps(const char* path){
    ifstream in(path);string row;
    int count=0;
    while(getline(in,row)){
        int m,yaw;double s;
        if(sscanf(row.c_str(),"budget 116.000 m %d yaw %d speed %lf",&m,&yaw,&s)!=3)continue;
        assert(m>=85&&m<=87&&yaw%16==0&&s>0);
        caps[m-85][C+(yaw+13824)/16]=s+.001;
        count++;
    }
    assert(count);
}
struct Data{
    // The adjusted speed v + .002*(yaw mod 16) is in [L,H].
    double L[65],H[65],W[N],F[N];
    void init(){
        for(int j=0;j<N;j++){
            W[j]=-sn(16*(j-C)-13824);F[j]=cs(16*(j-C)-13824);
            assert(hypot(W[j],F[j])<1.000002);
        }
        for(int i=0;i<=64;i++){
            L[i]=260.-2.9*i;H[i]=271.+.2*i;

        }
    }
} data;
struct Line {double lo[3][N],hi[3][N];};
struct Workspace {Line a,b,t;};
using Coef=array<double,9>;
struct Flight{
    Timing h;
    int b,e,m;
    int branch,fp=0,lp=0,ft=104,lt=128,joint=7;
    double L[65],U[65][67],VV[65][67];
    double mix=0;
    bool west;
    Workspace& w;
    Flight(Timing y,int mode,Workspace& w):h(y),b((y.p+3)/4),e(b+y.k),m(b+y.n),branch(mode),west(mode==1),w(w){
        Engine limit(y);
        if(branch==4){b=e=m=33;h.p=132;}

        for(int i=0;i<=e;i++){
            double extra=0;
            for(int j=b+1;j<=m;++j)extra+=j<i?2.86*(i-j):.16*(j-i);
            double need=(5653-h.hi-.7*(m-e)-extra-2.)/h.n;
            L[i]=min(data.H[i]-.1,max({data.L[i],i?limit.low[i]-.1:0.,need}));

            if(branch==4)L[i]=data.L[i];
            if(i==0)continue;
            for(int j=0;j<67;j++){
                auto g=[&](double x){return (x+.16-cost[j]-L[i])/(data.H[i]-L[i]);};
                U[i][j]=g(L[i-1]);VV[i][j]=g(data.H[i-1]);
            }
        }
    }
    double score(Coef c){
        auto [px,pz,tx,tz,bx,bz,sx,nz,dd]=c;
        if(mix>0){px=pz=0;}
        nz=clamp(nz,0.,1.);
        tx=max(tx,bx);
        if(west){px=max(px,tx);pz=min(pz,tz);}
        // Keep a post-impact X observation inside the first ten updates.
        double dx=sx+dd;
        assert(branch==4||(e>=b+10&&h.p>=128));
        double need=sx*6385+nz*5770-117.001*hypot(sx,nz)+(1-nz)*h.dz;
        bool sides=(h.n>=23&&h.n<=25&&h.lo>=-1007&&h.hi<=774)||(h.n==26&&h.p<=131&&h.lo>=-1668&&h.hi<=-1083);
        if(!sides)dx=sx;
        need+=(bx-dx)*(bx>=dx?(sides?5895:5845):(sides?6819:6870))+(bz-nz)*(bz>=nz?h.lo:h.hi);
        need+=(dx-sx)*(dx>=sx?(sides?5895:5845):(sides?6819:6870));
        if(west)need+=min((px-tx)*4895-(pz-tz)*3229,(px-tx)*5000-(pz-tz)*3112);
        else need+=(px-tx)*(px<tx?4588:(lp<=97?4570:4565))-(pz-tz)*(pz>=tz?(lp<=97?3262:3270):3251);
        // Use Z at the preceding quarter if multiplying by a negative
        // number. The X observation remains at the crossing.
        need+=(tx-bx)*5845-(tz-bz)*1824;
        double wall=max({hypot(px,pz),hypot(tx,tz),hypot(bx,bz)});
        double pay=branch==3&&lp<=97?hypot(min(0.,px),min(0.,pz)):hypot(px,pz);
        auto late=[](double x,double z){return z>0?abs(x)+.029*z:hypot(x,z);};
        pay=max({pay,hypot(tx,tz),late(bx,bz),late(tx,bz)});
        wall=max(wall,hypot(tx,bz));
        need-=116*pay+2*max({wall,hypot(sx,1.),hypot(dx,1.)});
        assert(fp>=1&&lp<=120);
        if(branch==4){
            assert(px>=0&&tx>=px&&pz>=0&&tz<=0&&bx==0&&bz==1);
            need=4895*px+301*(tx-px)-3300*pz+2510-118*max({hypot(px,pz),hypot(tx,tz),hypot(tx,1.)});
        }
        auto* out=&w.a;auto* next=&w.b;auto& temp=w.t;
        auto& [oldL,H,W,F]=data;
        // Once freefall begins the heading is fixed.
        int l=left-33*e,r=right+33*e;
        assert(l>=0&&r<N);
        int n=m-e;
        for(int k=l;k<=r;k++){
            double dot=max(0.,sx*W[k]+nz*F[k]);
            double side=abs(sx*F[k]-nz*W[k])*10.001;
            double addon=0;
            for(int j=1;j<=n;j++){
                double a=1.5*j*dot;
                addon+=min(side,1.000002*hypot(a,side)-a)+dot*(.16*j);
            }
            next->lo[2][k]=n*dot*L[e]+addon;
            next->hi[2][k]=n*dot*H[e]+addon;
        }
        for(int i=e;i>=1;i--){
            int first=4*i-3,last=i==b?h.p:4*i;
            double len=.25*(last-first+1);
            bool active[3]={first<=lp,last>=fp&&first<=lt,last>=ft};
            V hv[]={{px,pz},{tx,tz}, i<=b?V{bx,bz}:V{i<=b+joint?dx:sx,1.}};
            for(int a=0;a<3;a++)if(active[a]){
                bool keep=a==2||last<(a?lt:lp);
                bool cross=a<2&&last>=(a?ft:fp);
                assert(keep||cross);
                double* lo=temp.lo[a];double* hi=temp.hi[a];
                for(int k=l;k<=r;k++){
                    double p=len*(W[k]*hv[a].x+F[k]*hv[a].z);
                    lo[k]=keep?next->lo[a][k]+p*L[i]:-inf;
                    hi[k]=keep?next->hi[a][k]+p*(p>=0?H[i]:L[i]):-inf;
                    if(cross){
                        double raw=W[k]*hv[a].x+F[k]*hv[a].z;
                        double aft=W[k]*hv[a+1].x+F[k]*hv[a+1].z;
                        int start=max(first,(a?ft:fp))-first+1,stop=min(last,(a?lt:lp))-first+1;
                        double q=.25*(raw-aft)*(raw>=aft?stop:start)+len*aft+
                            (a==1&&tz<bz?.25*(bz-tz)*F[k]:0.);
                        lo[k]=max(lo[k],next->lo[a+1][k]+q*(L[i]));
                        hi[k]=max(hi[k],next->hi[a+1][k]+q*(q>=0?H[i]:L[i]));
                    }
                }
                if(branch==3&&first<=fp+1&&last>=lp+1){
                    for(int k=l;k<=r;k++){
                        int yaw=16*(k-C)-13824;
                        int maxA=lp<=84?-6689:lp<=85?-6385:lp<=86?-6209:lp<=87?-6049:lp<=91?-5073:lp<=97?-3441:-2913;
                        int minA=lp<=87?-7680:lp<=91?-7696:lp<=97?-7728:-7920;
                        if(yaw+15<minA||yaw>maxA)lo[k]=hi[k]=-inf;
                    }
                }
                if(i==22&&mix>0){
                    assert(fp>=85&&lp<=87&&a==0);
                    double upper=-inf;
                    for(int k=l;k<=r;k++){
                        double bound=0;
                        for(int h=fp;h<=lp;h++)bound=max(bound,caps[h-85][k]);
                        if(bound==0||bound+.03<L[i])continue;
                        double high=lo[k]+(hi[k]-lo[k])*(bound+.03-L[i])/(H[i]-L[i]);
                        upper=max(upper,high);
                    }
                    return (need-upper-1.e-5)/max(1.,wall);
                }
                auto* x=out->lo[a];auto* y=out->hi[a];
                fill(x+l+33,x+r-32,-inf);fill(y+l+33,y+r-32,-inf);
                for(int j=-33;j<=33;j++){
                    double p=U[i][33-j],q=VV[i][33-j];
                    #pragma omp simd
                    for(int k=l+33;k<=r-33;k++){
                        double a0=lo[k+j],d=hi[k+j]-a0;
                        x[k]=max(x[k],a0+p*d);
                        y[k]=max(y[k],a0+q*d);
                    }
                }
            }
            // The movement containing the step after the B precursor
            // must point through the diagonal gap.
            swap(out,next);l+=33;r-=33;
        }
        double best=999;
        for(auto t:entries){
            double target=need+px*(px>=0?t.x:t.xu)-pz*(pz>=0?t.z:t.zl)-1.e-5;
            for(int k=t.a;k<=t.b;k++){
                double a=next->lo[0][k],d=next->hi[0][k]-a;
                if(a<=-inf/2)continue;
                assert(d>=0);
                if(d<1.e-9){if(a>=target-.000001)best=min(best,260.);continue;}
                double price=max(L[0],L[0]+(H[0]-L[0])*(target-a)/d)-.03;
                if(price<=t.s+.00001)best=min(price,best);
            }
        }
        return best;
    }
};
void read_entries(const char* path){
    ifstream in(path);string line;
    while(getline(in,line)){
        if(line.rfind("floor ",0))continue;
        int f,x,z,count,yl,yh;
        double xl,xh,ylow,yhigh,zl,zh,sl,sh;
        assert(sscanf(line.c_str(),"floor %d X %d Z %d leaves %d X [%lf,%lf] Y [%lf,%lf] Z [%lf,%lf] launch [%lf,%lf] yaw [%d,%d]",
           &f,&x,&z,&count,&xl,&xh,&ylow,&yhigh,&zl,&zh,&sl,&sh,&yl,&yh)==14);
        assert(f==1028&&yl>=-13824&&yh<=-13440);
        entries.push_back({xl-.000001,zh+.000001,xh+.000001,zl-.000001,C+((yl+13824)>>4),C+((yh+13824)>>4),sh+.000001});
    }
    assert(entries.size()==55);
}
// Fixed nonnegative combinations of endpoint inequalities. The weights
// on each movement can have either sign. No optimization is run here.
struct Band{ int first,last; };
const Band phases[]={{82,88},{89,109},{85,85},{86,86},{87,87},{88,91},{92,109}};
const Coef west[]={
    {.30617495,.18811195,-.08023094,0,-.05622067,0,-.0511314,1.,-.00536053},
    {-.31490584,.29671363,.05623717,-.09328902,-.07655232,-.03923950,-.08802394,1.,.00045757},
    {1.068,.115,.0019,.96735,-.07338,1.00246,-.07303,.86577,0},
    {1.07,.116,.0019,.969,-.073,1.,-.073,1.,0},
    {1.03733,.17394,.05199,1.05817,-.11176,1.13556,-.0593,.99999,-.05247},
    {.99636,.19286,.19852,.94491,-.07749,1.08932,-.07582,.92058,-.001},
    {1.474,.221,-.117,.929,-.117,.928,-.119,1,0}
};
const Coef cut[]={
    {.16205722,-.15177542,.13118035,-.0639684,-.0954257,.04613682,-.09515302,1.,-.0002464},
    {.12974594,-.17356626,.4909432,-.37508651,-.10842155,-.00071524,-.10499578,.88580715,-.00285467},
    {.11660976,-.1592099,-.44136077,.04824169,-.06295262,.04791076,-.06510539,1.,.00074007},
    {.00762228,-.19727525,.51893289,.02203674,-.08524365,.36673032,-.08689407,1.,.00112935},
    {.34357021,-.18974278,.66140315,.17234306,-.04760205,.57644932,-.05069698,.57556431,0},
    {.13195085,-.12614031,.77118344,.01197497,-.16241218,.55164525,-.15382927,.62830956,-.00003669},
    {2.39384,.53925,1.03683,.31946,-.1544,.98208,-.1544,.98208,0},
    {.77948,0,1.00523,.34472,-.13809,.9813,-.13779,.98137,0},
    {.4935,0,1.13781,.40549,-.18002,1.12729,-.15128,.99983,-.0371},
    {2.34679,.58842,1.07668,.53672,-.07972,1.18982,-.03044,.01311,-.04928},
    {.19297,-.19232,.92079,.46459,-.0654,1.01509,-.02848,.01164,-.03691},
    {.12669,-.12628,1.13622,.36533,-.12076,1.0994,-.03693,.0075,-.0837},
    {1.12644,.10763,1.13156,.1757,-.11647,.97567,-.11623,.97554,0},
    {.14824,-.14948,1.23437,.24665,-.15351,1.11266,-.06794,.98118,-.08708},
    {.0815,0,1.21475,.44852,-.28608,1.25981,-.0995,.81194,-.18717},
    {.16749,0,1.10666,.62661,-.13967,1.36268,-.06287,.73297,-.07686},
    {1.16675,.08183,1.22693,.20468,-.14466,.99286,-.14506,.99526,-.00024},
    {1.96874,.40952,.75258,-.21683,-.12246,.77272,-.12132,.77288,-.00133},
    {.78810,.00883,.97189,.14770,-.10154,.97494,-.1014,.70858,0}
};
const Band door[]={{104,111},{112,113},{114,115},{116,128}};
const Coef suffix[]={
    {0,0,2.70,.64,-.59,.38,-.21,.37,-.35},
    {0,0,1.89,.35,-.17,.98,-.17,.99,0},
    {0,0,2.48,1.29,-.285,.16454,-.037,.014,-.25},
    {0,0,1.24,-.245,.001,3.198,.001,.001,0},
    {0,0,4.18,.97,-.01,5.76,-.01,0,0},
    {0,0,1.15,1.012,-.349,-2.24,-.149,1,-.199},
    {0,0,.3914,.47224,-.2885,-2.6715,-.1133,.4485,-.175},
    {0,0,5.0,4.37,-.112,-.075,-.11,.827,0},
    {0,0,1.43,.14,-.114,1.845,-.114,1,0}
};
struct Row {double p[7]{};unsigned live[3]{};};
// An east crossing, followed by a retreat below -3300 and then a
// west crossing, is not covered by the ordinary first-west calculation.
// Price all such histories with the weaker q132 requirement Z>=-790.
void looptest(){
    using patch1033::B;
    // Between the two crossings a trip in <=3 quarters has length
    // <=328 and westward displacement >=301. No point can move 140
    // in Z from its start. Up to a first west push X>=-4806, too.
    assert(hypot(301.,140.)>328.);
    for(auto& cell:grid)for(auto t:cell.w){
        if(t->x>=0||t->low> -2700||t->high< -4000)continue;
        for(int x=-4806;x<=-4567;x+=8)for(int z=-3440;z<=-2972;z+=8){
            B X(x,x+8),Z(z,z+8),Y(-4000,-2700);
            B d=X*t->x+Y*t->y+Z*t->z+t->o;
            if(d.l>50||d.h< -50)continue;
            B p=t->proj?Z*(-1.f):X;bool miss=false;
            for(int j=0;j<3;j++){
                B v=(B(t->h[j])-Y)*t->du[j]-(B(t->u[j])-p)*t->dh[j];
                if(!t->pos)v=v*(-1.f);
                miss|=v.l>0;
            }
            assert(miss);
        }
    }
    // Weights through the east crossing (a,.45a), then (a+c,-a*d)
    // until the west crossing, then (0,1). Change the Z price on the
    // crossing quarter itself, so the second Z observation is earlier.
    for(int t=83;t<=98;t++){
        Workspace w;Flight f({132,25,16,-1007,-723,4000},4,w);
        f.ft=f.lt=t;f.fp=79;f.lp=t-4;
        double a=t<=84?1.:t<=88?1.5:t==89?1.:t<=91?.75:.5;
        double c=(t<=84||(87<=t&&t<=94))?.4:0;
        double d=(t>=88&&t<=93)?1.5:1.;
        double bound=f.score({a,.45*a,a+c,-a*d,0,1,0,0,0});
        printf("Recrossing quarter %d launch %.8f\n",t,bound);
        assert(bound>269.65);
    }
}
void all(const char* old){
    T.init();data.init();looptest();
    auto a=timings(269.957,25.55,-2398.25,-2394.03);
    assert(a.size()==102);
    ifstream in(old);string ln;
    while(getline(in,ln)&&ln.find("timings 102 tests 81")==string::npos){}
    vector<Row> result(a.size());
    for(int i=0;i<102;i++){
        int p,n,k;double ae,aw;assert(in>>p>>n>>k>>ae>>aw);
        assert(a[i].p==p&&a[i].n==n&&a[i].k==k);
        assert(128<=p&&p<=141);
        for(int j=0;j<7;j++)result[i].p[j]=(j<2?(p>=133?max(269.65,aw):aw):ae)-.000001;
    }
    #pragma omp parallel num_threads(3)
    {
      Workspace w;
      #pragma omp for schedule(dynamic)
      for(int i=0;i<102;i++){
        Timing r=a[i];r.dz+=1.9*4825./456;
        for(int j=0;j<7;j++){
            double& v=result[i].p[j];
            if(v>269.8711){v=999;continue;}
            Flight f(r,j<2?1:3,w);
            f.fp=phases[j].first;f.lp=phases[j].last;
            if(j<2&&r.p>=133)f.lp=min(f.lp,98);
            if(j<2){
                for(auto c:west)v=max(v,f.score(c));
            }else{
                for(auto c:cut){v=max(v,f.score(c));if(v>269.8711)break;}
                if(j<=4&&v<=269.8711){
                    f.mix=1;
                    for(int s=0;s<4;s++){
                        f.ft=door[s].first;f.lt=door[s].last;
                        bool live=true;
                        for(auto c:suffix)if(f.score(c)>.0001){live=false;break;}
                        if(live)result[i].live[j-2]|=1u<<s;
                    }
                    if(!result[i].live[j-2])v=999;
                }
            }
            if(v>269.8711)v=999;
        }
      }
    }
    double minW=999,minB=999,focus=999;
    printf("p n k W82 W89 B85 B86 B87 B88 B92 openings85/86/87\n");
    for(int i=0;i<102;i++){
        auto r=a[i];auto row=result[i];printf("%3d %2d %2d",r.p,r.n,r.k);
        for(double v:row.p)printf(" %12.7f",v);
        printf(" %x%x%x\n",row.live[0],row.live[1],row.live[2]);
        minW=min(minW,min(row.p[0],row.p[1]));
        double v=*min_element(row.p+2,row.p+7);
        minB=min(minB,v);
        if(r.p==133&&r.n==25&&r.k==16)focus=v;
    }
    printf("West %.9f B85+ %.9f B85+ at 133/25/16 %.9f\n",minW,minB,focus);
    // A and the B84 threshold are separate, checked outside this file.
    for(double cost:{minW,minB,focus}){
        if(cost<999)trade::bound((floor(cost*1e5)-1)*1.e-5,268.89971923828125f);
    }
}
}
#ifndef T11_PRICE_LIBRARY
int main(int argc,char**argv){
    assert(argc==5);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    price::projection();price::read_entries(argv[2]);
    price::load_caps(argv[3]);price::all(argv[4]);
}
#endif

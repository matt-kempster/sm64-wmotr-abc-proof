// Time-resolved projection of 1033 single flights. No state preparation.
// The report uses --ordinary only. Other modes explore possible weights
// and do not establish that a particular movement or flight is possible.
#define T11_ROAD_LIBRARY
#include "t11_road.cpp"
namespace q133 {
using namespace road;
constexpr int N=5000,C=N/2;
constexpr double huge=1e13;
constexpr double gain=.16;
struct Band {
    double lo,hi;
    double lesser(double c)const{return c*(c>=0?lo:hi);}
    double greater(double c)const{return c*(c>=0?hi:lo);}
};
struct Rect {
    Band w,z;
    double lesser(V v)const{return w.lesser(v.x)+z.lesser(v.z);}
};
struct Slab {
    int a,b;
    bool valid()const{return a<=b;}
    double first(int j)const{return .25*clamp(a-4*j+4,0,4);}
    double last(int j)const{return .25*clamp(b-4*j+4,0,4);}
};
struct Launch {
    Band x={427.94,444.18},z={5704.21,5712.16};
    int lo=-13819,hi=-13440;
    double cap=270.961;
};
struct Gear {
    double w[N],z[N],d[N],t[N];
    Gear(){
        for(int k=0;k<N;k++){
            w[k]=-sn(16*(k-C)-13824);
            z[k]=cs(16*(k-C)-13824);
            assert(hypot(w[k],z[k])<1.000002);
        }
    }
};
enum Side {WEST,EAST,CORNER,BASIC,SEAM};
constexpr const char*name[]={"west","east","corner","basic","seam"};
struct Cross {
    Rect r;
    Slab q;
    bool wPos;
    // At the first crossing in a run, the preceding post-quarter
    // need not be near the wall but still has Z below the threshold.
    double prev;
};
Cross gate(int side){
    switch(side){
        case WEST:return {{{4895,8200},{-3300,-3112}},{82,109},true,-3300};
        case EAST:return {{{-8200,4526},{-2790,-2602}},{40,110},false,-2790};
        case CORNER:return {{{4565,4588},{-3270,-3251}},{78,110},false,0};
        case SEAM:return {{{-8200,4461},{-2990,-2989}},{83,83},false,0};
        default:return {{{-8200,4594},{-3300,-3112}},{33,107},false,-3300};
    }
}
Cross opening={{{5845,8200},{-1824,-1636}},{104,128},true,-1824};
// Cone prices for P, T, B, G and F, plus fractions for the Z endpoint
// of the crossing versus the preceding quarter. F.z + G.z = 1.
using A=array<double,10>;
struct Row {
    V v[4];
    int n=0;
    double norm=0;
    void add(V r){
        for(int i=0;i<n;i++)if(v[i].x==r.x&&v[i].z==r.z)return;
        assert(n<4);v[n++]=r;
        norm=max(norm,r.norm());
    }
};
struct Game {
    Timing h;
    int side,b,end,last;
    Gear& g;
    Cross pillar,door;
    Rect bounce;
    Launch start;
    double correction=116;
    int mid=8;
    bool pickupDistance=false;
    double low[68];
    Game(Timing r,int s,Gear&m):h(r),side(s),b((r.p+3)/4),end(b+r.k),last(b+r.n),
        g(m),pillar(gate(s)),door(opening),bounce{{5845,6870},{r.lo,r.hi}}{
        door.q.b=min(door.q.b,h.p);
        Engine e(r);
        for(int i=1;i<=last;i++)low[i]=max(e.low[i],260.11676-2.86*i);
    }
    double lower(A a,bool fast=false){
        auto [px,pz,tx,tz,bx,bz,nx,nz,pf,tf]=a;
        nx=-abs(nx);nz=abs(nz);
        pf=clamp(pf,0.,1.);tf=clamp(tf,0.,1.);
        if(side!=CORNER){
            px=pillar.wPos?abs(px):-abs(px);
            if(!pillar.wPos)pz=abs(pz);
        }
        tx=abs(tx);
        if(!pillar.prev||pz>=0)pf=0;
        if(tz>=0)tf=0;
        V p{px,pz},t{tx,tz},u{bx+nx,bz};
        double need=start.x.lesser(px+tx+bx+nx)+start.z.lesser(pz+tz+bz);
        need+=bounce.lesser({bx,bz});
        need+=6819*nx+nz*(pickupDistance?5653-bounce.z.hi:h.dz);
        need+=pillar.prev*(pz*pf)+door.prev*(tz*tf);
        double c=pillar.r.lesser({px,pz*(1-pf)});
        if(side==WEST&&pz<0)c=min(4895*px-3229*pz*(1-pf),5000*px-3112*pz*(1-pf));
        if(side==EAST){
            // -W + 154/266 Z >= -4434 + (15300-154*2985)/266
            // enclose the two vertices of the lower envelope.
            c=min(4490*px-2790*pz,4526*px-2728*pz);
        }
        need+=c;
        c=door.r.lesser({tx,tz*(1-tf)});
        if(tz<0)c=min({5845*tx-1773*tz*(1-tf),5895*tx-1749*tz*(1-tf),
                       5916*tx-1636*tz*(1-tf)});
        need+=c;
        // Each pre-impact wall correction is charged at the largest
        // possible coefficient norm. Non-contact roundoff is separate.
        double left[68],weight=0,add=0,rho[68];
        Row all[68];
        double wall=0,maxWeight=0;
        for(double f:{0.,pf})for(double k:{0.,tf}){
            for(int ip:{0,1})for(int it:{0,1}){
                V r=u;
                if(ip)r=r+V{px,pz*(1-f)};
                if(it)r=r+V{tx,tz*(1-k)};
                if(ip&&(!it||k>0))continue;
                if(!ip&&f>0)continue;
                if(!it&&k>0)continue;
                if(ip&&side==CORNER&&pillar.q.a>=79&&pillar.q.b<=97){
                    r.x=min(r.x,0.);r.z=min(r.z,0.);
                }
                wall=max(wall,r.norm());
            }
        }
        for(int i=last;i>=1;i--){
            auto& row=all[i];
            if(i>b)row.add({i<=b+mid?nx:0,i<=end||pickupDistance?nz:0});
            else{
                auto add=[&](int qp,int qt){
                    V r=u*(.25*clamp(h.p-4*i+4,0,4));
                    auto contrib=[&](int q,V v,double f){
                        int n=clamp(q-4*i+4,0,4);
                        return V{v.x*n*.25,v.z*(n-(q>4*i-4&&q<=4*i?f:0))*.25};
                    };
                    r=r+contrib(qp,p,pf)+contrib(qt,t,tf);
                    row.add(r);
                };
                Slab P=pillar.q,Q=door.q;
                add(P.a,Q.a);add(P.b,Q.a);add(P.a,Q.b);add(P.b,Q.b);
            }
            // Any nonnegative speed multiplier works. A coefficient
            // near the likely projection reduces slack for a glancing
            // movement without excluding other headings.
            int aim=i<=22?-13800+i*154:min(0,-10412+(i-22)*510);
            if(side==CORNER)aim+=800;
            rho[i]=0;
            for(int j=0;j<row.n;j++)rho[i]=max(rho[i],-double(sn(aim))*row.v[j].x+cs(aim)*row.v[j].z);
            double a=rho[i];weight+=a;left[i]=weight;add+=gain*i*a;
            maxWeight=max(maxWeight,row.norm);
        }
        need-=correction*wall+2*max(maxWeight,wall);
        if(fast)return -1e9;
        auto& [W,Z,D,M]=g;
        fill_n(D,N,huge);
        int l=C+((start.lo+13824)>>4),r=C+((start.hi+13824)>>4);
        fill(D+l,D+r+1,0.);
        for(int i=1;i<=end;i++){
            l-=33;r+=33;
            assert(l>=33&&r+33<N);
            fill(M+l,M+r+1,huge);
            for(int j=-33;j<=33;j++){
                double dc=left[i]*cost[j+33];
                #pragma omp simd
                for(int k=l;k<=r;k++)M[k]=min(M[k],D[k+j]+dc);
            }
            auto& row=all[i];
            V v=row.v[0];
            double hi=start.cap+gain*i;
            #pragma omp simd
            for(int k=l;k<=r;k++){
                double d=rho[i]-v.x*W[k]-v.z*Z[k];
                D[k]=M[k]+min(low[i]*d,hi*d);
            }
            for(int j=1;j<row.n;j++){
                v=row.v[j];
                #pragma omp simd
                for(int k=l;k<=r;k++){
                    double d=rho[i]-v.x*W[k]-v.z*Z[k];
                    D[k]=min(D[k],M[k]+min(low[i]*d,hi*d));
                }
            }
            if(side==CORNER&&pillar.q.a/4==pillar.q.b/4&&i==pillar.q.a/4+1){
                for(int k=l;k<=r;k++)if(Z[k]*(start.cap+gain*i)/4+.01<50||W[k]<=0||
                  -13824+16*(k-C)+15< -7920||-13824+16*(k-C)> -2913)D[k]=huge;
            }
        }
        for(int i=end+1;i<=last;i++){
            V v=all[i].v[0];
            for(int k=l;k<=r;k++){
                double c=v.x*W[k]+v.z*Z[k],s=10.001*abs(v.x*Z[k]-v.z*W[k]);
                double f=1.5*left[i];
                double d=rho[i]-c;
                D[k]+=min(low[i]*d,(start.cap+gain*i)*d)-min(s,sqrt(s*s+f*f)*1.000002-f);
            }
        }
        if(weight<1e-6)return -huge;
        return (need-add+*min_element(D+l,D+r+1))/weight-15*rate;
    }
};
struct Trial {double r; A x;};
Trial tune(Game& e,A start,int count){
    auto check=[&](A x){return Trial{e.lower(x),x};};
    const A scale={.12,.12,.20,.20,.03,.08,.03,.18,.3,.3};
    array<Trial,11> v;
    v[0]=check(start);
    for(int i=0;i<10;i++){
        A q=start;q[i]+=scale[i];v[i+1]=check(q);
    }
    for(int n=0;n<count;n++){
        sort(v.begin(),v.end(),[](auto a,auto b){return a.r>b.r;});
        A c{};
        for(int i=0;i<10;i++)for(int j=0;j<10;j++)c[j]+=.1*v[i].x[j];
        auto attempt=[&](double t){
            A a{};for(int j=0;j<10;j++)a[j]=c[j]+t*(c[j]-v[10].x[j]);
            return check(a);
        };
        auto a=attempt(1);
        if(a.r>v[0].r){
            auto b=attempt(1.8);v[10]=a.r>b.r?a:b;
        }else if(a.r>v[9].r)v[10]=a;
        else{
            auto b=attempt(-.5);v[10]=a.r>b.r?a:b;
        }
    }
    return v[0];
}
vector<Timing> cases(){
    T.init();
    auto a=timings(269.957,25.55,-2398.25,-2394.03);
    for(auto& r:a)r.dz+=1.9*4825./456;
    return a;
}
A initial(int side){
    if(side==WEST)return {.8,-.75,.12,-.066,0,1,-.028,1,1,1};
    return {-.4,.55,.68,-.58,0,.65,-.016,.65,0,1};
}
vector<A> bank={
    {-.05,1.187,.026,-.814,.02,.126,-.167,.091,0,1},
    {-.013,1.064,.036,-.698,0,.073,-.172,.147,0,1},
    {-.04,1.015,.275,-1.152,0,.307,-.287,.292,0,1},
    {0,1,.14,-.95,0,.24,-.20,.16,0,1},
    {-.06,.915,.44,-1.09,0,.275,-.317,.243,0,1},
    {0,1,.485,-.98,-.013,.20,-.307,.184,0,1},
    {-.07,.986,.373,-1.25,-.018,.317,-.292,.353,0,1},
    {-.12,.86,.44,-1.24,0,.397,-.309,.262,0,1},
    {0,.9,1,0,0,0,0,0,0,0},
    {0,1.6,1,-.8,0,0,0,0,0,1},
    {0,1,1,-.75,0,.2,-.15,.15,0,1},
    {0,.7,1,-.35,0,0,-.20,.10,0,1},
    {0,0,0,-1,0,1,0,0,0,1},
    {0,0,.3,-1,0,1,0,.2,0,1},
    {0,0,.6,-1,0,1,0,.2,0,1},
    {0,0,1,.62,0,0,0,0,0,0},
    {-.40,.67,.70,-.67,0,0,-.30,.28,0,1},
    {-.46,.50,.75,-.50,0,.02,-.29,.19,0,.62},
    {-.33,.71,.68,-.65,0,0,-.33,.27,0,1},
    {-.47,.60,.75,-.65,0,.08,-.29,.28,0,1},
    {-.34,.59,.68,-.70,0,.11,-.33,.10,0,1},
    {-.51,.36,.81,-.34,0,0,-.25,.18,0,1},
    {-.45,.4,.75,-.35496,0,-.02,-.275,.22,0,1},
    {-.58,.49,.91,-.48,0,0,-.31,.15,0,.7},
    {-.68,.2,.88,-.34,0,.08,-.25,.15,0,.7},
    {-.7,.04,1.1,-.3,0,.15,-.24,.2,0,.9},
    {-.3,.72,.61,-.72,0,0,-.31,.32,0,1},
    {0,1,0,0,0,0,0,0,0,0},
    {0,0,1,-1,0,1,0,.15,0,1},
    {0,0,1,0,0,.1,0,0,0,0},
    {-.15,.3,.5,-.45,0,.20,-.25,.3,0,1},
    {0,0,0,0,0,0,0,1,0,0},
    {0,0,0,0,0,1,0,0,0,0}
};
struct Sweep{
    int checks=0,total=0,open=0;
    double margin=huge;
    int weakP=0,weakT=0;
    vector<array<int,2>> unresolved;
};
void interval(Game& e,int l,int r,Sweep& out,int force=0){
    e.pillar.q={l,r};int t=e.door.q.a;
    double best=-1e8;
    for(auto a:bank){
        best=max(best,e.lower(a));out.checks++;
        if(best>270.962)break;
    }
    if(best>270.962||l==r){
        if(best<out.margin){out.margin=best;out.weakP=l;out.weakT=t;}
        out.total+=r-l+1;
        if(best<=270.962){out.open++;out.unresolved.push_back({l,t});}
    }else{
        int m=(l+r)/2;
        interval(e,l,m,out);interval(e,m+1,r,out);
    }
}
// This narrow report is repeatable without running the broader exploration.
// Each row is a necessary projection. Remaining times are unresolved.
void ordinary(){
    auto a=cases();
    int rows=0;
    for(auto h:a){
        if(h.p!=133||h.n!=25)continue;
        assert(h.k>=12&&h.k<=18&&h.lo>=-1007&&h.hi<=774);
        Gear g;Game e(h,EAST,g);
        Sweep r;
        for(int t=104;t<=128;t++){
            e.door.q={t,t};
            interval(e,gate(EAST).q.a,min(gate(EAST).q.b,t-17),r);
        }
        printf("ordinary 133 25 %d pairs %d open %d min %.9f at %d %d\n",h.k,r.total,r.open,r.margin,r.weakP,r.weakT);
        for(auto [p,t]:r.unresolved)printf("  pending %d %d\n",p,t);
        fflush(stdout);
        assert(r.total==1499&&!r.open&&r.margin>270.97);
        rows++;
    }
    assert(rows==7);
}
void sweep(int s,bool test){
    auto a=cases();
    vector<Sweep> result(a.size());
    #pragma omp parallel for schedule(dynamic) num_threads(3)
    for(int i=0;i<int(a.size());i++){
        auto h=a[i];
        if(test&&!(h.p==133&&h.n==25&&h.k==16))continue;
        if(h.n==26&&h.p>131)continue;
        if(h.n<23||h.p<128||h.p>140)continue;
        Gear g;Game e(h,s,g);
        for(int t=104;t<=128;t++){
            e.door.q={t,t};
            interval(e,gate(s).q.a,min(gate(s).q.b,t-17),result[i]);
        }
        auto d=result[i];
        #pragma omp critical
        {
            printf("%s %d %d %d %.3f %.3f swept %d remaining %d tests %d least %.6f at %d %d\n",
                    name[s],h.p,h.n,h.k,h.lo,h.hi,d.total,d.open,d.checks,d.margin,d.weakP,d.weakT);
            if(test)for(auto [q,t]:d.unresolved)printf("pending %d %d\n",q,t);
            fflush(stdout);
        }
    }
}
void inspect(Game& e,int t,int l,int r,double& minlower,int& evals,vector<int>& open){
    e.door.q={t,t};
    e.pillar.q={l,r};
    double best=-1e8;
    vector<A> selected;
    if(e.side==CORNER){
        selected.push_back({1,.36,0,0,0,0,0,0,0,0});
        selected.push_back({1,.26,0,0,0,0,0,0,0,0});
        selected.push_back({1,.55,0,0,0,0,0,0,0,0});
        selected.push_back({1,.72,0,0,0,0,0,0,0,0});
        selected.push_back({.5,-3.9,7,6.1,0,0,-.35,.93,0,0});
        selected.push_back({-1.67,-1.34,1.88,1.04,0,.05,-.09,1.46,0,1});
        selected.push_back({-2.96,-1.96,3.4,.21,0,1.48,-.31,1.05,1,1});
        selected.push_back({-.71,-.61,.73,-.46,0,.996,0,0,0,1});
        selected.push_back({.5,-1,2.59,1.63,0,-.016,-.257,.37,0,0});
        selected.push_back({.2,-.5,2.44,1.39,0,-.022,-.196,.726,0,0});
        selected.push_back({0,-.13,1.73,.31,0,.13,-.25,1.23,0,0});
        selected.push_back({0,0,1.93,-.96,0,.818,-.045,6.35,0,0});
        selected.push_back({.5,-.5,1.5,0,0,0,-.3,.65,0,0});
        selected.push_back({1,.49,0,0,0,0,0,0,0,0});
        selected.push_back({1,-.2,0,0,0,1,0,.1,0,0});
        selected.push_back({-1,-.5,1,.5,0,0,0,0,0,0});
        selected.push_back({1,.2,.4,-.5,0,1,0,.1,0,1});
        selected.push_back({0,-1.2,0,0,0,1,0,.2,0,0});
    }
    selected.insert(selected.end(),bank.begin(),bank.end());
    for(auto a:selected){
        double v=e.lower(a);evals++;
        best=max(v,best);
        if(best>270.962)break;
    }
    if(best>270.962||l==r){
        minlower=min(minlower,best);
        if(best<=270.962)open.push_back(l);
    }else{
        int m=(l+r)/2;
        inspect(e,t,l,m,minlower,evals,open);
        inspect(e,t,m+1,r,minlower,evals,open);
    }
}
void scan(int s,int count=0){
    auto a=cases();
    Timing h=*find_if(a.begin(),a.end(),[](auto r){return r.p==133&&r.n==25&&r.k==16;});
    #pragma omp parallel for schedule(dynamic) num_threads(3)
    for(int t=104;t<=128;t++){
        Gear g;
        Game e(h,s,g);
        int l=e.pillar.q.a,r=min(t-17,e.pillar.q.b);
        double lower=1e6;int evals=0;
        vector<int> open;
        inspect(e,t,l,r,lower,evals,open);
        #pragma omp critical
        {
            printf("%s t %d cases %d evals %d min %.4f open %zu",name[s],t,r-l+1,evals,lower,open.size());
            for(int j:open)printf(" %d",j);
            puts("");fflush(stdout);
        }
        if(!open.empty()&&count>0){
            for(int q:open){
                e.pillar.q={q,q};
                auto v=tune(e,s==CORNER?A{0,.4,.8,-.6,0,.4,-.2,.25,0,1}:bank.front(),count);
                #pragma omp critical
                {
                    printf("q %d t %d %.6f {",q,t,v.r);for(double u:v.x)printf("%.5f,",u);
                    puts("},");fflush(stdout);
                }
            }
        }
    }
}
void explore(int count){
    auto a=cases();
    Timing h=*find_if(a.begin(),a.end(),[](auto r){return r.p==133&&r.n==25&&r.k==16;});
    printf("rebounds Z %.5f..%.5f gate %.5f\n",h.lo,h.hi,h.dz);
    #pragma omp parallel num_threads(3)
    {
        Gear g;
        const int pts[][3]={
            {EAST,66,112},{EAST,69,114},{EAST,74,115},{EAST,77,116},{EAST,68,117},{EAST,70,119},
            {CORNER,84,112},{CORNER,85,112},{CORNER,86,113},{CORNER,87,114},{CORNER,88,115},{CORNER,90,118}};
        #pragma omp for schedule(dynamic)
        for(int i=0;i<12;i++){
            auto [s,q,t]=pts[i];
            Game e(h,s,g);
            e.pillar.q={q,q};
            e.door.q={t,t};
            Trial v{0,{}};
            for(auto a:bank){
                double r=e.lower(a);if(r>v.r)v={r,a};
            }
            for(auto a:{s==EAST?A{-.01,.96,.48,-1.1,0,.3,-.28,.25,0,1}:
                                  A{-.7,.73,.82,-.76,0,.04,-.11,.06,0,1},
                        s==EAST?A{0,1,.6,-.8,0,.1,-.19,.05,0,1}:
                                  A{.01,-.55,.35,-.45,0,1,-.1,.25,0,1}}){
                auto z=tune(e,a,count);
                if(z.r>v.r)v=z;
            }
            #pragma omp critical
            {
                printf("%s q %d t %d %.6f {",name[s],q,t,v.r);
                for(auto x:v.x)printf("%.5f,",x);
                puts("},");fflush(stdout);
            }
        }
    }
}
}
#ifndef T11_Q133_LIBRARY
int main(int argc,char**argv){
    assert(argc>=2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    if(argc==3&&string(argv[2])=="--ordinary"){q133::ordinary();return 0;}
    if(argc>=3&&stoi(argv[2])<0)q133::sweep(-stoi(argv[2]),argc>3);
    else if(argc>=3&&stoi(argv[2])>0)q133::scan(stoi(argv[2]),argc>3?stoi(argv[3]):0);
    else q133::explore(160);
}
#endif

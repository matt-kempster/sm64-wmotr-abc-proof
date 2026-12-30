// Fixed-motion corridor into the observed JP 1585 bounce. The pre-launch
// states are supplied. Equivalent calculator states are not controller paths.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use ordinary floating point with assertions enabled."
#endif
#define PIN_FEED_INVERSE_LIBRARY
#define approach feed_approach
#include "pin_feed_inverse.cpp"
#undef approach
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
#include "first_slide.h"
M a[41];
void load(const char *path){
    ifstream in(path);string row;
    for(int n=-32;n<=40;n++){
        assert(getline(in,row));
        replace(row.begin(),row.end(),',',' ');
        istringstream s(row);
        int j,act,t,b;float vy;
        M m;
        assert(s>>j>>act>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f>>vy>>t>>b);
        if(n>=0){a[n]=m;assert(t==n && b==(n==40));}
    }
    float zz=a[39].z;for(int j=0;j<2;j++)zz+=a[40].s*cs(a[40].a)*.25f;
    assert(zz==a[40].z);
    Air r{a[0]};
    for(int n=1;n<=40;n++){
        int u=r.test(n<=18?13344:11760);
        assert(u==(n==40?2:1));auto m=a[n];
        if(r.m.x!=m.x||r.m.y!=m.y||r.m.z!=m.z||r.m.s!=m.s||r.m.a!=m.a||r.m.f!=m.f){
            r.m.print(stderr);m.print(stderr);fprintf(stderr," diff %d\n",n);abort();}
    }
}

M before{1494.0159912109375f,-1942.505615234375f,-2785.97900390625f,291.2647399902344f,-23215,1541};
Motion motion{};
int fly(M p){
    Air r{p};
    for(int n=1;n<=40;n++){
        int u=r.test(n<=18?13344:11760);
        if(u!=1){
            if(u!=2||n!=40||r.m.f!=1585)return 0;
            assert(r.m.s==a[40].s&&r.m.a==a[40].a);
            if(r.m.x==a[40].x&&r.m.y==a[40].y&&r.m.z==a[40].z)return 3;
            if(abs(r.m.x-a[40].x)<=1.f&&abs(r.m.z-a[40].z)<=1.f)return 2;
            return 1;
        }
    }
    return 0;
}
void reference(){
    motion=slide303(before,-3376,1.f);
    printf("v %.9g %.9g %.9g %d\n",motion.vx,motion.vz,motion.s,motion.yaw);
    Entry e{};assert(startPoint(1541,before.x,before.z,e));
    Contacts c; Exit p; assert(roll(e,motion,c,p));
    p.end.print();printf(" start %s q%d edge %d xyz %.9g %.9g %.9g\n",c.list(true).c_str(),p.q,p.edge,p.preX,p.preY,p.preZ);
    assert(motion.s==a[0].s&&motion.yaw==a[0].a);
    assert(p.end.x==a[0].x&&p.end.y==a[0].y&&p.end.z==a[0].z);
}
int last(int id,float x,float z, M& p){
    auto &t=ts[id];
    float y=t.floor(x,z);
    float h;
    if(floorAt(x,y,z,h)!=id||h!=y)return 0;
    x+=t.y*(motion.vx*.25f);z+=t.y*(motion.vz*.25f);
    wall(x,y+30,z,24,0);wall(x,y+60,z,50,0);
    int f=floorAt(x,y,z,h);
    if(!f||y<=h+100||y+160>=ceiling(x,z,h))return 0;
    p={x,y,z,motion.s,motion.yaw,f};
    return 1+fly(p);
}
struct Range{
    int n=0;float x0=10000,x1=-10000,z0=10000,z1=-10000;
    void add(float x,float z){n++;x0=min(x,x0);x1=max(x,x1);z0=min(z,z0);z1=max(z,z1);}
    void show(){printf(" %d",n);if(n)printf(" [%.5g %.5g] [%.5g %.5g]",x0,x1,z0,z1);}
};
void scan(int stride){
    for(auto &t:ts){
        if(t.y<=.01||t.high< -2032||t.low> -1895)continue;
        int xl=8192,xh=-8192,zl=8192,zh=-8192;for(auto &v:t.v){
            xl=min(xl,v.x);xh=max(xh,v.x);zl=min(zl,v.z);zh=max(zh,v.z);}
        // Their entire X range misses all four backward support boxes.
        if(t.id==759||t.id==760){assert(xh<=-5026);continue;}
        assert(xl>0&&zh<0);
        Range all[6];int cells=0;
        for(int x=xl;x<=xh;x++)for(int z=zl;z<=zh;z++){
            if(!t.contains(x,z))continue;
            float y=t.floor(x,z);if(y< -2032||y> -1895)continue;
            cells++;
            for(int i=0;i<stride;i++)for(int j=0;j<stride;j++){
                float a=x+(x<0?-i:i)/float(stride),b=z+(z<0?-j:j)/float(stride);
                M p;int r=last(t.id,a,b,p);
                for(int l=1;l<=r;l++)all[l].add(a,b);
                if(r==4)all[5].add(p.x,p.z);
            }
        }
        printf("%d cells %d",t.id,cells);for(int k=1;k<6;k++)all[k].show();puts("");
    }
}

void grounded(int stride,const char *dest,const char *cover){
    set<tuple<int,int,int>> kept;
    if(cover){
        ifstream in(cover);string row;assert(in&&getline(in,row));
        while(getline(in,row)){
            replace(row.begin(),row.end(),',',' ');istringstream s(row);
            int q,f,z,l,h;assert(s>>q>>f>>z>>l>>h);
            for(int x=l;x<=h;x++)kept.insert({f,x,z});
        }
    }
    ofstream lines(dest);assert(lines);
    lines<<"start,edge,quarter,z,x_low,x_high,count\n";
    map<tuple<int,int,int,int>,vector<int>> runs;
    map<tuple<int,int,int>,Range> hits;
    long tests=0;
    for(int i=1400*stride;i<1750*stride;i++)
    for(int j=-2890*stride;j< -2500*stride;j++){
        float x=float(i)/stride,z=float(j)/stride,h;
        int id=floorAt(x,-1920,z,h);
        if(id!=1541&&id!=1220)continue;
        Entry e;
        if(!startPoint(id,x,z,e)||!e.airClear||e.prior.size)continue;
        Contacts c;Exit out;
        if(!roll(e,motion,c,out))continue;
        tests++;if(fly(out.end)!=3)continue;
        if(cover)assert(kept.count({out.edge,int(out.preX),int(out.preZ)}));
        auto k=make_tuple(id,out.edge,out.q);
        if(!hits[k].n){
            printf("example from %d through %d q%d %.9g %.9g %.9g (%s) ",id,out.edge,out.q,x,h,z,c.list(true).c_str());
            out.end.print();puts("");
        }
        hits[k].add(x,z);
        runs[{id,out.edge,out.q,j}].push_back(i);
    }
    // Preserve holes. Each horizontal run includes both endpoint samples.
    for(auto &[key,v]:runs){
        auto [id,edge,q,j]=key;
        for(size_t i=0;i<v.size();){
            size_t end=i;
            while(end+1<v.size()&&v[end+1]==v[end]+1)end++;
            lines<<id<<','<<edge<<','<<q<<','<<j/double(stride)<<','<<v[i]/double(stride)<<','<<v[end]/double(stride)<<','<<end-i+1<<'\n';
            i=end+1;
        }
    }
    printf("%ld launches\n",tests);
    for(auto &[k,r]:hits){auto [i,j,q]=k;printf("source %d edge %d q%d",i,j,q);r.show();puts("");}
}

void denseCell(int ix,int iz){
    assert(ts[1220].contains(ix,iz));
    long n=0,match=0,prior=0,miss=0;
    #pragma omp parallel for num_threads(2) reduction(+:n,match,prior,miss)
    for(int a=0;a<8192;a++){
        float x=ix+a/8192.f;
        M prev{};
        bool hit=false;
        for(int b=0;b<4096;b++){
            float z=iz-b/4096.f;
            Entry e{};if(!startPoint(1220,x,z,e)||!e.airClear||e.prior.size)continue;
            prior++;
            Contacts c; Exit p;
            if(!roll(e,motion,c,p)||p.q!=1||c.size!=2||c.hits[0].id!=894||c.hits[1].id!=894)continue;
            n++;auto &m=p.end;
            if(prev.x!=m.x||prev.y!=m.y||prev.z!=m.z||prev.f!=m.f){
                hit=fly(m)==3;prev=m;miss++;
            }
            if(hit)match++;
        }
    }
    printf("query %d %d clear %ld immediate %ld match %ld unique evaluations %ld\n",ix,iz,prior,n,match,miss);
}

Step invert(int q,I y){
    Step r{a[40].x,y,a[40].z};
    for(int n=40;n>=1;n--){
        auto m=a[n];
        float s=m.s*.25f,dx=s*sn(m.a),dz=s*cs(m.a);
        for(int j=n==40?q:4;j>0;j--){
            assert(undo(r,30,50)&&undo(r,150,50));
            I err(-.001f,.001f);
            r.x=r.x-dx+err;
            r.z=r.z-dz+err;
            r.y=r.y+min(18.75f,float(n-1))+err;
        }
        assert(undo(r,30,24)&&undo(r,60,50));
        if(q==2){assert(r.x.meets(a[n-1].x)&&r.y.meets(a[n-1].y)&&r.z.meets(a[n-1].z));}
    }
    return r;
}

void backwardSupport(){
    // int(Y) >= -4155.064454 - 78 on the contact. Include its entire
    // truncation cell and every airborne quarter that could touch it.
    for(int q=1;q<=4;q++){
        Step p=invert(q,{-4234,a[40].y});
        assert(undo(p,60,50)&&undo(p,30,24));
        I err(-.001f,.001f);
        p.x=p.x-I(0,1)*(motion.vx*.25f)+err;
        p.z=p.z-I(0,1)*(motion.vz*.25f)+err;
        printf("q%d pre-support",q);p.show();puts("");
        assert(p.x.l> -5026&&p.y.l> -2032&&p.y.h< -1895);
    }
}
void shift(){
    map<tuple<int,int,int>, Range> by;
    for(int i=-60;i<=330;i++)for(int j=-20;j<=290;j++){
        float x=4573.7958984375f+i*.5f,z=5935.4306640625f+j*.5f;
        float y=ts[1601].floor(x,z),h;
        if(floorAt(x,y,z,h)!=1601)continue;
        Air r{{x,y,z,305.3633117675781f,32573,1601},4,0,2,1};
        // At -25 the recorded direction uses the next table bin.
        int code=1;
        for(int k=-32;k<=-1;k++){
            code=r.test(k==-25?4112:k< -11?4096:16384);
            if(code!=1)break;
        }
        if(!i&&!j)assert(r.m.x==before.x&&r.m.y==before.y&&r.m.z==before.z&&r.m.s==before.s&&r.m.a==before.a);
        if(r.t!=34||code!=-3||(r.m.f!=1220&&r.m.f!=1541))continue;
        Entry e{};if(!startPoint(r.m.f,r.m.x,r.m.z,e)||!e.airClear||e.prior.size)continue;
        auto v=slide303(r.m,-3376,1.f);
        assert(v.s==motion.s&&v.yaw==motion.yaw);
        Contacts c;Exit out;
        if(!roll(e,v,c,out)||fly(out.end)!=3)continue;
        auto &histo=by[{r.m.f,out.edge,out.q}];
        if(!histo.n){printf("shift %.9g %.9g %.9g ",x,y,z);r.m.print();puts("");}
        histo.add(x,z);
    }
    for(auto &[k,v]:by){auto [first,last,q]=k;printf("shifted %d %d q%d",first,last,q);v.show();puts("");}
}

// One concrete example per last-support query if possible. A fresh,
// clear landing is preferable to a bare last-quarter example.
void witnesses(const char*cover,const char*dest){
    ifstream in(cover);ofstream result(dest);string row;
    assert(in&&result&&getline(in,row));
    result<<"floor,ix,iz,last_only_or_better,clear_fresh,x,z,exit_x,exit_y,exit_z\n"<<setprecision(10);
    while(getline(in,row)){
        replace(row.begin(),row.end(),',',' ');istringstream s(row);
        int q,f,z,l,h;assert(s>>q>>f>>z>>l>>h);
        if(f==1584)continue; // Separate mandatory wall and floor test
        assert(q==2&&(f==1220||f==1541));
        for(int x=l;x<=h;x++){
            float u=0,v=0;M air{};bool seen=false,clear=false;
            for(int i=0;i<32&&!clear;i++)for(int j=0;j<32&&!clear;j++){
                float a=x+i/32.f,b=z-j/32.f;
                M p;if(last(f,a,b,p)!=4)continue;
                Entry e{};Contacts c;Exit out;
                clear=startPoint(f,a,b,e)&&e.airClear&&!e.prior.size&&
                      roll(e,motion,c,out)&&out.q==1&&fly(out.end)==3;
                if(!seen||clear){seen=true;u=a;v=b;air=p;}
            }
            result<<f<<','<<x<<','<<z<<','<<seen<<','<<clear;
            if(seen)result<<','<<u<<','<<v<<','<<air.x<<','<<air.y<<','<<air.z;
            else result<<",,,,,";
            result<<'\n';
        }
    }
}
void returns(const char *src,const char *dest){
    ifstream in(src);ofstream result(dest);string line;
    assert(in&&result);
    result<<"bank,batch,id,sample,x,y,z,speed,yaw,floor,same_position,unchanged_slide\n";
    while(getline(in,line)){
        result<<line;
        replace(line.begin(),line.end(),',',' ');istringstream s(line);
        int b,k,i,t;M m;
        assert(s>>b>>k>>i>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f);
        Entry e{};Contacts c;Exit out;
        bool ok=startPoint(m.f,m.x,m.z,e)&&e.airClear&&!e.prior.size&&e.input.y==m.y;
        bool same=ok&&roll(e,motion,c,out)&&out.q==1&&fly(out.end)==3;
        bool actual=false;
        if(ok&&m.s>0){
            auto slide=slide303(m,-3376,1.f);
            if(roll(e,slide,c,out)){
                Air r{out.end};
                for(int n=1;n<=40;n++){
                    int u=r.test(n<=18?13344:11760);
                    if(u==1)continue;
                    actual=u==2&&n==40&&r.m.f==1585&&r.m.x==a[40].x&&r.m.y==a[40].y&&
                           r.m.z==a[40].z&&r.m.a==a[40].a&&r.m.s==a[40].s;
                    break;
                }
            }
        }
        result<<','<<same<<','<<actual<<'\n';
    }
}
#ifndef PSS_AIMCORRIDOR_LIBRARY
int main(int argc,char**argv){
    if(argc==5&&string(argv[2])=="returns"){
        setup();indexCeilings();load(argv[1]);reference();returns(argv[3],argv[4]);return 0;
    }
    assert(argc>=3&&argc<=6);
    setup();indexCeilings();load(argv[1]);reference();backwardSupport();
    scan(2);grounded(2,argv[2],argc>=5?argv[4]:nullptr);shift();
    if(argc==6)witnesses(argv[4],argv[5]);
    if(argc>=4 && string(argv[3])=="dense")
        for(int x=1470;x<=1472;x++)for(int z=-2787;z<=-2783;z++)if(ts[1220].contains(x,z))denseCell(x,z);
    return 0;
}
#endif

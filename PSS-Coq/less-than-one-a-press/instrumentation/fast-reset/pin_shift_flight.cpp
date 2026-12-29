// First grounded slide after a supplied landing. Screen quarter-one
// lower pairs against the airborne 1585 finish in pin_air_tail.cpp.
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"

struct Seed {
    float x,z,s,side;
    int a,d;
    Motion movement()const{
        float vx=s*sn(a)+side*sn(a+16384),vz=s*cs(a)+side*cs(a+16384);
        float old=sqrtf(vx*vx+vz*vz),f=cs(d);
        if(f<0)f*=.5f+.5f*s/100.f;
        float loss=.98f+f*.02f;
        vx+=vz*sn(d)*.05f;
        vz-=vx*sn(d)*.05f;
        float now=sqrtf(vx*vx+vz*vz);
        vx=vx*old/now*loss;
        vz=(vz*old/now+10.f*ts[1220].z)*loss;
        int delta=s16(angle(vz,vx)-a);
        assert(abs(delta)<16384);
        return {vx,vz,sqrtf(vx*vx+vz*vz),s16(a+clamp(delta,-512,512))};
    }
    int launch(Exit& r,Contacts& c)const{
        float h;
        int f=floorAt(x,-1942,z,h);
        Entry e{};
        if((f!=1220&&f!=1541)||!startPoint(f,x,z,e)||!e.airClear||e.prior.size)return 0;
        e.input.s=s;e.input.a=a;
        bool ok=roll(e,movement(),c,r);
        if(c.size<2||c.hits[0].q!=1||c.hits[1].q!=1||c.hits[0].r!=24||
            c.hits[1].r!=24||c.hits[0].id!=894||c.hits[1].id!=1050)return 0;
        return ok?r.q:-1;
    }
};
struct Case{
    Seed start;
    int cut,first,second,third,finish;
    void dump()const{
        printf("seed {%.10g,%.10g,%.10g,%.10g,%d,%d} %d %d %d %d %d\n",
            start.x,start.z,start.s,start.side,start.a,start.d,cut,first,second,third,finish);
        Contacts c;Exit e;
        assert(start.launch(e,c)>0);
        printf("launch q%d %s",e.q,c.list(true).c_str());e.end.print();puts("");
    }
};
struct Best {
    float score=1e9;
    Case line{};
    Air snap{};
    void add(float s,const Case&c,const Air &a){if(s<score)score=s,line=c,snap=a;}
    void dump(const char*label)const{
        printf("%s %.8g\n",label,score);
        if(score<1e9){line.dump();show(snap.m,snap.gap,snap.vy,snap.t);}
    }
};
struct Group{
    int total=0,paired=0,launched=0,low=0,bonk=0,fall=0,prior=0,alive=0,rebound=0,cleared=0,tail=0,hit=0;
    Best near,gap,box,pick;
    void run(Case c){
        total++;
        Contacts p; Exit e;
        int q=c.start.launch(e,p);
        if(!q)return;
        paired++;if(q<0)return;
        launched++;
        Air r{e.end};
        for(int i=1;i<=57;i++){
            // Stop above the air drag threshold used by pin_air_tail.
            if(r.m.s<36.f){low++;return;}
            int a=i<=c.cut?c.first:i<=40?c.second:c.third;
            int out=r.test(a);
            if(i==57){
                if(out!=3||!live(r.m.f))return;
                cleared++;
                if(r.m.s<64.f||!freefall(r,c.finish,ideal,false))return;
                tail++; r.t=65;
                box.add(boxGap(r.m),c,r);
                if(overlap(r.m)>0){hit++;pick.add(c.start.s,c,r);}
                return;
            }
            if(i<=40){
                if(i==40){
                    alive++;
                    near.add(hypotf(r.m.x+6819,r.m.z+529.4723f),c,r);
                }
                if(out==2&&i==40&&r.m.f==1585){rebound++;continue;}
                if(out!=1){if(out==3)fall++;else if(out==-4)bonk++;else prior++;return;}
                if(i==40)return;
            }else if(out!=1)return;
            if(i==56)gap.add(-r.gap,c,r);
        }
    }
    void dump(int i)const{
        printf("group %d total %d paired %d launched %d low %d bonk %d fall %d prior %d t40 %d rebound %d clear %d tail %d hit %d\n",i,total,paired,launched,low,bonk,fall,prior,alive,rebound,cleared,tail,hit);
        near.dump("near");gap.dump("minus_gap");box.dump("box");pick.dump("least_speed");
    }
};
// Track the final height even below the timer threshold,
// for scoring only. A success still needs the real timer check.
struct Search {
    mt19937 rng;
    Case best;
    Best hit,close,clear;
    int total=0,bounce=0,pass=0,over=0;
    int jitter(int n){return int(rng()%(n*2+1))-n;}
    float score(Case c){
        total++;
        Exit e; Contacts p;
        if(c.start.launch(e,p)<=0)return 2e6;
        Air r{e.end};
        for(int i=1;i<=56;i++){
            int u=r.test(i<=c.cut?c.first:i<=40?c.second:c.third);
            if(i==40){
                if(u!=2||r.m.f!=1585)return 1e6;
                bounce++;
            }else if(u!=1)return 1e6-i;
        }
        bool transfer=r.test(c.third)==3&&live(r.m.f);
        if(!transfer)return 12000-10*r.gap;
        pass++;
        clear.add(c.start.s,c,r);
        if(!freefall(r,c.finish,ideal,false))return 5000;
        r.t=65;close.add(boxGap(r.m),c,r);
        if(overlap(r.m)<=0)return boxGap(r.m)+300;
        hit.add(c.start.s,c,r);over++;
        return c.start.s;
    }
    void go(Case c,int i){
        rng.seed(1585+i);
        float min=score(c);
        for(int j=0;j<50000;j++){
            auto t=c;
            int r=1<<int(rng()%7);
            int op=rng()%9;
            if(op<=2||op==8){
                t.start.s=clamp(t.start.s+(jitter(r*4)-(over>0?r:0))/256.f,240.f,310.f);
                if(op==1)t.start.a+=jitter(r);
                if(op==2)t.start.d+=16*jitter(r);
            }
            if(op==3||op==8)t.first+=16*jitter(r);
            if(op==4||op==8)t.second+=16*jitter(r);
            if(op==5||op==8)t.third+=16*jitter(r);
            if(op==6||op==8)t.finish+=16*jitter(r);
            if(op==7)t.start.side=clamp(t.start.side+jitter(r*4)/128.f,-10.f,10.f);
            if(t.start.a < -25599 || t.start.a >= -16384)continue;
            float x=score(t);
            if(x<=min){min=x;c=t;}
        }
        best=c;
    }
};
void local(){
    vector<Case> seeds{
     {{1492,-2770,approach,10,-24368,8192},28,15488,11520,7680,3072},
     {{1504.095703f,-2769.07251f,309.84375f,-8.730949402f,-23888,21216},18,15888,12864,3696,-12000},
     {{1494.174805f,-2773.126709f,289.6875f,9.999247551f,-23664,57616},18,13600,13440,7664,-8976},
     {{1509.616455f,-2785.164795f,264.109375f,1.284981012f,-20752,48800},31,8864,13712,8832,8352}};
    vector<Search> opt(seeds.size());
    #pragma omp parallel for num_threads(4)
    for(int i=0;i<int(seeds.size());i++)opt[i].go(seeds[i],i);
    for(auto &s:opt){
        printf("local %d rebound %d clear %d overlap %d\n",s.total,s.bounce,s.pass,s.over);
        s.hit.dump("local hit"); s.close.dump("closest");s.clear.dump("least clear");
    }
}
void rawPad(int base,int camera,int target){
    for(int i=-128;i<128;i++)for(int j=-128;j<128;j++){
        auto dead=[](int v){return v<=-8?v+6:v>=8?v-6:0;};
        float x=dead(i),z=dead(j),m=sqrtf(x*x+z*z);
        if(m<64.f)continue;
        x*=64.f/m;z*=64.f/m;
        int d=s16(camera+angle(-z,x)-base);
        if(uint16_t(d)/16!=uint16_t(target)/16)continue;
        printf("base %d camera %d requested %d stick (%d,%d) actual %d\n",base,camera,target,i,j,d);
        return;
    }
    printf("no raw pair at %d\n",camera);
}
void report(Case c){
    rawPad(c.start.a,-3072,16384);rawPad(c.start.a,-4096,c.start.d);
    auto bits=[](float f){uint32_t b;memcpy(&b,&f,4);return b;};
    auto m=c.start.movement();
    float h;
    int f=floorAt(c.start.x,-1942,c.start.z,h);
    printf("start x y z s bits %u %u %u %u f%d\n",bits(c.start.x),bits(h),bits(c.start.z),bits(c.start.s),f);
    printf("vx %.12g %u vz %.12g %u s %.12g %u\n",m.vx,bits(m.vx),m.vz,bits(m.vz),m.s,bits(m.s));
    float x=c.start.x,z=c.start.z;
    for(int q=1;q<=2;q++){
        x+=ts[f].y*(m.vx*.25f);
        z+=ts[f].y*(m.vz*.25f);
        printf("q%d pre %.12g %u %.12g %u",q,x,bits(x),z,bits(z));
        wall(x,h+30,z,24,q);
        printf(" lower %.12g %u %.12g %u",x,bits(x),z,bits(z));
        wall(x,h+60,z,50,q);
        f=floorAt(x,h,z,h);
        printf(" upper %.12g %u %.12g %u f%d h %.12g %u\n",x,bits(x),z,bits(z),f,h,bits(h));
    }
    Exit e; Contacts p;
    assert(c.start.launch(e,p)==2);
    assert(e.end.f==1653);
    Air r{e.end};
    for(int i=1;i<=56;i++){
        int u=r.test(i<=c.cut?c.first:i<=40?c.second:c.third);
        if(i==40||i==56)show(r.m,r.gap,r.vy,i);
        if(i==40)assert(u==2&&r.m.f==1585);else assert(u==1);
    }
    assert(r.test(c.third)==3&&live(r.m.f));
    assert(freefall(r,c.finish,ideal,false));
    show(r.m,r.gap,r.vy,65);
    printf("box distance %.9g overlap rise %d\n",boxGap(r.m),overlap(r.m));
    assert(overlap(r.m)>0);
}
void robust(){
    Case base{{1494,-2786,291.5f,10,-23506,-1744},18,12800,11120,7856,13936};
    mt19937 rng(54);
    Best pick;
    int n=0;
    for(int i=0;i<50000;i++){
        Case c=base;
        auto jitter=[&](int n){return int(rng()%(2*n+1))-n;};
        c.start.s+=jitter(160)/64.f;
        c.start.a+=jitter(128);
        c.start.d+=jitter(120)*16;
        c.first+=jitter(40)*16;
        c.second+=jitter(40)*16;
        c.third+=jitter(70)*16;
        c.finish+=jitter(1400)*16;
        Exit e;Contacts p;
        if(c.start.launch(e,p)<=0)continue;
        Air r{e.end};bool ok=true;
        for(int j=1;j<=56;j++){
            int u=r.test(j<=c.cut?c.first:j<=40?c.second:c.third);
            if((j==40&&(u!=2||r.m.f!=1585))||(j!=40&&u!=1)){ok=false;break;}
        }
        if(!ok||r.test(c.third)!=3||!live(r.m.f)||r.gap<500.25f)continue;
        if(!freefall(r,c.finish,ideal,false)||overlap(r.m)<0)continue;
        n++;r.t=65;
        pick.add(boxGap(r.m),c,r);
    }
    printf("robust %d\n",n);pick.dump("closest with buffer");
    assert(n>0);report(pick.line);
    int lands=0;
    for(int x=1486;x<=1515;x++)for(int z=-2809;z<=-2760;z++){
        auto c=pick.line;
        c.start.x=x;c.start.z=z;
        Search s;
        s.score(c);
        if(s.over){
            lands++;
            printf("good x%d z%d\n",x,z);
        }
    }
    printf("landings %d\n",lands);
}
// Vary one parameter at a time. For the camera test keep the landing
// velocity (including its +10 sideways) exact, then take the nearest
// full stick from the first slide onwards. No camera motion is inferred.
int stage(Case c,int camera){
    auto &s=c.start;
    s.d=aim(s.d,s.a,camera);
    Exit e; Contacts p;
    if(s.launch(e,p)<=0)return 0;
    Air r{e.end};
    for(int j=1;j<=56;j++){
        int d=j<=c.cut?c.first:j<=40?c.second:c.third;
        int out=r.test(aim(d,r.m.a,camera));
        if(j==40){if(out!=2||r.m.f!=1585)return 1;}
        else if(out!=1)return j<40?1:2;
    }
    if(r.test(c.third)!=3||!live(r.m.f))return 2;
    if(!freefall(r,c.finish,camera,false))return 3;
    return overlap(r.m)>0?5:4;
}
void sensitivity(){
    const Case base{{1494,-2786,291.015625f,10,-23572,-3376},18,13344,11760,7904,12240};
    assert(stage(base,ideal)==5);
    sticks();
    for(int kind=0; kind<4; ++kind){
        int lo[]={270*64,-26000,-640,0},hi[]={312*64,-21000,640,65535};
        int center[]={18625,-23572,640,0};
        vector<int> pass(hi[kind]-lo[kind]+1);
        #pragma omp parallel for num_threads(4)
        for(int k=lo[kind];k<=hi[kind];k++){
            Case c=base;
            if(kind==0)c.start.s=k/64.f;
            if(kind==1)c.start.a=k;
            if(kind==2)c.start.side=k/64.f;
            pass[k-lo[kind]]=stage(c,kind==3?k:ideal);
        }
        int count[6]={},m=hi[kind]+1,n=lo[kind]-1,groups=0;
        for(int k=lo[kind];k<=hi[kind];k++){
            int j=k-lo[kind],r=pass[j];
            for(int i=0;i<=r;i++)count[i]++;
            if(r==5){m=min(m,k);n=max(n,k);groups+=!j||pass[j-1]!=5;}
        }
        int a=center[kind],b=a;
        if(pass[a-lo[kind]]==5){
            while(a>lo[kind]&&pass[a-lo[kind]-1]==5)a--;
            while(b<hi[kind]&&pass[b-lo[kind]+1]==5)b++;
        }else a=1,b=0;
        printf("vary %d total %d launch %d bounce %d transfer %d fall %d overlap %d range %d..%d groups %d center %d..%d\n",
            kind,count[0],count[1],count[2],count[3],count[4],count[5],m,n,groups,a,b);
    }
}
#ifndef PIN_SHIFT_FLIGHT_LIBRARY
int main(int argc,char**argv){
    init();indexCeilings();
    if(argc>1&&string(argv[1])=="vary"){sensitivity();return 0;}
    assert(line(example,ideal,1464,-2786,approach,10)==5);
    robust();if(argc>1)return 0;
    local();
    constexpr int n=12;
    Group data[n];
    #pragma omp parallel for schedule(dynamic) num_threads(4)
    for(int i=0;i<n;i++){
        std::mt19937 rng(154106+i);
        auto pick=[&](int l,int h){return int(rng()%unsigned(h-l+1))+l;};
        for(int j=0;j<100000;j++){
            Seed s{0,0,(40+i*25)+pick(0,1599)/64.f,10*sn(pick(0,4095)*16),pick(-1600,-1025)*16,pick(0,4095)*16};
            auto v=s.movement();
            // Aim for the intersection of the two lower slabs.
            s.x=1456-pick(0,1536)/64.f-ts[1220].y*(v.vx*.25f);
            s.z=-2810-pick(0,1536)/64.f-ts[1220].y*(v.vz*.25f);
            Case c{s,pick(14,35),pick(-128,1260)*16,pick(-256,1200)*16,pick(-320,1180)*16,pick(-1024,1024)*16};
            if(j%2)c.first=pick(520,1070)*16;
            data[i].run(c);
        }
    }
    for(int i=0;i<n;i++)data[i].dump(40+i*25);
}
#endif

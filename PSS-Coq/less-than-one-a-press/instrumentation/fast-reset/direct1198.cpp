#include "../late-1042/search/motion.h"
struct Contacts {
    bool prev=false, pair=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int id,float,float,float){
        if(q && r==50 && prev && (id==1034 || id==1038))pair=true;
        prev=q&&r==50&&id==903;
    }
};

void focus(float speed,int x,bool wide, int depth=2, bool vary=false){
    long total=0, orders=0, closer=0, pairs=0, falls=0;
    double best=1e9;
    M when{},target{},end{};
    for(int z=3667;z<=4067;z+=vary?3:1){
        M base{float(x),0,float(z),-speed,0,0};
        base.f=floorAt(base.x,-4500,base.z,base.y);
        if(base.f!=778&&base.f!=782)continue;
        for(int h=-5824;h<=-5424;h+=vary?4:2){
            base.a=h;
            ++total;
            M m=base;
            int w=0,n=0,seq=0;
            for(n=1;n<=62;n++){
                w=frame(m);
                if(w<0)break;
                if(!w)continue;
                ++seq;
                if(seq==6 && w!=997)break;
                if(seq==7 && w!=1198 && (depth!=3 || w!=1197))break;
                if(seq==8)break;
            }
            if(seq!=8 || w!=1191 || frame(m)||frame(m) || (depth==3 && frame(m)))continue;
            ++orders;
            M launch=m;
            for(int steer=wide?-7700:-7408;steer<=(wide?-7130:-7408);steer++){
                m=launch;
                m.a=steer;
                w=frame(m);
                if(w!=1189&&w!=1190)continue;
                double d=hypot(m.x-1899.43042,m.z+5802.00293);
                if(d<best) {best=d;when=base;target=launch;end=m;}
                if(d>50) continue;
                ++closer;
                M out=m;
                for(int j=1;j<=5;j++) {
                    Contacts c;
                    w=frame(m,c);
                    if(c.pair){
                        ++pairs;
                        if(w==-1 && m.s>0 && m.x>=919){
                            if(falls++<3) {
                                printf("DROP after %d steer %d",n,steer);
                                base.print();launch.print();out.print();m.print();puts("");
                            }
                        }
                        break;
                    }
                    if(w<0)break;
                }
            }
        }
    }
    printf("focus %.9g %d trials %ld passed %ld near50 %ld pairs %ld falls %ld best %.6f",speed,x,total,orders,closer,pairs,falls,best);
    when.print();target.print();end.print();puts("");fflush(stdout);
}

struct Scan {
    int count=0, minyaw=32768, maxyaw=-32769, quickest=200;
    double speed=-1;
    string data;
    void record(const string &file, int line,M start,M a,M b,M c,int n,vector<int> &walls) {
        ++count;
        minyaw=min(minyaw,start.a);maxyaw=max(maxyaw,start.a);
        quickest=min(quickest,n);
        if(speed>=abs(c.s))return;
        speed=abs(c.s);
        ostringstream out;
        out<<setprecision(9)<<" "<<file<<" "<<line<<" step "<<n;
        for(int w:walls)out<<" "<<w;
        for(M k:{start,a,b,c})out<<" | "<<k.x<<" "<<k.y<<" "<<k.z<<" "<<k.s<<" "<<k.a<<" "<<k.f;
        data=out.str();
    }
};
struct Batch {
    map<string,Scan> results;
    int total=0;
    void test(const string &file,int line,M start) {
        ++total;
        M m=start, a{}, b{};
        vector<int> walls;
        int seq=0;
        for(int n=1;n<=90 && abs(m.s)>245;++n){
            int w=frame(m);
            if(w<0)return;
            if(!w)continue;
            walls.push_back(w);
            if(w==997 && m.s<0) {
                seq=1;
                a=m;
                results["997"].record(file,line,start,a,{},m,n,walls);
            }else if(seq==1 && (w==1198||w==1197)){
                seq=2;
                b=m;
                results["997_11978"].record(file,line,start,a,b,m,n,walls);
            }else if(seq==2 && (w==1191||w==1192)){
                results["all"].record(file,line,start,a,b,m,n,walls);
                if(w==1191)results["1191"].record(file,line,start,a,b,m,n,walls);
                if(file!="prepared")for(int t=2;t<=3;++t){
                    M x=m;
                    if(frame(x)||frame(x)||(t==3&&frame(x)))continue;
                    if(x.f!=1508)continue;
                    M r=x;
                    r.a=-7408;
                    int hit=frame(r);
                    if(hit==1189||hit==1190){
                        double d=hypot(r.x-1899.43042,r.z+5802.00293);
                        if(d<5)
                            results["within5_t"+to_string(t)].record(file,line,start,a,b,r,n,walls);
                    }
                    for(float speed:{315.780700684f,315.57659912109375f}) {
                        r=x;r.a=-7408;r.s=-speed;
                        hit=frame(r);
                        if(hit!=1189&&hit!=1190)continue;
                        for(int j=1;j<=5;++j){
                            Contacts obs;
                            int u=frame(r,obs);
                            if(u==-1&&obs.pair&&r.s>0&&r.x>=919)
                                results["assisted_t"+to_string(t)].record(file,line,start,x,r,m,n,walls);
                            if(u<0)break;
                        }
                    }
                }
                if(w==1191||w==1192){
                    M r=m;
                    if(!frame(r)&&!frame(r)){
                        r.a=-7408;
                        int hit=frame(r);
                        if(hit==1189||hit==1190){
                            results["then1189"].record(file,line,start,a,b,r,n,walls);
                            if(hypot(r.x-1899.43042,r.z+5802.00293)<5)
                                results["within5"].record(file,line,start,a,b,r,n,walls);
                        }
                    }
                }
                results["via"+to_string(walls.size())].record(file,line,start,a,b,m,n,walls);
                if(w==1191 && walls[walls.size()-2]==1198){
                    results["exact"].record(file,line,start,a,b,m,n,walls);
                }
                return;
            }else seq=0;
        }
    }
    void dump(){
        for(auto &[k,v]:results)
            cout<<k<<" "<<v.count<<" ["<<v.minyaw<<","<<v.maxyaw<<"] "<<v.quickest<<v.data<<"\n";
        cout<<"total "<<total<<"\n";
    }
};
// Keep the controller prefix and change only one heading before 997.
void early() {
    M base{-5895,-4574,3931.97900390625,-376.78070068359375,0,782};
    int checked=0, exact=0, passed=0, late=0, near=0, pairs=0;
    double best=1e9;
    for(int sample=3614;sample<=3634;sample++){
        for(int h=-8192;h<=8192;h++){
            M m=base;
            m.a=h;
            int seq=0;
            ++checked;
            for(int t=sample+1;t<=3677;t++) {
                int w=frame(m);
                if(w<0)break;
                if(!w)continue;
                if(w==997 && m.s<0)seq=1;
                else if(seq==1&&(w==1197||w==1198))seq=w;
                else if(seq>1 && (w==1191||w==1192)){
                    ++passed;
                    exact+=seq==1198&&w==1191;
                    for(int coast=1;coast<=4;coast++){
                        if(frame(m)) break;
                        if(m.f!=1508)continue;
                        ++late;
                        for(int steer=-7700;steer<=-7130;steer++){
                            M r=m;
                            r.a=steer;
                            int wall=frame(r);
                            if(wall!=1189&&wall!=1190)continue;
                            double d=hypot(r.x-1899.43042,r.z+5802.00293);
                            if(d>50)continue;
                            ++near;
                            if(d<best){
                                best=d;
                                printf("closest %.6f after %d h %d wall %d at %d coast %d steer %d",d,sample,h,seq,t,coast,steer);
                                m.print();r.print();puts("");
                            }
                            for(int j=1;j<=5;j++){
                                Contacts c;
                                int hit=frame(r,c);
                                if(c.pair){
                                    if(pairs++<5) {
                                        printf("pair after %d h %d wall %d at %d coast %d steer %d",sample,h,seq,t,coast,steer);
                                        m.print();r.print();puts("");
                                    }
                                    break;
                                }
                                if(hit<0) break;
                            }
                        }
                    }
                    break;
                }else seq=0;
            }
        }
        assert(!frame(base));
    }
    printf("early %d passed %d exact %d late %d near %d pairs %d\n",checked,passed,exact,late,near,pairs);
}
int main(int argc,char **argv) {
    init();
    if(argc==2 && string(argv[1])=="early"){early();return 0;}
    if(argc>=2 && string(argv[1])=="phase"){
        if(argc<4||argc%2)return 2;
        for(int i=2;i<argc;i++){
            int depth=atoi(argv[i++]);
            for(int x=-6819;x<=-5895;x+=84)
                focus(stof(argv[i]),x,false,depth,true);
        }
        return 0;
    }
    if(argc>=2 && (string(argv[1])=="focus" || string(argv[1])=="wide")){
        for (int i=2;i<argc;i++)focus(stof(argv[i]),-6455,string(argv[1])=="wide");
        return 0;
    }
    if(argc==1){
        const float speeds[]={361.88385009765625f,376.783966f,380.f,390.f};
        Batch runs[4];
        #pragma omp parallel for num_threads(3)
        for(int k=0;k<4;++k){
            float v=speeds[k];
            for(int x=-6819;x<=-5895;x+=28)
            for(int z=3667;z<=4067;z+=25){
                M start{float(x),0,float(z),-v,0,0};
                start.f=floorAt(x,-4500,z,start.y);
                if(start.f!=778&&start.f!=782)continue;
                for(int h=-8192;h<=8192;h+=32){
                    start.a=h;
                    runs[k].test("prepared",0,start);
                }
            }
        }
        for(int k=0;k<4;++k){
            cout<<"grid "<<setprecision(9)<<speeds[k]<<"\n";
            runs[k].dump();
        }
        return 0;
    }
    Batch batch;

    for(int i=1;i<argc;i++){
        string file=argv[i];
        ifstream in(file);assert(in);
        string row;
        int line=0;
        bool reset=file.find("fast1205")!=string::npos||file.find("fast-join")!=string::npos||file.find("bend-inputs")!=string::npos;
        while(getline(in,row)){
            ++line;
            istringstream s(row);
            M m{};
            string name;
            int id,a,b,c,d,e,n;
            s>>id;
            if(!reset){
                if(file.find("lip-walk")!=string::npos)s>>a>>b>>c>>d>>n;
                else s>>name>>a>>b>>c>>d>>e>>n;
            }
            s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            assert(s);
            batch.test(file,line,m);
        }
    }

    batch.dump();
}

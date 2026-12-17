// Continuous deceleration estimates from JP controller starts.
#include "../late-1042/search/motion.h"

constexpr double X=1889.306640625,Z=-5819.15185546875;
constexpr float speed=-315.692230224609375f;
M target(){
    const auto &t=ts[1041];
    M result{};
    double best=1e9;
    for(int i=-5196*2048;i<=-5156*2048;i++){
        float z=i/2048.f,x=(50.f-t.o-z*t.z)/t.x,y=0;
        int f=floorAt(x,-1500,z,y);
        M a{x,y,z,speed,-7617,f},m=a;
        if(!f||frame(m)||frame(m))continue;
        int w=frame(m);
        if(w!=1189&&w!=1190)continue;
        double d=hypot(m.x-X,m.z-Z);
        if(d<best){best=d;result=a;}
    }
    assert(best<0.001);
    return result;
}
struct Obs {
    bool used=false;
    int prev=0,pair=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int w,float,float,float){
        if(q&&r==50&&prev==903&&(w==1034||w==1038))pair=w;
        prev=q&&r==50?w:0;
        if(w==1014)used=true;
    }
};
struct Nearest {
    long count=0;
    double distance=1e9;
    string file;
    int row=0,k=0;
    M best{};
    void note(string const& f,int r,int n,M m){
        ++count;
        double d=hypot(m.x-2010.f,m.z+4588.546875f);
        if(d<distance){
            file=f;row=r;k=n;distance=d;best=m;
        }
    }
    void print()const{
        cerr<<count<<" "<<distance<<" "<<file<<" "<<row<<" "<<k<<" ";
        best.print(stderr);cerr<<"\n";
    }
};
int main(int argc,char**argv){
    Nearest all,negative,fast,fastNeg,aimed,aimedNeg,aimedFast;
    init();
    M aim=target();
    cerr<<setprecision(13)<<"target "<<aim.x<<" "<<aim.y<<" "<<aim.z<<" "<<aim.f<<"\n";
    cout<<setprecision(13);
    long runs=0, pair=0;
    for(int f=1;f<argc;f++){
        string file=argv[f],line;
        ifstream input(file); assert(input);
        int row=0;
        while(getline(input,line)){
            istringstream s(line);
            int id,j,x,y,u,v,k;
            string name;
            M m{};
            if(file.find("combined")!=string::npos){
                s>>x>>y>>j>>u>>v>>m.x>>m.y>>m.z>>m.s;
                k=3611;
            }else if(file.find("/triple")!=string::npos||file.find("/walk")!=string::npos){
                s>>id>>x>>y>>j>>u>>v>>k>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
                k=3613;
            }else if(file.find("lip-walk/")!=string::npos){
                s>>id>>x>>y>>u>>v>>k>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            }else if(file.find("fast-join/")!=string::npos){
                s>>id>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
                k=3607;
            }else{
                s>>id>>name>>j>>x>>y>>u>>v>>k>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            }
            assert(s&&(m.s==0||abs(m.s)>300));
            row++;runs++;
            int last=0,older=0,first=0;
            Obs o;
            for(int n=k+1;n<=3795&&fabsf(m.s)>=210;n++){
                M saved=m;
                int w=frame(m,o);
                if(o.pair){pair++;o.pair=0;}
                if(w<0)break;
                if(!o.used&&fabsf(m.x-2010.f)<1500&&fabsf(m.z+4588.546875f)<1500){
                    all.note(file,row,n,m);
                    if(m.s<0)negative.note(file,row,n,m);
                    if(fabsf(m.s)>=315)fast.note(file,row,n,m);
                    if(m.s<=-315)fastNeg.note(file,row,n,m);
                    if(sn(m.a)*m.s>0&&cs(m.a)*m.s<0){
                        aimed.note(file,row,n,m);
                        if(m.s<0)aimedNeg.note(file,row,n,m);
                        if(fabsf(m.s)>=315)aimedFast.note(file,row,n,m);
                    }
                }
                if(w==1187){
                    cout<<file<<" "<<row<<" "<<n-1<<" "<<o.used<<" "<<first<<" "<<older<<" "<<last<<" "<<w
                        <<" "<<saved.x<<" "<<saved.z<<" "<<saved.s<<" "<<saved.a
                        <<" "<<hypot(saved.x-2010.f,saved.z+4588.546875f)
                        <<" "<<abs(int(s16(saved.a+7932)))<<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<"\n";
                }
                if(w==1041||w==1045){
                    M after=m;
                    int to=0;
                    int gap=0;
                    for(int j=1;j<=7;j++){
                        to=frame(after);
                        if(to){gap=j;break;}
                    }
                    cout<<file<<" "<<row<<" "<<n<<" "<<o.used<<" "<<first<<" "<<older<<" "<<last<<" "<<w
                        <<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<hypot(m.x-aim.x,m.z-aim.z)
                        <<" "<<abs(int(s16(m.a+7617)))<<" "<<to<<" "<<after.s<<" "<<after.a
                        <<" "<<hypot(after.x-X,after.z-Z)<<" "<<gap<<"\n";
                }
                if(w){if(!first)first=w;older=last;last=w;}
            }
        }
        cerr<<file<<" "<<row<<"\n";
    }
    all.print();negative.print();fast.print();fastNeg.print();
    aimed.print();aimedNeg.print();aimedFast.print();
    cerr<<"runs "<<runs<<" pair "<<pair<<"\n";
}

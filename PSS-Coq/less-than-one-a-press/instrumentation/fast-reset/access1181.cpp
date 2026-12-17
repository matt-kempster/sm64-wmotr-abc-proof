// Controller-derived starts, first neutral ground segment.
#include "../late-1042/search/motion.h"

bool top(int f){return f==888 || f==889 || f==1180 || f==1181 || f==1043;}
struct Observe {
    int last=0,pair=0,deck=0,fl=0,q=0;
    void step(int i,float,float,float,int f,float,float){
        last=0;fl=f;q=i;if(top(f))deck=f;
    }
    void touch(int q,float r,int w,float,float,float){
        if(q&&r==50&&last==903&&(w==1034||w==1038))pair=w;
        last=q&&r==50?w:0;
    }
};
struct Best{long n=0;double score=-1e12;string row;};
map<string,Best> best;
long runs=0,contacts=0,drops=0;
map<int,long> counts;

void inspect(string file,int id,M m,int start){
    int w1=0,w2=0,w3=0;
    runs++;
    for(int k=start+1;k<=3795&&fabs(m.s)>=180;k++){
        Observe t;
        M b=m;
        int w=frame(m,t);
        auto take=[&](string name,double score){
            auto &q=best[name];q.n++;
            if(score<=q.score)return;
            q.score=score;
            ostringstream o;
            o<<setprecision(10)<<file<<" "<<id<<" "<<k<<" "<<w1<<" "<<w2<<" "<<w3<<" "<<w
             <<" "<<t.q<<" "<<t.fl<<" "<<b.x<<" "<<b.y<<" "<<b.z<<" "<<b.s<<" "<<b.a
             <<" | "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f;
            q.row=o.str();
        };
        if(t.pair)contacts++;
        if(t.deck||top(m.f)){
            counts[t.deck?t.deck:m.f]++;
            take("rail",abs(m.s));
        }
        if(w==-2||w==-3)break;
        double dx=2305.13-m.x,dz=-4082.58-m.z;
        double rail=hypot(dx,dz),aim=hypot(m.x-1700,m.z+4294.915527);
        double vx=m.s*sn(m.a),vz=m.s*cs(m.a);
        double err=hypot(vx-322.895996*sn(-19890),vz-322.895996*cs(-19890));
        if(w==-1){
            drops++;
            take("drop",-rail);
            take("drop44",-aim);
            if(m.y>=-2100){
                take("highDrop",-rail);
                if(m.s*sn(m.a)<0&&m.s*cs(m.a)<0)take("goingNW",-rail);
                if(dx*vx+dz*vz>0)take("approach",-rail);
                if(abs(m.s)>=300)take("fastDrop",-rail);
                if(rail<2000)take("localDrop",abs(m.s));
                if(rail<5500){
                    cout<<setprecision(10)<<"fall "<<file<<" "<<id<<" "<<k<<" "<<t.fl
                        <<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<vx<<" "<<vz<<" "<<m.f<<"\n";
                }
            }
        }
        if(rail<1000){
            take("near",-rail);
            if(abs(m.s)>310)take("fastNear",-rail);
            if(m.y>=-2040)take("highNear",-rail);
            if(vx<0&&vz<0)take("signedNear",-rail);
            if(m.s>0&&vx<0&&vz<0)take("positiveNear",-rail);
        }
        if(aim<800){
            take("point",-aim);
            if(m.s>0)take("positivePoint",-aim);
            if(m.s>=315)take("fastPoint",-aim);
            if(vx<0&&vz<0){
                take("northwest",-aim);
                take("mostNW",abs(m.s));
                if(m.s>0){
                    take("positiveNW",m.s);
                    take("positiveDistance",-aim);
                    take("velocity",-err);
                }
            }
        }
        if(w==1044||w==1049){
            take("wall",abs(m.s));
            if(m.s<0&&vz<0) {
                take("rightSigned",-abs(int(s16(m.a+11678))));
                take("rightSpeed",-m.s);
            }
        }
        if(w<0)break;
        if(w){w1=w2;w2=w3;w3=w;}
    }
}
int main(int argc,char** argv){
    init();
    for(int i=1;i<argc;i++){
        string file=argv[i];
        ifstream input(file);
        assert(input.good());
        string row,name;
        int n=0;
        while(getline(input,row)){
            istringstream s(row);
            int id,j,x,y,u,v,k;
            M m{};
            if(file.find("combined")!=string::npos){
                s>>x>>y>>j>>u>>v>>m.x>>m.y>>m.z>>m.s;
                k=3611;
            }else if(file.find("/triple")!=string::npos||file.find("/walk")!=string::npos){
                s>>id>>x>>y>>j>>u>>v>>k>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
                k=3613;
            }else{
                s>>id>>name>>j>>x>>y>>u>>v>>k>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            }
            assert(s&&(m.s==0||abs(m.s)>300));
            inspect(file,++n,m,k);
        }

    }
    cerr<<"runs "<<runs<<" pairs "<<contacts<<" drops "<<drops<<endl;
    for(auto &[f,c]:counts)cerr<<"deck "<<f<<" "<<c<<endl;
    for(auto &[name,b]:best)cerr<<setprecision(10)<<name<<" "<<b.n<<" "<<b.score<<" "<<b.row<<endl;
}

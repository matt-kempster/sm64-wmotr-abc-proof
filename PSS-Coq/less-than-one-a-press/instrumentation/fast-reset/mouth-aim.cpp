// Supply only the post-crossing motion and solve forward in the ground model.
// Include negative-speed departures that move in the right direction.
#include "../late-1042/search/motion.h"

struct Observe {
    int prev=0, pair=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int id,float,float,float){
        if(q && r==50 && prev==903 && (id==1034 || id==1038))pair=id;
        prev=q && r==50?id:0;
    }
};
struct Record {
    long n=0;
    double score=-1e10;
    M start{},exit{};
    int k=0,wall=0;
};
struct Summary {
    long rows=0, turns=0, via1014=0;
    map<string,Record> results;
    void note(string key,double score,M start,M m,int k,int wall,long count=1){
        auto &v=results[key];
        v.n+=count;
        if(v.score<score)v={v.n,score,start,m,k,wall};
    }
    void merge(const Summary &s){
        rows+=s.rows;turns+=s.turns;via1014+=s.via1014;
        for(auto &[k,v]:s.results)
            note(k,v.score,v.start,v.exit,v.k,v.wall,v.n);
    }
    void report(){
        cout<<"starts "<<rows<<" exits "<<turns<<" with_1014 "<<via1014<<"\n";
        for(auto &[key,v]:results){
            cout<<key<<" "<<v.n<<" "<<setprecision(10)<<v.score;
            v.start.print();cout<<" -> "<<v.k<<" "<<v.wall;v.exit.print();puts("");
        }
    }
};
void follow(M start,Summary &r,bool trace=false){
    r.rows++;
    M m=start;
    bool bend=false;
    int prev=0;
    for(int k=1;k<=96 && fabsf(m.s)>=300;k++){
        Observe o;
        int w=frame(m,o);
        if(trace && (w||o.pair)){
            cout<<k<<" "<<w<<" "<<o.pair;
            m.print();puts("");
        }
        if(o.pair)r.note("pair",fabs(m.s),start,m,k,w);
        if(w<0)break;
        if(!w)continue;
        int last=prev;prev=w;
        if(w==1014)bend=true;
        int h=s16(m.a+(m.s<0?32768:0));
        if(w==1055 && m.s<0)r.note("1055-",fabs(m.s),start,m,k,w);
        if(w==1200 && m.s<0 && !bend)r.note("1200-negative-skip",fabs(m.s),start,m,k,w);
        if((w==1041||w==1045||w==1037||w==1042) && abs(int(s16(h-25151)))<2048)
            r.note((w==1041||w==1045)?"1041-aim":"1037-aim",fabs(m.s),start,m,k,w);
        if(w!=1189 && w!=1190)continue;
        ++r.turns;r.via1014+=bend;
        double err=abs(int(s16(h+14033)));
        double d=hypot(m.x-1889.306640625,m.z+5819.15185546875);
        if(err<4096)r.note("west",fabs(m.s),start,m,k,w);
        if(err<=256)r.note("aim",-d,start,m,k,w);
        if(d<=100)r.note("near",-err,start,m,k,w);
        if(fabs(m.s)<312.692230224609375)continue;
        r.note("fast",-err,start,m,k,w);
        if(err<=256)r.note("fast-aim",-d,start,m,k,w);
        if(d<=100)r.note("fast-near",-err,start,m,k,w);
        if(!bend && d<=100)r.note("fast-near-skip",-err,start,m,k,w);
        if(last==1041 || last==1045)r.note("fast-1041",-err,start,m,k,w);
    }
}
int main(int argc,char**argv){
    init();
    if(argc==5){
        M m{stof(argv[1]),-4500,stof(argv[2]),stof(argv[3]),stoi(argv[4]),0};
        m.f=floorAt(m.x,m.y,m.z,m.y);assert(m.f);
        m.print();puts("");
        Summary r;follow(m,r,true);
        return 0;
    }
    assert(argc==2);
    float s=stof(argv[1]);
    Summary result;
    #pragma omp parallel for ordered schedule(dynamic,1)
    for(int x=-6819;x<=-5895;x+=11){
        Summary r;
        for(int z=3690;z<=4066;z+=16){
            M m{float(x),-4500,float(z),s,0,0};
            m.f=floorAt(m.x,m.y,m.z,m.y);
            if(m.f!=778 && m.f!=782)continue;
            for(int a=-8192;a<=8192;a+=16){
                m.a=a;
                follow(m,r);
            }
        }
        #pragma omp ordered
        result.merge(r);
    }
    result.report();
}

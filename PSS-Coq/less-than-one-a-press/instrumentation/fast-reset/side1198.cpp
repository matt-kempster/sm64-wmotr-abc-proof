// Only ground deceleration after the supplied JP departure.
#include "../late-1042/search/motion.h"

struct Hits {
    bool prev=false, pair=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int w,float,float,float) {
        if(prev && q && r==50 && (w==1034 || w==1038))pair=true;
        prev=q && r==50 && w==903;
    }
};

struct Report {
    int count=0;
    int lo=32768,hi=-32768;
    M start{}, point{}, ap{};
    int t=0,line=0;
    double best=1e50;
    void add(int id, M a, int n, M m, M p, double score) {
        ++count;
        lo=min(lo,a.a);
        hi=max(hi,a.a);
        if(score<best) {
            best=score;
            start=a;
            point=m;
            t=n;
            line=id;
            ap=p;
        }
    }
};
map<string,Report> found;
int rows=0;
bool jpTable=false;
ofstream arrivals;
void check(int line,M a) {
    ++rows;
    M m=a;
    int stage=0, leave=-100;
    for(int n=1;n<=80;++n) {
        Hits e;
        int w=frame(m,e);
        if (e.pair)found["pair"].add(line,a,n,m,m,-abs(m.s));
        if (w<0)return;
        if (n==leave+2 && m.s<0) {
            found["two"].add(line,a,n,m,m,m.s);
            if(m.f==1508) {
                found["on1508"].add(line,a,n,m,m,m.s);
                if(arrivals.is_open()){
                    arrivals<<setprecision(10)<<line<<" "<<n<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<"\n";
                    return;
                }
                if(jpTable) for(float mag:{315.57659912109375f,315.78070068359375f}) {
                    M candidate=m;
                    candidate.s=-mag;
                    candidate.a=-7408;
                    int w2=frame(candidate);
                    if(w2!=1189 && w2!=1190)continue;
                    double d=hypot(candidate.x-1899.430419921875,candidate.z+5802.0029296875);
                    string key=mag<315.7f?"lower":"higher";
                    found[key].add(line,a,n,m,candidate,d);
                    M attempt=candidate;
                    for(int j=1;j<=7;++j) {
                        Hits hits;
                        int hit=frame(attempt,hits);
                        if(hits.pair && hit==-1 && attempt.s>0 && attempt.x>=919)
                            found[key+"Drop"].add(line,a,n,m,candidate,d);
                        if(hit<0)break;
                    }
                }
                // Local grid of simultaneous facing and speed changes on 1508.
                if(jpTable) for(int v=300*32;v<=317*32;v++) for(int h=-7488;h<=-7312;h+=16) {
                    M attempt=m;
                    attempt.s=-v/32.f;
                    attempt.a=h;
                    int w2=frame(attempt);
                    if(w2!=1189 && w2!=1190)continue;
                    M post=attempt;
                    for(int j=1;j<=5;++j) {
                        Hits hits;
                        int hit=frame(attempt,hits);
                        if(hits.pair && hit==-1 && attempt.s>0 && attempt.x>=919){
                            found["jointDelta"].add(line,a,n,m,post,m.s+v/32.f);
                            found["jointSpeed"].add(line,a,n,m,post,v/32.f);
                        }
                        if(hit<0)break;
                    }
                }
                M p=m;
                p.a=-7408;
                int exit=frame(p);
                if(exit==1189 || exit==1190) {
                    double d=hypot(p.x-1899.430419921875,p.z+5802.0029296875);
                    found["yawFast"].add(line,a,n,m,p,-p.s);
                    found["yawClose"].add(line,a,n,m,p,d);
                    if(d<1.)found["within1"].add(line,a,n,m,p,-p.s);
                    if(d<.1)found["within0.1"].add(line,a,n,m,p,-p.s);
                    if(d<.01)found["within0.01"].add(line,a,n,m,p,-p.s);
                }
            }
        }
        if(!w)continue;
        if(w==997 && m.s<0) {
            found["997"].add(line,a,n,m,m,m.s);
            stage=1;
        } else if(stage==1 && w==1198) {
            found["1198"].add(line,a,n,m,m,-m.s);
            stage=2;
        } else if(stage==2 && w==1191) {
            leave=n;
            found["1191"].add(line,a,n,m,m,m.s);
            stage=3;
        } else if(stage==3) {
            found["next"+to_string(w)].add(line,a,n,m,m,-abs(m.s));
            stage=0;
        } else stage=0;
    }
}

int main(int argc,char **argv){
    init();
    // Without a table, check an independent coarse grid of supplied chute positions.
    if(argc==1) {
        int line=0;
        for(int v=356;v<=362;v+=2)
        for(int x=-6815;x<=-5895;x+=40)
        for(int z=3690;z<=4050;z+=30)
        for(int angle=-6400;angle<=-5200;angle+=8) {
            M m{float(x),0,float(z),-v+.11615f,angle,0};
            m.f=floorAt(x,-4100,z,m.y);
            if(m.f==778 || m.f==782)check(++line,m);
        }
    } else {
        jpTable=true;
        if(argc==3){arrivals.open(argv[2]);assert(arrivals);}
        ifstream in(argv[1]); assert(in);
        int line=0;
        string s;
        while(getline(in,s)){
            istringstream data(s);
            M m{};
            data>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            assert(data);check(++line,m);
        }
    }
    printf("entries %d\n",rows);
    for(auto &[k,r]:found) {
        printf("%s %d h %d %d best %.7f id %d",k.c_str(),r.count,r.lo,r.hi,r.best,r.line);
        r.start.print();
        printf(" move %d",r.t);
        r.point.print();
        if(r.point.a!=r.ap.a)r.ap.print();
        puts("");
    }
}

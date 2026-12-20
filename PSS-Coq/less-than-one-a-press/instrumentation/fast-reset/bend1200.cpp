// Classify actual changes of sign on the static PSS road, not every wall push.
#include "pair1198.h"
struct Seed {int batch,id,t; M m;};

// A separate direction-only diagnostic at measured positions. The new facing
// is supplied once. No input access is inferred from a resulting collision.
struct Probe {string route; int t; M m;};
struct Row {
    long count=0;
    double score=1e20;
    string desc;
};
void angles(){
    vector<Probe> jobs;
    Probe p;
    while(cin>>p.route>>p.t>>p.m.x>>p.m.y>>p.m.z>>p.m.s>>p.m.a>>p.m.f){
        // Two 1136 lines, the 1015 detour and the 1203 replacement.
        if(p.t>=(p.route=="a1203"?3657:p.route=="a1015"?3637:3641))jobs.push_back(p);
    }
    map<string,Row> total;
    #pragma omp parallel
    {
        map<string,Row> results;
        #pragma omp for schedule(dynamic)
        for(int i=0;i<(int)jobs.size();++i){
            const auto& q=jobs[i];
            for(int h=-32768;h<32768;++h){
                M m=q.m;
                m.a=h;
                int since=-1;
                if(q.route=="base" && q.t>=3663 && q.t<3671) since=0;
                if(q.route=="rail" && q.t>=3663) since=q.t>=3672?1:0;
                if(q.route=="a1015" && q.t>=3662) since=(q.t>=3665)+(q.t>=3668)+(q.t>=3672);
                int log[80],length=0;
                int extra=since==1?(q.route=="rail"?1192:1018):0;
                int first=since>=0?1:0;
                for(int n=q.t+1;n<=q.t+66&&fabsf(m.s)>=292;++n){
                    Pair hit;
                    int w=frame(m,hit);
                    if(w>0)log[length++]=w;
                    auto track=[&](const char* key,double score){
                        auto& r=results[key]; ++r.count;
                        if(score>=r.score)return;
                        ostringstream o;
                        o<<setprecision(10)<<q.route<<" "<<q.t<<" "<<h<<" "<<n<<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a;
                        for(int j=0;j<length;++j)o<<" "<<log[j];
                        r.score=score; r.desc=o.str();
                    };
                    if(hit.pair)track(w==-1?"airPair":"pair",-abs(m.s));
                    if(w<0)break;
                    if(!w)continue;
                    if(w==1193 && since>=0){
                        if(since==1){
                            track("oneExtra",-abs(m.s));
                            if(extra!=1199 && ts[extra].ang!=ts[1200].ang)
                                track("distinctExtra",-abs(m.s));
                            if(!first)track("before1200Extra",-abs(m.s));
                        }
                        if(since>1)track("severalExtra",-abs(m.s));
                        if(!since)track("straight",-abs(m.s));
                    }
                    if(w==1193)since=-1;
                    else if(w==1200){since=0;first=0;}
                    else if(since>=0){++since;extra=w;}
                    if(w==1189 && m.s>0 && sn(m.a)<0 && cs(m.a)>0){
                        int err=abs(int(s16(m.a+14033)));
                        double distance=hypot(m.x-1889.3065185546875,m.z+5819.15185546875);
                        if(m.s>=312.692138671875){
                            track("west",-m.s);
                            track("joint",distance+err*.04);
                            if(err==0)track("exact",distance);
                            if(m.a>=-14048&&m.a<=-14033)track("bin",distance);
                        }
                        if(m.s>=306 && err==0)track("exact306",distance);
                    }
                }
            }
        }
        #pragma omp critical
        for(auto &[key,r]:results){
            auto& v=total[key]; v.count+=r.count;
            if(r.score<v.score){v.score=r.score;v.desc=r.desc;}
        }
    }
    cout<<"points "<<jobs.size()<<" trials "<<jobs.size()*65536<<"\n";
    for(auto &[key,r]:total)cout<<key<<" "<<r.count<<" "<<r.score<<" "<<r.desc<<"\n";
}

int main(int argc,char** argv){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init();
    if(argc==2 && string(argv[1])=="angles"){angles();return 0;}
    const bool positions=argc==2 && string(argv[1])=="positions";
    Seed s;
    cout<<setprecision(9);
    while(cin>>s.batch>>s.id>>s.t>>s.m.x>>s.m.y>>s.m.z>>s.m.s>>s.m.a>>s.m.f){
        auto m=s.m;
        cout<<s.batch<<' '<<s.id;
        for(int t=s.t+1;t<=3730 && fabsf(m.s)>=280;t++){
            Pair hit;
            int w=frame(m,hit);
            if(hit.pair)cout<<" pair";
            if(w<0)break;
            if(w){
                cout<<" "<<w<<","<<t<<","<<m.a<<","<<m.s;
                if(positions)
                    cout<<","<<m.x<<","<<m.y<<","<<m.z<<","<<m.f;
            }
        }
        cout<<"\n";
    }
}

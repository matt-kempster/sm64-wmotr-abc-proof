// Continue the controller prefix banks of rear_incoming.cpp through one
// freefall. Static shortlist only. Ledge and ceiling behavior, action
// changes and controller angles must be checked separately by JP replay.
#define main previous_descent
#include "land-drop1191.cpp"
#undef main

struct Start {string src; int id,t; M m;};
set<tuple<float,float,float,float,int,int>> seen;
vector<Start> starts;
int rows=0;
void trace(const Start &r){
    M m=r.m;
    ++rows;
    for(int t=r.t+1;t<=3750 && abs(m.s)>=265;t++){
        int w=frame(m);
        if(w==-1 && m.y>=-2450 && seen.emplace(m.x,m.y,m.z,m.s,m.a,m.f).second)
            starts.push_back({r.src,r.id,t,m});
        if(w<0)break;
    }
}
void report(string title){
    cerr<<title<<" starts "<<rows<<" cumulative drops "<<starts.size()<<"\n";
    rows=0;
}

void examine(int count){
    assert(count>0 && 65536%count==0);
    vector<int> angles={-1};
    for(int i=0;i<count;i++)angles.push_back(i*65536/count);
    long long paths=0,lands=0,near=0,big=0,precontact=0,corrected=0;
    float maxX=-8192;
    using Record=tuple<double,size_t,int,int,int,M>;
    map<string,Record> merged;
    #pragma omp parallel reduction(+:paths,lands,near,big,precontact,corrected) reduction(max:maxX)
    {
        map<string,Record> best;
        #pragma omp for schedule(static)
        for(size_t i=0;i<starts.size();i++){
            auto &r=starts[i];
            for(int a:angles)for(int b:angles){
                M m=r.m;
                Descent f;
                int id=f.trace(m,a,b);
                paths++;
                if(id>0 && id!=1652 && id!=1653){
                    lands++;
                    float x=m.x,z=m.z,h;
                    wall(x,m.y+60,z,50,0);
                    wall(x,m.y+30,z,24,0);
                    int next=floorAt(x,m.y,z,h);
                    precontact+=next>=1507 && next<=1511;
                    corrected+=x!=m.x || z!=m.z;
                    maxX=max(x,maxX);
                    int dy=abs(int(s16(m.a+(m.s<0?32768:0)+14216)));
                    double dist=hypot(m.x-993.00012207,m.z+5614.00048828);
                    double miss=hypot(dist,m.y+2369);
                    auto keep=[&](const string &tag,double score){
                        if(!best.count(tag)||score<get<0>(best[tag]))
                            best[tag]=Record{score,i,a,b,f.ticks,m};
                    };
                    keep("closest",miss);
                    keep("highest",-m.y);
                    if(abs(m.s)>=265)keep("closest265",miss);
                    if(abs(m.s)>=300)keep("closest300",miss);
                    if(abs(m.s)>=306)keep("closest306",miss);
                    if(m.y>=-2440){
                        keep("speed",-abs(m.s));
                        keep("highestTurn",dy);
                        if(dist<1000)keep("speed1000",-abs(m.s));
                        if(dist<500)keep("speed500",-abs(m.s));
                    }
                    if(id>=1507&&id<=1511){
                        near++;
                        if(abs(m.s)>=300)big++;
                        string s="floor"+to_string(id);
                        keep(s,-abs(m.s));
                        keep(s+"_closest",miss);
                        keep(s+"_turn",dy);
                    }
                }
                if(f.ticks<=3)break;
            }
        }
        #pragma omp critical
        for(auto &[tag,v]:best){
            if(!merged.count(tag) || get<0>(v)<get<0>(merged[tag]) ||
                (get<0>(v)==get<0>(merged[tag]) && get<1>(v)<get<1>(merged[tag])))
                merged[tag]=v;
        }
    }
    cout<<"trials "<<paths<<" landed "<<lands<<" floors1507-1511 "<<near<<" fast300 "<<big<<"\n";
    cout<<setprecision(10);
    cout<<"precorrected "<<corrected<<" precontact "<<precontact<<" maxStartX "<<maxX<<"\n";
    for(auto &[tag,v]:merged){
        auto [score,i,a,b,t,m]=v; auto &r=starts[i];
        cout<<tag<<" "<<score<<" on "<<r.src<<" "<<r.id<<" drop "<<r.t<<" "; r.m.print();
        cout<<" aim "<<a<<" "<<b<<" age "<<t<<" lands ";m.print();cout<<"\n";
    }
}
int main(int argc,char **argv){
    init();
    for(int t:{3601,3602,3603,3607}){
        ifstream in("../air1026/sample"+to_string(t));assert(in);
        int j,x,y;
        M m;
        while(in>>j>>x>>y>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
            assert(t==j);
            trace({to_string(t)+" "+to_string(x),y,3608,m});
        }
        assert(in.eof() && rows);
        report(to_string(t));
    }

    for(string prefix:{"starts","coast"})for(int row:{1,9043,14485}){
        ifstream in("../movement1512/"+prefix+to_string(row));assert(in);
        int j,w,a,e,n;
        M m;
        while(in>>j>>w>>a>>e>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f)
            trace({prefix+to_string(j)+" "+to_string(w)+" "+to_string(a),e,n,m});
        assert(in.eof());
    }
    report("kick");
    for(string file:{"../fast1001/rows",
                     "../air1044/starts",
                     "../angled-downhill/gen.starts",
                     "../angled-downhill/all.starts",
                     "../before1190/variants",
                     "../late-branches/short",
                     "../positive-join/kicks",
                     "../positive-join/varied",
                     "../fork-kick/kick",
                     "../into-1194/new",
                     "../into-1194/delay",
                     "../into-1194/exact",
                     "../access1181/fresh",
                     "../lip-early/starts",
                     "../lip-early/fine",
                     "../short1190/new",
                     "../short1190/fine",
                     "../short1190/cam",
                     "../short1190/zoom",
                     "../join1041/fresh",
                     "../lip-walk/both",
                     "../side1026/walk",
                     "../side1026/lip-jump",
                     "../walk1205/aim",
                     "../walk1205/zoom",
                     "../walk1205/lip-attack",
                     "../walk1205/neighborhood",
                     "../walk1205/other",
                     "../walk1205/outer"}){
        ifstream in(file);assert(in);
        string row;
        while(getline(in,row)){
            Start r;
            r.src=file;
            istringstream ss(row);
            string tag;
            int j,x,y,u,v;
            if(file=="../fast1001/rows")ss>>r.src>>r.t>>r.id;
            else if(file=="../lip-walk/both")ss>>r.id>>j>>x>>y>>u>>r.t;
            else ss>>r.id>>tag>>j>>x>>y>>u>>v>>r.t;
            auto &m=r.m;
            ss>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            assert(ss);
            trace(r);
        }
    }
    report("archive");
    examine(argc==1?4:stoi(argv[1]));
}

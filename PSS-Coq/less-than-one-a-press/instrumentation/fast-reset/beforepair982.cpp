// Score the six archived PSS return banks independently of the supplied 1601 flight.
#define PSS_PIN_RETURN
#include "turn-drop1191.cpp"
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"
#include "first_slide.h"
struct Result{
    long long visits=0; double best=1e12; string row;
};
using Results=map<string,Result>;
Results totals;
void scan(int bank,const vector<Seed>& rows) {
    cerr<<"rows "<<bank<<' '<<rows.size()<<endl;
    #pragma omp parallel
    {
        Results local;
        #pragma omp for schedule(dynamic,512)
        for(int i=0;i<(int)rows.size();++i){
            const auto &r=rows[i];
            int walls[110],used=0;
            bool original=false,turned94=false,turned88=false;
            M m=r.m;
            for(int t=r.t+1;t<=3795&&abs(m.s)>=280;t++){
                int w=frame(m);if(w<-1)break;
                if(w>0){
                    if(w==1187||w==1188){
                        turned88=true;
                        if(used&&(walls[used-1]==1193||walls[used-1]==1194))original=true;
                    }
                    if(w==1193||w==1194)turned94=true;
                    assert(used<110);walls[used++]=w;
                }
                if(m.x<-800||m.y<-2600||m.x>3000||m.z>-1300){if(w<0)break;continue;}
                auto take=[&](const string& name,double score){
                    Result &z=local[name];++z.visits;
                    if(score>z.best)return;
                    ostringstream out;
                    out<<setprecision(12)<<bank<<','<<r.batch<<','<<r.id<<','<<t<<','<<m.x<<','<<m.y<<','<<m.z<<','<<m.s<<','<<m.a<<','<<m.f<<',';
                    for(int j=0;j<used;j++)out<<(j?" ":"")<<walls[j];
                    if(score<z.best||out.str()<z.row){z.row=out.str();z.best=score;}
                };
                int travel=s16(m.a+(m.s<0?32768:0));
                int gap=abs(int(s16(travel+23725)));
                double dist=hypot(max({1588.195-m.x,0.,m.x-1592.408}),max({-2695.186-m.z,0.,m.z+2694.327}));
                bool near=m.x>=1050&&m.x<=2350&&m.z>=-3600&&m.z<=-2300;
                string family=original?"orig":turned88?"alt88":turned94?"alt94":"neither";
                if(w<0){
                    if(abs(m.s)>=291.264){
                        take("drop.either.height."+family,-m.y);
                        if(m.s>0){
                            take("drop.height."+family,-m.y);
                            take("drop.gap."+family,gap);
                            take("drop.range."+family,dist);
                        }
                    }
                    break;
                }
                if(abs(m.s)<291.264)continue;
                if(near){
                    take("near.travel."+family,gap);
                    if(m.s>0){
                        take("near.facing."+family,gap);
                        take("near.range."+family,dist);
                    }
                }
                if(m.y>=-2060)take("high.either."+family,gap);
                if(m.s<0)continue;
                take("height."+family,-m.y);
                if(m.y>=-2060)take("high.positive."+family,gap);
                if(gap<=1024){
                    take("closeYaw.height."+family,-m.y);
                    take("closeYaw.range."+family,dist);
                }
                if(m.y< -2225)continue;
                float x=m.x,z=m.z,h;
                wall(x,m.y+60,z,50,0);wall(x,m.y+30,z,24,0);
                int f=floorAt(x,m.y,z,h);
                if(!live(f)||ts[f].y>=.9998477f||abs(int(s16(ts[f].ang-m.a)))>=16384)continue;
                take("down.facing."+family,gap);
                take("down.height."+family,-m.y);
                take("down.range."+family,dist);
                // Grant the slide action even while the camera would lock it out.
                Entry e{};
                e.x=x;e.z=z;e.input={x,m.y,z,m.s,m.a,f};
                take("floor."+to_string(f),-m.s);
                for(int k=-1;k<128;k++){
                    int d=k<0?0:(k%64)*1024;
                    auto v=slide303(e.input,d,k<0?0.f:k<64?1.f:.5f);
                    Contacts c; Exit out;
                    if(!roll(e,v,c,out))continue;
                    take("launch.speed."+family,-v.s);
                    if(v.s>=291.264){
                        take("launch.height."+family,-out.end.y);
                        take("launch.facing."+family,abs(int(s16(v.yaw+23725))));
                    }
                }
            }
        }
        #pragma omp critical
        for(auto &p:local){
            auto &x=totals[p.first],&y=p.second;
            x.visits+=y.visits;
            if(x.best>y.best||(x.best==y.best&&x.row>y.row)){x.best=y.best;x.row=y.row;}
        }
    }
    cerr<<"done "<<bank<<endl;
}
int main(int argc,char** argv){
    init();indexCeilings();int count=argc>1?stoi(argv[1]):6;
    scan(0,inputs());
    if(count>1)scan(1,walks("../west1509/bends",100000));
    if(count>2)scan(2,walks("../west1509/seeds",10000));
    if(count>3)scan(3,walks("../sweep1184/seeds",0));
    if(count>4)scan(4,walks("../sweep1184/east-seeds",0));
    if(count>5)scan(5,walks("../sweep1184/tune-seeds",0));
    cout<<"test,visits,minimum,bank,batch,id,sample,x,y,z,speed,facing,floor,walls\n";
    for(auto &p:totals)cout<<p.first<<','<<p.second.visits<<','<<setprecision(12)<<p.second.best<<','<<p.second.row<<'\n';
}

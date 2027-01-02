// Calculator regression only. The 25 archived data rows are from the
// controller-only JP "pass" trace in t11-rails-jp.md. No game is run.
#define TWIN1510_LIBRARY
#include "twin1510.cpp"
#include "t11_probe.h"
namespace comparison {
using namespace twin;
struct Item{
    int n,a;
    float x,y,z,s,vx,vy,vz;
    string action;
    vector<int> contacts;
};
vector<Item> readRows(const string& file){
    ifstream f(file);string line;vector<Item> rows;
    assert(getline(f,line)&&line.substr(0,7)=="sample,");
    while(getline(f,line)){
        vector<string> fields;
        istringstream stream(line);
        while(getline(stream,line,','))fields.push_back(line);
        assert(fields.size()>=19);
        auto &b=fields;
        assert(b[1]=="32768"&&b[2]=="0"&&b[3]=="0");
        Item row{stoi(b[0]),stoi(b[10]),stof(b[6]),stof(b[7]),stof(b[8]),
                  stof(b[5]),stof(b[16]),stof(b[17]),stof(b[18]),b[4],{}};
        istringstream walls(b[14]);int id;
        while(walls>>id)row.contacts.push_back(id);
        assert(row.n==3714+int(rows.size())&&row.action==(row.n==3738?"000008a7":"0100088c"));
        rows.push_back(row);
    }
    assert(rows.size()==25);return rows;
}
bool kept(Step p,const V &v){
    return any_of(v.begin(),v.end(),[p](Step t){return subset(p,t);});
}
struct Observer{
    vector<int> ordered;
    int a;
    void touch(int q,float r,int t,float,float,float){
        ordered.push_back(t);
        printf(" %d.%d=%d",q,a,t);
    }
};
void check(const vector<Item>& rows){
    setup();alt::indexBlocks();
    int probes=0,air=0,total=0,lowerOnly=0,both=0,upperOnly=0;
    for(size_t i=1;i<rows.size();++i){
        Item before=rows[i-1];
        int a=before.a;
        float x=before.x,y=before.y,z=before.z,s=before.s,vy=before.vy;
        auto &end=rows[i];
        float speed=(s-.35f)-1.f,dx=speed*sn(a),dz=speed*cs(a);
        assert(end.s==speed&&end.vx==dx&&end.vz==dz);
        assert(end.vy==max(-75.f,vy-4.f));
        if(!end.contacts.empty())printf("sample %d",end.n);
        Observer o;
        auto probe=[&](int q,int up,int radius){
            Step prev{x,y,z};
            o.a=up;
            int id=wall(x,y+up,z,radius,q,o);
            assert(kept(prev,airprobe::invert({{x,y,z}},up,radius)));
            probes++;
            return id;
        };
        probe(0,60,50);probe(0,30,24);
        // The archived list matches the air queries. The extra pre-input
        // contact at sample 3717 is exactly on the radius and leaves XYZ
        // unchanged. Keep it explicit and require every other body miss.
        assert(o.ordered==(end.n==3717?vector<int>{1356}:vector<int>{}));
        assert(x==before.x&&y==before.y&&z==before.z);
        o.ordered.clear();
        for(int q=1;q<=4;q++){
            x+=dx*.25f;y+=vy*.25f;z+=dz*.25f;
            Step intended{x,y,z};
            int upper=probe(q,150,50),lower=probe(q,30,50);
            upperOnly+=upper&&!lower;lowerOnly+=lower&&!upper;both+=upper&&lower;
            if(lower&&!upper){
                assert(end.n==3715&&q==1&&lower==903&&vy==0);
                // Freefall stays active here because the push is along
                // the velocity. No elevated-floor test is necessary.
                assert((x-intended.x.l)*dx+(z-intended.z.l)*dz>0);
            }
            bool continuing=end.n!=3738;
            assert(kept(intended,airprobe::freefall({{x,y,z}},
                 {dx*.25f,dz*.25f},vy*.25f,a,a,continuing,true)));
            ++air;
        }
        if(!end.contacts.empty())puts("");
        assert(o.ordered==end.contacts&&x==end.x&&y==end.y&&z==end.z);
        total+=int(o.ordered.size());
    }
    printf("archived updates %zu ordered air contacts %d inverse probes %d air quarters %d\n",
            rows.size()-1,total,probes,air);
    printf("air contact quarters: lower only %d upper only %d both %d\n",
           lowerOnly,upperOnly,both);
}
}
int main(int argc,char **argv){assert(argc==2);comparison::check(comparison::readRows(argv[1]));}

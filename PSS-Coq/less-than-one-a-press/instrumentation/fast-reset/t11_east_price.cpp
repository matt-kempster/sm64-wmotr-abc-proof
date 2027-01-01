// Check ordinary exterior passage only, with a tighter incoming ceiling.
// A pending row means at least one timing pair escaped the projection.
// No dynamical witness is inferred from a pending row.
#define T11_Q133_LIBRARY
#include "t11_q133.cpp"
namespace eastprice {
using namespace q133;
constexpr double cap=269.871;
struct RowStatus {
    int pairs=0,checks=0,why=0,p=0,t=0;
    double lower=huge;
    bool rule(Game& e,int l,int r,int& choice){
        e.pillar.q={l,r};
        double best=-huge;
        int bestChoice=choice;
        for(int i=-1;i<int(bank.size());i++){
            if(i==choice)continue;
            int j=i<0?choice:i;
            double score=e.lower(bank[j]);checks++;
            if(score>best){best=score;bestChoice=j;}
            if(best>cap+.0001)break;
        }
        choice=bestChoice;
        if(best>cap+.0001||l==r){
            if(best<lower){lower=best;p=l;t=e.door.q.a;}
            pairs+=r-l+1;
            return best>cap+.0001;
        }
        int mid=(l+r)/2;
        return rule(e,l,mid,choice)&&rule(e,mid+1,r,choice);
    }
};
void run(const char* previous){
    auto a=cases();
    assert(a.size()==102);
    vector<RowStatus> rows(a.size());
    ifstream in(previous);string line;
    while(getline(in,line)&&line.find("timings 102 tests 81")==string::npos){}
    for(int i=0;i<int(a.size());++i){
        int p,n,k;double all,w;
        assert(in>>p>>n>>k>>all>>w);
        auto h=a[i];
        assert(h.p==p&&h.n==n&&h.k==k);
        if(all>cap+.0001){rows[i].why=1;rows[i].lower=all-.000001;}
        else if(p==133&&n==25&&k>=12&&k<=18){rows[i].why=2;rows[i].lower=270.97;}
    }
    #pragma omp parallel for num_threads(3) schedule(dynamic)
    for(int i=0;i<int(a.size());i++){
        auto& s=rows[i];auto h=a[i];
        if(s.why)continue;
        bool sides=(23<=h.n&&h.n<=25&&h.lo>=-1007&&h.hi<=774)||
                   (h.n==26&&h.p<=131&&h.lo>=-1668&&h.hi<=-1083);
        if(!sides||h.p<128){s.why=4;continue;}
        Gear g;Game e(h,EAST,g);
        e.start.cap=cap;
        e.bounce.w={5895,6819};
        int w=0;
        e.pickupDistance=h.n==26;
        bool closed=true;
        for(int j=0;j<25;j++){
            int t=104+((j+13)%25);
            e.door.q={t,t};
            if(!s.rule(e,40,min(110,t-17),w)){closed=false;break;}
        }
        if(closed){assert(s.pairs==1499);s.why=3;}
    }
    int counts[5]={};
    for(int i=0;i<int(a.size());i++){
        auto h=a[i];auto s=rows[i];counts[s.why]++;
        if(s.why==4)printf("%d %d %d out of side range\n",h.p,h.n,h.k);
        else if(s.why==0)printf("%d %d %d pending pair %d %d price %.7f\n",h.p,h.n,h.k,s.p,s.t,s.lower);
        else printf("%d %d %d %s %.7f\n",h.p,h.n,h.k,
                    s.why==1?"corners":s.why==2?"ordinary":"combined",s.lower);
    }
    printf("prior %d ordinary %d combined %d pending %d outside %d\n",
           counts[1],counts[2],counts[3],counts[0],counts[4]);
}
}
int main(int argc,char**argv){
    assert(argc==3);init();indexCeilings();flight::read(argv[1]);flight::regression();
    lip::start=middle::cell(284);
    eastprice::run(argv[2]);
}

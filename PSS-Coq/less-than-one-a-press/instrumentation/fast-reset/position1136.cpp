// Prepared positions, not controller inputs. See position1136.md.
#include "../late-1042/search/motion.h"

struct Path {
    int count=0, w[6]={}, n[6]={};
    M post[6]={};
    bool transfer() const {
        return count>=2 && (w[0]==1135 || w[0]==1136) && (w[1]==1009 || w[1]==1008);
    }
    bool chain() const {
        return transfer() && count==6 && (w[2]==1205 || w[2]==1195) && w[3]==1014 &&
            (w[4]==1201 || w[4]==1202) && (w[5]==1191 || w[5]==1192);
    }
    void print() const {
        for(int j=0;j<count;++j){
            printf(" %d@%d",w[j],n[j]);
            post[j].print();
        }
        puts("");
    }
};

Path follow(M m, int limit) {
    Path p;
    for(int n=1;n<=limit;n++){
        int w=frame(m);
        if(w<0) break;
        if(!w) continue;
        int i=p.count++;
        p.w[i]=w; p.n[i]=n; p.post[i]=m;
        if(p.count==6 || (i==0 && w!=1135 && w!=1136) ||
           (i==1 && !p.transfer()) || (i==2 && w!=1205 && w!=1195)) break;
    }
    return p;
}

// Find the closest positive whole-unit X change that opens the shortcut.
// Keep Z, signed speed and facing from the JP state before the first turn.
// Query matching floor and Y, allowing the observed point to be on the road.
void shifts(M start) {
    Path ref=follow(start,48);
    assert(ref.w[0]==1136 && (ref.w[1]==1062 || ref.w[1]==1063 || ref.w[1]==1064));
    printf("control"); start.print(); ref.print();
    map<int,int> next;
    int first=-1, last=-1, chains=0, tried=0;
    for(int dx=0;dx<=800;++dx){
        M m=start;
        m.x+=dx;
        m.f=floorAt(m.x,-3500,m.z,m.y);
        if(m.f<1400 || m.f>1429)continue;
        ++tried;
        auto p=follow(m,48);
        if(!p.transfer())continue;
        ++next[p.w[2]];
        if(first<0){
            first=dx;
            printf("first +%d",dx);m.print();p.print();
        }
        if(p.chain() && chains++==0){
            printf("chain +%d",dx); m.print(); p.print();
        }
        last=dx;
    }
    printf("tried %d min %d max %d chains %d following",tried,first,last,chains);
    for(auto [w,c]:next) printf(" %d:%d",w,c);
    puts("");
    assert(!chains && next.size()==1 && next.count(1200));
    if(start.a==1098) assert(first==586 && next[1200]==184);
}

// Sample the entire width of the road and a full update of Z phases.
// speed is the supplied post-crossing magnitude. Ground collision is active.
void mouth(int lo) {
    int total=0, first=0, direct=0, chain=0;
    map<int,int> next;
    M east{}, nearest{};
    for(int x=-6819;x<=-5895;x+=12)
    for(int z=3667;z<=4067;z+=20)
    for(int v=330;v<=390;v+=4)
    for(int a=lo;a<=lo+64;++a){
        M m{float(x),0,float(z),float(-v),a,0};
        m.f=floorAt(x,-4500,z,m.y);
        if(m.f!=778 && m.f!=782)continue;
        ++total;
        auto p=follow(m,80);
        if(p.w[0]!=1135 && p.w[0]!=1136)continue;
        if(!first++ || east.x<p.post[0].x){
            east=p.post[0]; nearest=m;
        }
        ++next[p.w[1]];
        direct+=p.transfer();
        chain+=p.chain();
    }
    printf("yaw %d total %d first %d direct %d chain %d next",lo,total,first,direct,chain);
    for(auto [w,c]:next) printf(" %d:%d",w,c);
    assert(total==1622400 && first==total && !direct && !chain);
    assert(next[1062]+next[1063]+next[1064]==total);
    printf(" eastmost");nearest.print();east.print();puts("");
}

// For each complete early chain, vary a second supplied facing after
// 3671, 3672, 3673 or 3674. Record the first 903/1034 or 903/1038 drop.
// A drop here is not a box-star pickup. The neutral branch supplies no yaw.
struct Hits {
    bool prev=false, pair=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int id,float,float,float) {
        if(q && r==50 && prev && (id==1034 || id==1038)) pair=true;
        prev=q && r==50 && id==903;
    }
};
void second(M turn, int h) {
    int unchanged=0;
    M neutral=turn;
    for(int t=3672;t<=3684;t++){
        Hits obs;
        int w=frame(neutral,obs);
        unchanged+=obs.pair;
        if(w<0)break;
    }
    assert(!unchanged);
    for(int n=3671;n<=3674;n++){
        int pairs=0, launches=0, sector=0, good=0;
        int low=32768,high=-32769;
        for(int a=-32768;a<32768;++a){
            M m=turn;
            m.a=a;
            for(int t=n+1;t<=3684;t++){
                Hits obs;
                int w=frame(m,obs);
                if((w==1189 || w==1190) && m.s>0 && m.a>=-14592 && m.a<=-13984)++sector;
                if(obs.pair){
                    ++pairs;
                    if(w==-1){
                        ++launches;
                        if(m.x>=919 && m.s>0){
                            ++good;
                            low=min(low,a);
                            high=max(high,a);
                        }
                    }
                    break;
                }
                if(w<0)break;
            }
        }
        printf("late %d %d sector %d pairs %d drops %d x919 %d",h,n,sector,pairs,launches,good);
        if(good) printf(" min %d max %d",low,high);
        puts("");
        if(h>=1129 && n==3674){
            assert(pairs==15 && launches==15 && good==15 && low==-7408 && high==-7394);
        } else assert(!pairs);
        frame(turn);
    }
}

// Ordinary yaw-zero JP row 5057 at 3628. First grant only the early
// heading. Test the successful prefixes separately with second().
void late(){
    M m{-5895,-4087.30249f,-1214.963135f,-362.780701f,0,1410};
    for(int n=3628;n<=3636;++n){
        int transfers=0, chains=0, timed=0;
        printf("prefix %d",n);m.print();puts("");
        for(int h=1096;h<=1160;h++){
            M s=m;
            s.a=h;
            auto p=follow(s,55);
            if(p.transfer()) ++transfers;
            if(p.chain()){
                assert(n==3629 && 1120<=h && h<=1130 && p.n[5]+n==3671);
                printf("chain %d",h); p.post[5].print(); puts("");
                second(p.post[5], h);
                ++chains;
                if(p.n[5]+n==3671)++timed;
            }
            if(n==3629 && h==1130){
                assert(p.chain() && p.post[5].a==-32044 && p.n[5]==42);
                printf("\n5057");p.print();
            }
        }
        assert(chains==(n==3629?11:0));
        printf("at %d transfers %d chains %d on3671 %d\n",n,transfers,chains,timed);
        frame(m);
    }
}

int main(){
    init();
    shifts({-6560.962402f,-3768.050049f,-3590.52124f,-331.083801f,1098,1416});
    shifts({-6570.763672f,-3773.334229f,-3556.411621f,-329.983795f,1148,1416});
    shifts({-6591.637695f,-3784.692383f,-3483.766602f,-326.122711f,1104,1416});
    shifts({-6538.749512f,-3756.201660f,-3667.825439f,-320.157471f,1097,1407});
    late();
    mouth(1096);
    mouth(1756);
}

// Local braking comparison at Rory's corner. Only the facing varies.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"
// Conditional bound for the quarter from a 24 reset to a 50 pair.
// Assume x0 in [1479.6,1480.05], z0 in [-2786.7,-2785.95],
// proposed x<=1456.05 and z<=-2809.95, plus <=.001 per axis
// for motion rounding. These are the local boxes in docs/rory-pin.md.
void quarter_limit(){
    const auto &a=ts[894], &b=ts[1050];
    assert(a.x==0 && a.y==0 && a.z>0 && b.x>0 && b.y==0 && b.z<0);
    // More negative values fail the radius-50 test, even with .01 slack.
    assert(a.z*(-2860.05)+a.o < -50.01);
    assert(b.x*1405.60 + b.z*(-2860.05)+b.o < -50.01);
    assert(ts[1541].y>=.995);
    for(int i=0;i<65536;i+=16)
        assert(hypot(double(sn(i)),double(cs(i)))>=.99999);
    const double bound=4*hypot(1480.05-1405.60+.001,2860.05-2785.95+.001)/.995/.99999;
    cout<<"local quarter bound "<<setprecision(12)<<bound<<'\n';
    assert(bound<422.286);
}
int main(){
    init();
    quarter_limit();
    for(bool captured : {false,true}){
        using Score=tuple<float,int,int,int>;
        vector<Score> scores;
        for(int yaw=-32768;yaw<32768;yaw+=16){
            M m=start(295.8f,yaw);
            if(captured){
                m.x=1479.9991455f;
                m.y=-1942.6053467f;
                m.z=-2786.1645508f;
            }
            int consecutive=0;
            for(int i=1;i<=2000;++i){
                Pin p;
                if(update(m,p))break;
                bool paired=p.pairs==4&&m.f==1541&&m.x>=1478&&m.x<1481&&m.z<-2785;
                consecutive=paired?consecutive+1:0;
                if(consecutive>=2){
                    if(!scores.empty()&&get<1>(scores.back())==yaw)scores.pop_back();
                    scores.emplace_back(m.s,yaw,i,consecutive);
                }
            }
        }
        sort(scores.rbegin(),scores.rend());
        cout<<(captured?"corner":"incoming")<<" qualifying bins "<<scores.size()<<'\n';
        for(unsigned k=0;k<min<size_t>(5,scores.size());++k){
            auto [speed,yaw,i,n]=scores[k];
            cout<<setprecision(10)<<speed<<" yaw "<<yaw<<" update "<<i<<" consecutive "<<n<<'\n';
        }
    }
}

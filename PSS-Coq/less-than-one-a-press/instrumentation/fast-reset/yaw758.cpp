// Counterfactual starts at three JP X coordinates. No synthetic turn later.
// Static uninterrupted ground screen only. A match is still a replay target.
#include "../late-1042/search/motion.h"

int main(){
    init();
    vector<pair<float,float>> goal;
    float x0,z0;
    while(cin>>x0>>z0) goal.push_back({x0,z0});
    assert(cin.eof() && goal.size()==255);
    // Check the position envelope in Even758.goal on the archived starts
    // and on two fractional positive controls (each value is binary32).
    auto covered = [](double x,double z){
        return 1685<=x && x<=1941 && -5733<=z && z<=-5582
            && -29500<=9*x+8*z && 9*x+8*z<=-28400;
    };
    for(auto [x,z]:goal) assert(covered(x,z));
    assert(covered(1769.0718994140625,-5631.66552734375));
    assert(covered(1769.0716552734375,-5631.66552734375));
    for(float x:{-5895.f,-5895.57373046875f,-5923.f}){
        int completed=0, signedSpeed=0, yaw=0, near=0, both=0;
        float best=1e9f, ideal=1e9f;
        int bestYaw=0, idealYaw=0;
        for(int h=-32768;h<=32767;h++){
            M p{x,-4567.50048828125f,3863.36328125f,-370.2113037109375f,h,782};
            bool ok=true;
            vector<int> walls;
            for(int j=3615;j<=3670;j++){
                int w=frame(p);
                if(w<0){ok=false;break;}
                if(w>0)walls.push_back(w);
            }
            if(h==182||h==16604||h==-3||h==-19){
                cout<<setprecision(10)<<x<<" diagnostic "<<h<<" supported "<<ok<<" walls";
                for(int w:walls)cout<<" "<<w;
                p.print();cout<<"\n";
            }
            if(!ok)continue;
            completed++;
            if(p.s!=-314.2113037109375f)continue;
            signedSpeed++;
            if(h==0)assert(p.a==-24158 && p.f==1508);
            float d=1e9f;
            for(auto [u,v]:goal)d=min(d,hypotf(p.x-u,p.z-v));
            if(d<best){best=d;bestYaw=h;}
            if(d<=2)near++;
            if(p.a==-7554){
                yaw++;
                if(d<=2)both++;
                if(d<ideal){ideal=d;idealYaw=h;}
                if(d<=100){
                    cout<<x<<" start "<<h<<" gap "<<d<<" walls";
                    for(int w:walls)cout<<" "<<w;
                    p.print(); cout<<"\n";
                }
            }
        }
        cout<<setprecision(10)<<x<<" completed "<<completed<<" speed "<<signedSpeed
            <<" gap<=2 "<<near<<" yaw "<<yaw<<" both "<<both
            <<" nearest "<<best<<" at "<<bestYaw;
        if(yaw)cout<<" nearest with yaw "<<ideal<<" at "<<idealYaw;
        cout<<"\n";
    }
}

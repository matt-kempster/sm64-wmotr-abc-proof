#include "../late-1042/search/motion.h"
int main() {
    init();
    cout<<setprecision(10);
    for(int s=35600;s<=36100;s+=5){
        int c=0,h=0,m=0,u=0;
        for(int x=-6875;x<=-6850;++x)for(int z=4135;z<=4155;z++){
            M p{float(x),-4587,float(z),-s/100.f,-1637,1783};
            for(int k=1;k<=76;k++){
                int w=frame(p);
                if(w<0)break;
                if(w==1062)c++;
                if(w==1061)h++;
                if(w==1055)m++;
                if(w==1189)u++;
            }
        }
        cout<<"fixed "<<s<<" "<<c<<" "<<h<<" "<<m<<" "<<u<<"\n";
    }
    for(float s : {-358.75f,-359.58380127f,-360.68383789f,-361.783844f}){
        int best=65536, hi=0;
        map<int,set<int>> angles;
        for(int x=-6875;x<=-6850;x+=2)for(int z=4135;z<=4155;z+=2)for(int a=-3400;a<=0;a+=4){
            M p{float(x),-4587,float(z),s,a,1783};
            for(int k=1;k<=76;k++){
                int w=frame(p);
                if(w<0)break;
                if(w==1055){
                    angles[w].insert(a);
                    int err=abs(p.a+12615);
                    if(err<best){
                        best=err;
                        if(err<=8) cout<<"aim "<<s<<" "<<x<<" "<<z<<" "<<a<<" "<<k<<" "<<p.x<<" "<<p.z<<" "<<p.s<<" "<<p.a<<"\n";
                    }
                }
                if((w==1189||w==1190) && p.s>0){
                    angles[w].insert(a);
                    hi=max(hi,int(p.s));
                }
            }
        }
        cout<<"sweep "<<s<<" "<<best<<" "<<hi;
        for(auto &[w,g]:angles) cout<<" "<<w<<":"<<g.size()<<":"<<*g.begin()<<":"<<*g.rbegin();
        cout<<"\n";
    }
}

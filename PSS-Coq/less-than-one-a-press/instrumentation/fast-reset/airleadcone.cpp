// Can a steered trajectory from the exact earlier cells get far enough
// downhill? Retain both coordinate intervals and oblique displacement.
#define PSS_AIRLEAD_LIBRARY
#include "airlead.cpp"
namespace cone {
using namespace lead;
struct Box {
    I x,z;
    double w,hi;
    void intersect(Step s){
        x.l=max(s.x.l,x.l);x.h=min(s.x.h,x.h);
        z.l=max(s.z.l,z.l);z.h=min(s.z.h,z.h);
        trim();
    }
    void trim(){
        z.l=max(z.l,float(w*x.l-hi-.005));
        x.h=min(x.h,float((hi+z.h)/w+.005));
        hi=min(hi,w*x.h-z.l);
    }
    bool empty() const {return x.l>x.h||z.l>z.h||w*x.l-z.h>hi;}
    // A static wall uses the initial query location for every triangle.
    // Grant independent optional pushes for all potential hits. Bounding
    // with both the projected displacement and the projected end position
    // prevents combining a push on one edge with travel along the other.
    void poll(I y,float r,Step out){
        I X=x,Z=z;
        double H=hi;
        for(auto &b:blocks){
            if(!x.meets(b.x)||!z.meets(b.z))continue;
            I u(max(x.l,b.x.l),min(x.h,b.x.h)),v(max(z.l,b.z.l),min(z.h,b.z.h));
            if(w*u.l-v.h>hi)continue;
            I a=u,c=v;
            double gain=0;
            for(auto t:*b.walls){
                if(y.l>t->high||y.h<t->low)continue;
                I d=u*t->x+y*t->y+v*t->z+t->o;
                if(d.l>r||d.h< -r)continue;
                I coord=t->proj?v*(-1):u;
                bool ok=true;
                for(int k=0;k<3;k++){
                    I side=(I(t->h[k])-y)*t->du[k]-(I(t->u[k])-coord)*t->dh[k];
                    if((t->pos?side:side*(-1)).l>0)ok=false;
                }
                if(!ok)continue;
                I push(0,r-max(-r,d.l));
                a=a+push*t->x;c=c+push*t->z;
                gain+=max(0.,(w*t->x-t->z)*push.h)+.01;
            }
            if(!a.meets(out.x)||!c.meets(out.z))continue;
            X=hull(X,a);Z=hull(Z,c);
            H=max(H,min(min(hi,w*u.h-v.l)+gain,w*min(a.h,out.x.h)-max(c.l,out.z.l)));
        }
        x=X;z=Z;hi=H;intersect(out);
    }
};
struct Case {int j,n,id,x,X,z,Z;float low,high;int cells;};
I rangeY=Y;
vector<Step> suffix;
void backward(Case c){
    Step p=goal.p;p.y=rangeY;
    suffix.clear();
    for(int i=0;i<c.n;i++){
        for(int q=0;q<4;q++){
            suffix.push_back(p);assert(undo(p,30,50));
            suffix.push_back(p);assert(undo(p,150,50));
            p.x=p.x-dx[i];p.z=p.z-dz[i];
            p.y=p.y-vy(c.j,c.n-1-i)*.25f+I(-.002f,.002f);
        }
        suffix.push_back(p);assert(undo(p,30,24));
        suffix.push_back(p);assert(undo(p,60,50));
    }
    suffix.push_back(p);
}
bool possible(Case c,int lo,int top,double w,double &best){
    auto [j,n,id,x,X,z,Z,low,high,cells]=c;
    I y(low,high);
    assert(x>0&&z>0);
    Box p{{float(x),float(X+1)},{float(z),float(Z+1)},w,w*(X+1)-z};
    for(int i=1;i<=n;i++){
        int k=n-i;
        int a=max(lo-513*i,-23728-513*k),b=min(top+513*i,-23721+513*k);
        I vx=nil(),vz=nil();
        double maxd=-1e6;
        for(int t=a&~15;t<=b;t+=16){
            int delta=max({0,t+23721,-23728-t-15});
            // Reverse the speed loss bound in Rebound14.loss. A heading
            // change also consumes part of the possible speed loss.
            double high=min(2.86*k,3.092*k-7.*delta/4096);
            I speed(float(292.614-.16*k),float(292.616+high));
            I X=speed*sn(t),Z=speed*cs(t);
            vx=hull(vx,X);vz=hull(vz,Z);
            double d=w*sn(t)-cs(t);
            maxd=max(maxd,max(speed.l*d,speed.h*d));
        }
        int index=10*(k+1);
        p.intersect(suffix[index]);if(p.empty())return false;
        p.poll(y+60,50,suffix[--index]);if(p.empty())return false;
        p.poll(y+30,24,suffix[--index]);if(p.empty())return false;
        for(int q=0;q<4;q++){
            y=y+vy(j,i-1)*.25f;
            p.x=p.x+vx*.25f;p.z=p.z+vz*.25f;
            p.hi+=maxd*.25+.01;
            p.trim();if(p.empty())return false;
            p.poll(y+150,50,suffix[--index]);if(p.empty())return false;
            p.poll(y+30,50,suffix[--index]);if(p.empty())return false;
            p.x.l=max(-8193.f,p.x.l);p.x.h=min(8193.f,p.x.h);
            p.z.l=max(-8193.f,p.z.l);p.z.h=min(8193.f,p.z.h);
            p.trim();if(p.empty())return false;
        }
        assert(index==10*k);
    }
    assert(y.meets(rangeY));
    if(!p.x.meets(goal.p.x)||!p.z.meets(goal.p.z))return false;
    auto margin=p.hi-(w*1588+2694);
    best=max(best,margin);
    return margin>=0;
}
vector<pair<int,int>> solve(Case c,int step){
    backward(c);
    vector<pair<int,int>> result;
    int open=0,total=0;
    double high=-1e6;
    I angles=nil();
    for(int l=-23728-c.n*513;l<=-23721+c.n*513;l+=step){
        int h=min(l+step-1,-23721+c.n*513);
        ++total;
        if(!possible(c,l,h,c.id==1619?1:.375,high))continue;
        result.emplace_back(l,h);
        open++;angles=hull(angles,I(l,h));
    }
    printf("group %d %d %d %d %d %d\n",c.id,c.j,c.n,c.cells,open,total);
    return result;
}
}
int main(int argc,char**argv){
    setup();
    assert(argc==2||argc==4);
    if(argc==4)cone::rangeY=I(stof(argv[2]),stof(argv[3]));
    ifstream in(argv[1]);assert(in);
    for(int i=0;i<34;i++){
        lead::dx[i]=travel(true,lead::goal,i,513*i);
        lead::dz[i]=travel(false,lead::goal,i,513*i);
    }
    int groups=0,retained=0,cells=0;
    string line;
    while(getline(in,line)){
        cone::Case c;
        if(sscanf(line.c_str(),"cell %d %d %d %d %d %d %d %f %f %d",
          &c.j,&c.n,&c.id,&c.x,&c.X,&c.z,&c.Z,&c.low,&c.high,&c.cells)!=10)continue;
        groups++;
        auto bins=cone::solve(c,256);
        if(bins.size()){retained++;cells+=c.cells;}
        for(auto [lo,hi]:bins)printf("bin %d %d %d %d %d\n",c.id,c.j,lo,hi,c.n);
    }
    assert(groups==(argc==2?5:51));
    printf("groups %d retained %d cells %d\n",groups,retained,cells);
}

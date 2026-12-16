// Static first-person deceleration. Screen ordinary turns, then test
// for a return through X=993 with no additional push after 1190.
#include "../late-1042/search/motion.h"

bool ordinary(int a, int w) {
    int d=abs(int(s16(ts[w].ang-a)));
    return d<0x2aaa || d>0x5555;
}

struct Probe {
    bool touched=false, pair=false, first=false;
    void touch(int i,float r,int w,float,float,float) {
        touched=true;
        if(first && w==1034 && r==50) pair=true;
        first=(w==903 && r==50);
    }
    void step(int,float,float,float,int,float,float) { first=false; }
};

struct Row {
    int trials=0, passed=0, clean=0, paired=0;
    double best=-1e9;
    M prior{},a{},b{},c{};

    void sample(M m, M p={}) {
        ++trials;
        M start=m,turn{};
        for(int i=1;i<=16;i++) {
            int w=frame(m);
            if(w<0 || fabsf(m.s)<293) return;
            if(w==0) continue;
            if(!turn.f) {
                if(w!=1038 && w!=1034) return;
                turn=m;
                continue;
            }
            if(w!=1190 && w!=1189) return;
            ++passed;
            M k=m;
            for(int j=0;j<6 && k.x>993;j++) {
                M before=k;
                Probe q;
                int u=frame(k,q);
                if(q.pair) ++paired;
                if(q.touched || u!=0) return;
                if(k.x<=993) {
                    ++clean;
                    double z=before.z+(993.-before.x)*(k.z-before.z)/(k.x-before.x);
                    if(z>best) {
                        best=z;prior=p;a=start;b=turn;c=m;
                    }
                    return;
                }
            }
            return;
        }
    }

    void print(const char* label) const {
        printf("%s %d %d %d %d",label,trials,passed,clean,paired);
        if(clean) {
            printf(" %.9f",best);
            if(prior.f) prior.print();
            a.print(); b.print(); c.print();
        }
        puts(""); fflush(stdout);
    }
};

int main(){
    init();
    // First grant a point on the +50 offset plane and the outgoing
    // yaw/speed without requiring the contact that produced it.
    for(float speed:{310.f,315.9427185058594f,319.f,323.f}) {
        Row all,track,window;
        for(int a=0;a<65536;a++) {
            int b=s16(2*ts[1038].ang-a),c=s16(2*ts[1190].ang-b);
            if(!ordinary(a,1192) || !ordinary(a,1038) || !ordinary(b,1190)) continue;
            if(-sn(a)*ts[1192].x-cs(a)*ts[1192].z<=0 || cs(a)>=0 || sn(b)<=0 || sn(c)<=0) continue;
            if((a&15)!=6 && (a&15)!=9 && (a&15)!=10) continue;
            for(int i=944;i<=1683;i++) {
                float x=i,z=(50-ts[1192].x*x-ts[1192].o)/ts[1192].z,y;
                int f=floorAt(x,-2100,z,y);
                if(f<1460 || f>1540) continue;
                M m{x,y,z,-speed,s16(a),f};
                all.sample(m);
                if(a==31702) track.sample(m);
                if(c>=17904 && c<=20015) window.sample(m);
            }
        }
        printf("speed %.9g\n",speed);
        all.print("all"); track.print("31702"); window.print("320-window");
    }
    // Supply the state one update earlier at start 40's actual speed.
    Row prior,fixed;
    for(int a=31002;a<=33400;a+=16) {
        for(int x=600;x<=1000;x+=2) for(int z=-6776;z<=-6296;z+=2) {
            float y;
            int f=floorAt(x,-2100,z,y);
            if(f<1460 || f>1540) continue;
            M p{float(x),y,float(z),316.9427185058594f,s16(2*ts[1192].ang-a),f};
            M m=p;
            int w=frame(m);
            if(w==1191 || w==1192) prior.sample(m,p);
            if(a==31706) {
                p.a=21564;
                m=p;
                w=frame(m);
                if(w==1191 || w==1192) fixed.sample(m,p);
            }
        }
    }
    prior.print("prior"); fixed.print("prior-heading-21564");
}

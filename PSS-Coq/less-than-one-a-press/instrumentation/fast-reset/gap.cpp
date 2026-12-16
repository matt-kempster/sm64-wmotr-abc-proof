// Diagnostic only. At the 3660 east braking position, replace the
// velocity with a fixed vector. Reuse the existing four ground probes.
// No controller, action change or proof of a viable air route is implied.
#include "../late-1042/search/motion.h"
struct Trace {
    int q = 0;
    void touch(int,float,int,float,float,float) {}
    void step(int i,float,float,float,int,float,float) { q=i; }
};
int main(){
    init();
    cout << setprecision(10);
    for(int i : {1128,1129,1135,1136})
        cout << "wall " << i << " normal yaw " << ts[i].ang << '\n';
    int total=0, dropped=0, least=32768;
    for(int speed=306;speed<=320;speed++){
        int first=32768,last=-1,count=0;
        for(int yaw=0;yaw<16384;yaw+=16){
            // frame takes one unit off the magnitude before the probes.
            M m{-6551.490234375f,-3762.90185546875f,-3623.48681640625f,
                -1.f-speed,yaw,1416};
            Trace obs;
            int event=frame(m,obs);
            total++;
            if(event!=-1)continue;
            assert(m.f==1653 && m.s==-speed);
            if(!count){
                first=yaw;
                if(speed==319){
                    cout << "example before wall pushes, vx vz " << -speed*sn(yaw)
                         << " " << -speed*cs(yaw) << " departure Q" << obs.q << " ";
                    m.print(); cout << '\n';
                }
            }
            last=yaw; count++;
        }
        least=min(first,least);
        dropped+=count;
        cout << speed << " departures " << count << " first " << first << " last " << last << '\n';
    }
    cout << dropped << " departures of " << total << " least yaw " << least << '\n';
}

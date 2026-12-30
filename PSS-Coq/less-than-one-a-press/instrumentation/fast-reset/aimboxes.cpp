// Earlier steering and first-quarter starts at the corner. Use the same
// binary32 movement routines and the same JP check as aimcorridor.
#define PSS_AIMCORRIDOR_LIBRARY
#include "aimcorridor.cpp"

bool box(int f,float x,float z){
    int i=int(x),j=int(z);
    if(j< -2788||j> -2783)return false;
    if(f==1541)return i==1476;
    return f==1220&&1470<=i&&i<=1472&&j>=-2787+2*(i-1470);
}
void dense(int f,int ix,int iz){
    assert(box(f,ix,iz)&&ts[f].contains(ix,iz));
    long reads=0,good=0;
    #pragma omp parallel for num_threads(4) reduction(+:reads,good)
    for(int i=0;i<8192;i++){
        M prev{};bool ok=false;
        for(int j=0;j<4096;j++){
            float x=ix+i/8192.f,z=iz-j/4096.f;
            Entry e;Contacts c;Exit p;
            bool allowed=iz!=-2788||j<=3116;
            if(!startPoint(f,x,z,e)||!e.airClear||e.prior.size){
                assert(!allowed);continue;
            }
            if(!roll(e,motion,c,p)||p.q!=1||c.size!=2||c.hits[0].id!=894||c.hits[1].id!=894){
                assert(!allowed);continue;
            }
            auto m=p.end;
            if(m.x!=prev.x||m.y!=prev.y||m.z!=prev.z||m.f!=prev.f){
                ok=fly(m)==3;prev=m;reads++;
            }
            assert(ok==allowed);good+=ok;
        }
    }
    cout<<f<<','<<ix<<','<<iz<<','<<setprecision(12)<<ts[f].floor(ix,iz)<<','<<reads<<','<<good<<'\n'<<flush;
}
// Change two earlier steering inputs, then pay for the change in speed
// with one later input. The last eleven movements originally turn at 512.
int base(int n){return n==7?4112:n<21?4096:16384;}
float nextv(float v,int dir){return ((v-.35f)+1.5f*cs(dir))-1.f;}
void redirect(){
    int count=0,vequal=0,aligned=0,exact=0;
    float best=1000;
    // Check the exact turn and speed of the unmodified line first.
    int m=20,late=4096;
    auto tryPath=[&](int i,int j,int k,int a1,int a2,int a3,bool baseline){
        Air r{{4573.7958984375f,-403.5018310546875f,5935.4306640625f,305.3633117675781f,32573,1601},4,0,2,1};
        M prior{};int code=0;
        for(int n=0;n<32;n++){
            prior=r.m;
            code=r.test(n==i?a1:n==j?a2:n==k?a3:n==m?late:base(n));
            if(code!=1)break;
        }
        if(baseline)assert(code==-3&&r.m.s==before.s&&r.m.x==before.x&&r.m.z==before.z&&r.m.a==before.a);
        if(r.t!=34||code!=-3||(r.m.f!=1220&&r.m.f!=1541))return;
        assert(r.m.s==before.s&&r.m.a>=-23216&&r.m.a<=-23201);
        Entry e;Contacts c;Exit p;
        if(!startPoint(r.m.f,r.m.x,r.m.z,e)||!e.airClear||e.prior.size)return;
        auto mv=slide303(r.m,-3376,1.f);
        assert(mv.s==motion.s&&mv.yaw==motion.yaw&&mv.vx==motion.vx&&mv.vz==motion.vz);
        if(!roll(e,mv,c,p)||fly(p.end)!=3)return;
        if(baseline)return;
        bool in=box(r.m.f,r.m.x,r.m.z)&&r.m.z>=-2788-3116/4096.f;
        float dist=hypotf(r.m.x-1476.838f,r.m.z+2786.004f);
        if(in||dist<best){
            printf("hit %d %d %d %d %d %d %d %d %d",in,i,j,m,k,a1,a2,late,a3);
            prior.print();r.m.print();printf(" q%d\n",p.q);best=min(best,dist);
        }
        exact+=in;
    };
    tryPath(-1,-1,-1,0,0,0,true);
    for(late=4096;late<=6016;late+=16)
    for(int i=0;i<=1;i++)for(int j=3;j<=14;j++){
        float start=305.3633117675781f;
        int angle=32573;
        for(int n=0;n<i;n++){start=nextv(start,base(n));angle=s16(int(angle+512.f*sn(base(n))));}
        for(int u=4512;u<=7872;u+=16){
            float v=nextv(start,u);int yaw=s16(int(angle+512.f*sn(u)));
            for(int n=i+1;n<j;n++){v=nextv(v,base(n));yaw=s16(int(yaw+512.f*sn(base(n))));}
            for(int w=0;w<=4096;w+=16){
                count++;
                float s=nextv(v,w);int y=s16(int(yaw+512.f*sn(w)));
                for(int n=j+1;n<21;n++){int dir=n==m?late:base(n);s=nextv(s,dir);y=s16(int(y+512.f*sn(dir)));}
                if(y+11*512< -23216||y+10*512> -23201)continue;
                // At these speeds the ten unmodified increments are
                // identical in binary32. Check every placement separately.
                float want=before.s-10*(nextv(s,16384)-s);
                int l=0,h=2048;
                while(l<h){
                    int mid=(l+h)/2;
                    if(nextv(s,16*mid)>want)l=mid+1;else h=mid;
                }
                if(nextv(s,l*16)!=want)continue;
                vequal++;
                int end=y+10*512+int(ceil(512.f*sn(l*16)));
                if(end< -23216||end> -23201)continue;
                aligned++;
                for(int k=21;k<=30;k++)tryPath(i,j,k,u,w,l*16,false);
            }
        }
    }
    printf("pairs %d speed %d aligned %d in %d\n",count,vequal,aligned,exact);
}
int main(int argc,char**argv){
    assert(argc==3);setup();indexCeilings();load(argv[1]);reference();
    if(string(argv[2])=="turn")redirect();
    if(string(argv[2])=="dense"){
        cout<<"floor,ix,iz,height,flights,exact\n";
        for(int x:{1476,1470,1471,1472})for(int z=-2788;z<=-2783;z++)
            for(int f:{1220,1541})if(box(f,x,z))dense(f,x,z);
    }
    return 0;
}

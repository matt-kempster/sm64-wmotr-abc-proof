// Necessary launch conditions for the +259.49295 contact on 1585.
// This program reads only the saved controller replay published for
// the supplied 1601 rebound, as a positive control of the filter.
#ifdef NDEBUG
#error "Enable assertions."
#endif
#include "aimturn.h"
namespace {
struct AirRow { float v; int yaw; };
void check(const char *file,const char *dest){
    ifstream in(file); string line;
    vector<AirRow> r;
    assert(in);
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');istringstream row(line);
        int k,act,yaw,f,t,b;float x,y,z,v,vy;
        assert(row>>k>>act>>x>>y>>z>>v>>yaw>>f>>vy>>t>>b);
        if(k<32)continue;
        assert(k==32+int(r.size())&&act==50333838&&t==int(r.size()));
        if(k==32)assert(v==291.579803466796875f&&yaw==-23408&&vy==0);
        r.push_back({v,yaw});
        if(k==72){
            assert(f==1585&&b==1&&vy==37.5f&&x==-6819.f&&y==-4155.064453125f&&z==-497.40478515625f);
            assert(v==aimturn::goal&&yaw==aimturn::goalYaw);
            break;
        }
    }
    assert(r.size()==41);
    FILE *f=fopen(dest,"w");assert(f);
    fprintf(f,"air_update,recorded_yaw,recorded_speed,yaw_lo,yaw_hi,heading_count,speed_lo,speed_hi,vx_lo,vx_hi,vz_lo,vz_hi\n");
    int widest=0,total=0;double width=0;
    for(int j=0;j<=40;j++){
        double vlo=1e9,vhi=-1e9,xlo=1e9,xhi=-1e9,zlo=1e9,zhi=-1e9;
        int count=0,l=32768,h=-32769;
        for(int a=-32768;a<32768;a++){
            auto w=aimturn::both(40,j,r[0].v,r[0].yaw,a);
            if(a==r[j].yaw)assert(r[j].v>=w.lo&&r[j].v<=w.hi);
            if(w.lo>w.hi)continue;
            count++;l=min(l,a);h=max(h,a);vlo=min(vlo,w.lo);vhi=max(vhi,w.hi);
            for(float s:{float(w.lo),float(w.hi)}){
                double vx=s*sn(a),vz=s*cs(a);
                xlo=min(xlo,vx);xhi=max(xhi,vx);zlo=min(zlo,vz);zhi=max(zhi,vz);
            }
        }
        total+=count;widest=max(widest,h-l);width=max(width,vhi-vlo);
        fprintf(f,"%d,%d,%.9g,%d,%d,%d",j,r[j].yaw,r[j].v,l,h,count);
        for(auto u:{pair<double,double>{vlo,vhi},{xlo,xhi},{zlo,zhi}})
            fprintf(f,",%.6f,%.6f",floor(u.first*1e6)*1e-6,ceil(u.second*1e6)*1e-6);
        fputc(10,f);
    }
    assert(fclose(f)==0);
    fprintf(stderr,"Reference widest yaw interval %d, speed span %.6f, total headings %d\n",widest,width,total);
    int checks=0;double margin=1e8;
    for(int a=0;a<40;a++)for(int b=a+1;b<=40;b++){
        int d=aimturn::distance(r[a].yaw,r[b].yaw);
        auto w=aimturn::for_delta(b-a,d,r[b].v);
        assert(r[a].v>=w.lo&&r[a].v<=w.hi);
        assert(d<=aimturn::maxdelta(b-a,r[a].v,r[b].v));
        margin=min(margin,min(r[a].v-w.lo,w.hi-r[a].v));
        checks++;
    }
    auto w=aimturn::window(40,r[0].yaw);
    fprintf(stderr,"%d subpaths, smallest slack %.9f. 40 movements at yaw -23408: [%.9f,%.9f], launch %.9g, max turn %d vs actual %d\n",
        checks,margin,w.lo,w.hi,r[0].v,aimturn::maxdelta(40,r[0].v),aimturn::distance(r[0].yaw));
}
}
int main(int argc,char**argv){
    assert(argc==3);
    aimturn::build();
    check(argv[1],argv[2]);
    const vector<double> speeds={250,255,259.5,265,270,275,280,285,288.390625,290,291.579803466796875,292,295,300,305,310,320,330,350,375,400};
    puts("updates,abs_turn_max_any_speed,speed_low_any_yaw,speed_high_any_yaw,speed_low_yaw_minus23408,speed_high_yaw_minus23408,turn_limit_at_reference_speed,turn_limit_at_292,turn_limit_at_300,turn_limit_at_310,turn_limit_at_320,turn_limit_at_330,turn_limit_at_350,turn_limit_at_375,turn_limit_at_400");
    for(int n=19;n<=aimturn::max_n;n++){
        auto all=aimturn::for_delta(n,0);
        printf("%d,%d,%.6f,%.6f,",n,min(32768,512*n),floor(all.lo*1e6)*1e-6,ceil(all.hi*1e6)*1e-6);
        auto work=aimturn::window(n,-23408);
        if(work.lo<=work.hi)printf("%.6f,%.6f",floor(work.lo*1e6)*1e-6,ceil(work.hi*1e6)*1e-6);
        else printf(",");
        for(int i:{10,11,13,15,16,17,18,19,20})printf(",%d",aimturn::maxdelta(n,speeds[i]));
        puts("");
        if(n==40)for(double s:speeds)fprintf(stderr,"+%.6f:%d ",s,aimturn::maxdelta(n,s));
    }
    fprintf(stderr,"\n");
}

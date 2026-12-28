// Local tests for alternative final wall turns. The quarter grants, raw
// probes and braking transition are all conditional. See pin_side_cases.md.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"
bool holds(M m){
    return trial(m,315.1f)>0 && m.s>=315.1f && m.f==1541 && m.x>1478 && m.x<1481 && m.z<-2785;
}
int last(M &m, Pin& p) {
    float h;
    float x=m.x+ts[m.f].y*((m.s*sn(m.a))*.25f);
    float z=m.z+ts[m.f].y*((m.s*cs(m.a))*.25f);
    wall(x,m.y+30,z,24,4,p);
    int u=wall(x,m.y+60,z,50,4,p);
    int f=floorAt(x,m.y,z,h);
    if(!f||m.y>h+100.f)return -1;
    m.f=f;m.x=x;m.y=h;m.z=z;
    if(!u)return 0;
    int d=abs(int(s16(ts[u].ang-m.a)));
    if(d>=0x2AAA && d<=0x5555)return 0;
    m.a=s16(2*ts[u].ang-m.a);
    m.s=-m.s;
    return u;
}

void angles(){
    int positive_glances=0,negative_glances=0,invalid=0;
    float min_x=1,min_z=1;
    for(int y=-25280;y<=-24000;y++){
        int h=s16(2*ts[1050].ang-y);
        int d=abs(int(s16(ts[1050].ang-h)));
        negative_glances+=d>=10922 && d<=21845;
        d=abs(int(s16(ts[1050].ang-y)));
        positive_glances+=d>=10922 && d<=21845;
        min_x=min(min_x,-sn(h));min_z=min(min_z,cs(h));
        invalid+=!(h>=-8646 && h<=-7366);
    }
    printf("angle limits min east %.9g min downhill %.9g glances %d %d invalid %d\n",
           min_x,min_z,positive_glances,negative_glances,invalid);
    assert(!(positive_glances||negative_glances||invalid));
}

void side(){
    // Grant the fourth quarter from anywhere near the side, even if
    // reaching its start would be impossible earlier in the movement.
    int tested=0,side_turns=0,road=0,lower_side=0,upper_side=0,air=0,other=0;
    int accepted=0;
    for(int h=-25280;h<=-24000;h+=2)
    for(float v=281.5;v<316;v+=.25f){
        int yaw=s16(2*ts[1050].ang-h);
        for(float x=1456;x<=1463;x+=1){
            float dz=ts[1220].y*((-v*cs(yaw))*.25f);
            for (int zi=0;zi<=10;zi++) {
                float z=-2810-.1f*zi-dz;
                M a{x,0,z,-v,yaw,1220};
                a.f=floorAt(a.x,-1900,a.z,a.y);
                assert(deck(a.f));
                M m=a;Pin p;tested++;
                int b=last(m,p);
                if (b!=1050 && b!=1048)continue;
                side_turns++;
                assert(m.a==h&&m.s==v&&b==1050);
                if(!deck(m.f))continue;
                road++;
                // Measure what the first quarter of braking would do.
                M q=m;
                wall(q.x,q.y+60,q.z,50,0);
                wall(q.x,q.y+30,q.z,24,0);
                float y;int f=floorAt(q.x,q.y,q.z,y);
                assert(deck(f));
                q.s-=.4f;q.s+=5.3f*fabsf(ts[f].z);
                float px=q.x+ts[f].y*((q.s*sn(h))*.25f);
                float pz=q.z+ts[f].y*((q.s*cs(h))*.25f);
                int l=wall(px,q.y+30,pz,24,1);
                int u=wall(px,q.y+60,pz,50,1);
                int ground=floorAt(px,q.y,pz,y);
                lower_side+=l==1050;
                upper_side+=u==1050;
                air+=ground==1653;
                other+=ground==1584;
                accepted+=holds(m);
            }
        }
    }
    assert(tested==7784304 && side_turns==562654 && road==511566 && !accepted);
    assert(lower_side==road && upper_side==road && other==road);
    printf("side grants %d turns %d deck %d next lower 1050 %d upper 1050 %d 1653 %d 1584 %d holds %d\n",
      tested,side_turns,road,lower_side,upper_side,air,other,accepted);
}
void post(){
    // Last quarter through either of the post end faces, including
    // samples engineered to hit the exact X=1456 projection boundary.
    int attempts=0,exits=0,success=0,any=0,outside=0;
    map<pair<int,int>,int> turns;
    float maxx=-1e9;
    for(int y=-25280;y<=-24000;y+=16)
    for(float v:{281.75f,284.f,288.f,295.8f,302.343475f,310.f,314.f}){
        float dx=ts[1220].y*((-v*sn(-y))*.25f);
        float dz=ts[1220].y*((-v*cs(-y))*.25f);
        for(int xx=1405;xx<=1460;xx++)
        for(int zi=0;zi<=152;zi++){
            M m{xx-dx,0,-1770+float(zi)-dz,-v,-y,1220};
            m.f=floorAt(m.x,-1800,m.z,m.y);
            if(!deck(m.f))continue;
            attempts++;
            Pin p;int w=last(m,p);
            if(w!=1690&&w!=1694&&w!=1687&&w!=1688)continue;
            any++;
            if(!deck(m.f)){outside++;continue;}
            assert(m.a==y && m.s==v);
            exits++;maxx=max(maxx,m.x);
            success+=holds(m);
            int f=frame(m);
            turns[{w,f<0?f:m.f}]++;
        }
    }
    assert(attempts==4772988 && exits==56700 && maxx==1456 && !success);
    assert((turns[{1687,-1}]==28350 && turns[{1690,-1}]==28350));
    printf("post grants %d turns %d outside %d deck %d max x %.6f holds %d\n",attempts,any,outside,exits,maxx,success);
    for(auto [key,v]:turns)printf("post wall %d then %d: %d\n",key.first,key.second,v);
}
void frame_test(){
    int attempts=0,turns=0,diag=0,hold=0;
    map<int,int> hits;
    for(int h=-25280;h<=-24000;h+=16)
    for(float v:{281.75f,284.f,288.f,295.8f,302.343475f,310.f,314.f})
    for(float x=1456;x<=1508;x+=2)
    for(float z=-2810;z<=-2480;z+=2){
        M m{x,0,z,-v-1,s16(2*ts[1050].ang-h),1220};
        m.f=floorAt(m.x,-1900,m.z,m.y);if(!deck(m.f))continue;
        attempts++;
        int w=frame(m);hits[w]++;
        if(w<=0)continue;
        turns++;
        if(!deck(m.f)||m.s<=0||sn(m.a)>=0||cs(m.a)>=0)continue;
        diag++;hold+=holds(m);
    }
    assert(attempts==2541294 && hits[0]==attempts);
    printf("whole movements %d turns %d diagonal %d holds %d\n",attempts,turns,diag,hold);
    for(auto [w,v]:hits)printf("wall %d: %d\n",w,v);
}

void paired(){
 M m{1406.9067383f,-1941.7073975f,-2834.0026855f,-304.923676f,0,0};
 int yaw=s16(2*ts[1050].ang+25248);
 float x=m.x-ts[1220].y*(m.s*sn(yaw)*.25f);
 float z=m.z-ts[1220].y*(m.s*cs(yaw)*.25f);
 float g; int f=floorAt(x,m.y,z,g);
 printf("projected pre x %.9g z %.9g floor %d height %.9g yaw %d\n",x,z,f,g,yaw);
 Pin p;p.loud=true;
 int l=wall(m.x,m.y+30,m.z,24,4,p);
 int u=wall(m.x,m.y+60,m.z,50,4,p);
 m.a=s16(2*ts[u].ang-yaw);m.s=-m.s;
 m.f=floorAt(m.x,m.y,m.z,m.y);
 printf("walls %d %d deck",l,u);m.print();printf(" holds %d\n",holds(m));
 int n=trial(m,315.1f,1);
 printf("end %d",n);m.print();puts("");
}

void pair_test(){
    int turns=0,stop=0,success=0,prev=0,first=0,paused=0;
    M example{},out{},final{};
    for(int h=-25280;h<=-24000;h+=16)
    for(float v=281.5f;v<=315;v+=.25f)
    for(float x=1406.f;x<=1456;x+=5.f)
    for(int i=0;i<26;i++) {
        M m{x,-1941.7073975f,-2834.01f-i,-v,s16(2*ts[1050].ang-h),0},source=m;
        Pin p;
        wall(m.x,m.y+30,m.z,24,4,p);
        int u=wall(m.x,m.y+60,m.z,50,4,p);
        if(u!=1050 || !p.pairs)continue;
        turns++;
        float px=x-ts[1220].y*(m.s*sn(m.a)*.25f);
        float pz=source.z-ts[1220].y*(m.s*cs(m.a)*.25f);
        float y;int pf=floorAt(px,m.y,pz,y);
        prev+=deck(pf);
        m.a=s16(2*ts[u].ang-m.a);m.s=-m.s;
        m.f=floorAt(m.x,m.y,m.z,m.y);
        assert(m.a==h && deck(m.f));
        M v0=m;
        Pin q;int r=update(m,q);
        stop+=r==-3;
        if(r)continue;
        first++;
        if(m.s>=315.1f||trial(m,315.1f)>0){
            if(m.s>=315.1f && m.f==1541 && m.x>1478 && m.x<1481 && m.z<-2785){
                success++;
                if(!paused){paused=1;example=source;out=v0;final=m;}
            }
        }
    }
    assert(turns==1705860 && !prev && !first && stop==1172602 && !success);
    printf("upper pairs %d prior deck %d first pass %d bonks %d success %d\n",turns,prev,first,stop,success);
    if(success){example.print();out.print();final.print();puts("");}
}
int main(){init();angles();side();post();frame_test();paired();pair_test();}

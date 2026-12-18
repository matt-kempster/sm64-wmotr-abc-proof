// Local deceleration checks for the west walk. See west1001.md.
#include "pair1198.h"

const int walls[]={770,779,770,1130,1139,1001,1198,1191};
const int exact[]={1,6,11,16,23,35,45,53};

void screen(M start){
    // Keep X, Z and yaw after 3618. Compare uniform magnitudes while
    // requiring the same turning walls and the two fast crossings.
    int first=0,second=0,all=0,prompt=0;
    float a=0,b=0,c=0;
    for(int i=348*256;i<=375*256;i++){
        M m=start;
        float mag=i/256.f;
        m.s=-mag;
        int k=0;
        bool timing=true;
        for(int j=1;j<=65;j++){
            int w=frame(m);
            if(w<0)break;
            if(!w)continue;
            if(w!=walls[k]||(!k&&j!=1))break;
            timing&=j==exact[k];
            if(k==1&&timing&&!first++)a=mag;
            if(k==2&&timing&&!second++)b=mag;
            if(++k==8){
                all++;
                if(timing&&!prompt++)c=mag;
                break;
            }
        }
    }
    printf("at");start.print();
    printf(" first %d %.9g second %d %.9g all %d exact %d %.9g\n",
           first,a,second,b,all,prompt,c);

    // Independent binary32 sweep of both five-movement crossings.
    int both=0,one=0;
    a=b=0;
    for(int i=354*32768;i<=369*32768;i++){
        M m=start;
        float mag=i/32768.f;
        m.s=-mag;
        for(int t=1;t<=11;t++){
            int w=frame(m);
            if(w!=(t==1||t==11?770:t==6?779:0))break;
            if(t==6&&!one++)a=mag;
            if(t==11&&!both++)b=mag;
        }
    }
    printf("binary32 first %d %.9g both %d %.9g\n",one,a,both,b);
    assert(one>0&&both>0);
}

// Change only yaw on 1508. Then compare a joint speed-and-yaw grid.
// Count only the first T11 pair in six movements on the first search.
void late(M p){
    int pairs=0,good=0;
    for(int a=-32768;a<=32767;a++){
        M m=p;
        m.a=a;
        for(int j=0;j<6;j++){
            Pair obs;
            int w=frame(m,obs);
            if(obs.pair){pairs++;break;}
            if(w<0)break;
        }
    }
    printf("1508");p.print();printf(" pairs %d",pairs);
    for(int v=310*1024;v<=319*1024;v++)for(int a=-7856;a<=-7008;a+=16){
        M m=p;
        m.a=a;m.s=-v/1024.f;
        if(frame(m)!=1189||frame(m)||frame(m)||frame(m))continue;
        Pair obs;
        if(frame(m,obs)==-1&&obs.pair&&m.x>=919&&m.s>0){
            if(!good)printf(" first %.9g %d",-v/1024.f,a);
            good++;
        }
    }
    printf(" drops %d\n",good);
}

int main(){
    init();
    for(M m:{
        M{-6054.58251953125f,0,2856.56640625f,-355.508758544921875f,-5664,0},
        M{-5952.0830078125f,0,2690.033203125f,-357.88385009765625f,-5664,0},
        M{-5939.36962890625f,0,2256,-368.75f,-5664,0}
    }){
        m.f=floorAt(m.x,-4100,m.z,m.y);
        assert(m.f);
        screen(m);
    }
    late({1871.9437255859375f,-2256.03515625f,-5654.14892578125f,-295.5087585449219f,-28800,1508});
    late({1839.056640625f,-2260.871337890625f,-5680.3896484375f,-291.4181823730469f,-28856,1508});
}

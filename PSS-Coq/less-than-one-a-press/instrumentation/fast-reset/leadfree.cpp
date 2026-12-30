// Remove the final facing test on the 1597 JP rebound. Compare
// two-direction plans and note late landings separately from knockback.
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"

int main(){
    init();indexCeilings();
    struct Result{int n=0,d,e,k,t; M p;};
    map<pair<int,int>,Result> results;
    int total=0,late=0;
    for(int d=0;d<65536;d+=128)
    for(int k=1;k<=9;k++){
        Air first{{5031.962890625f,-294.47930908203125f,5474.2734375f,317.1602783203125f,26697,1597},2,0,1,1};
        int t=0,kind=1;
        while(t<k&&kind==1){kind=first.test(d);t++;}
        for(int e=0;e<65536;e+=128){
            Air m=first;
            int r=kind,n=t;
            while(n<32&&r==1){r=m.test(e);n++;}
            total++;if(n>7)late++;
            auto &row=results[{r,m.m.f}];
            if(!row.n||row.t<n||(row.t==n&&m.m.s>row.p.s))
                row={row.n,d,e,k,n,m.m};
            row.n++;
        }
    }
    printf("total %d beyond seven %d\n",total,late);
    for(auto [pair,r]:results){
        printf("result %d floor %d count %d latest %d rel %d x %d then %d final",
               pair.first,pair.second,r.n,r.t,s16(r.d),r.k,s16(r.e));
        r.p.print();puts("");
    }
}

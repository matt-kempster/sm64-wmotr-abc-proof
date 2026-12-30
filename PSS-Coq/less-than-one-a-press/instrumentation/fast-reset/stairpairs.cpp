// Enumerate fixed-X/Z lower-to-higher re-queries on the finish stairs.
// Counts include boundary points shared by several triangles. Grant
// arbitrary incoming height and disregard how Mario gets there.
#include "../late-1042/search/motion.h"
struct Pair {
    int overlap=0,ordered=0,sample=0,first=0;
    float rise=0;
};
int main(){
    init();
    map<pair<int,int>,Pair> rows;
    map<int,int> gains;
    for(int x=-6741;x<=-5973;x++)for(int z=5117;z<=5342;z++){
        auto &gridcell=grid[box(x,z)];
        for(auto a:gridcell.f)if(a->contains(x,z)){
            float h=a->floor(x,z);
            if(h< -4587.25f||h> -4483.75f)continue;
            // The lowest eligible integer Y is the most favorable for
            // selecting a lower face: higher Y only adds competitors.
            int lo=int(ceilf(h-78.f));
            float height;
            int i=floorAt(x,lo,z,height);
            for(auto b:gridcell.f)if(b->contains(x,z)){
                float u=b->floor(x,z);
                if(u-h<=.25f||int(h)<u-78.f)continue;
                auto &p=rows[{a->id,b->id}];
                p.overlap++;p.rise=u-h;
                if(i!=a->id)continue;
                p.first++;
                if(floorAt(x,h,z,height)!=b->id)continue;
                p.ordered++;
                gains[lroundf(u-h)]++;
                // One point in this cell without either body push.
                // Fractional contact freedom is not certified by this.
                float X=x-.5f,Z=z+.5f;
                if(!wall(X,h+60,Z,50,0)&&!wall(X,h+30,Z,24,0))p.sample++;
            }
        }
    }
    puts("old,new,rise,overlap,old_selectable,both_selected,midpoint_no_push");
    int n=0;
    for(auto &[k,p]:rows){
        printf("%d,%d,%.6f,%d,%d,%d,%d\n",k.first,k.second,p.rise,p.overlap,p.first,p.ordered,p.sample);
        if(p.ordered)n++;
    }
    fprintf(stderr,"pairs %zu ordered %d\n",rows.size(),n);
    for(auto [d,num]:gains)fprintf(stderr,"gain %d queries %d\n",d,num);
}

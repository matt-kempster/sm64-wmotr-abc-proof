// Extend the west approach wall ranges to the earlier rebound.
#define T11_LATEGEO_LIBRARY
#include "t11_lategeo.cpp"
namespace lategeo {
void farther(){
 map<int,set<int>> found;
 for(int k=83;k<=132;k++){
   double z0=-970.-70*(132-k)-118,z1=-3300.+70*(k-82)+118;
   for(int off:{30,60,150}){
     auto h=height(k);
     for(double x=-8191;x<=-4895;x+=32)for(double z=z0;z<=z1;z+=32){
        Region a{{float(x),float(min(-4895.,x+32))},h+off,{float(z),float(min(z1,z+32))}};
        lists(a,[&](auto& ws){for(auto t:ws)if(contact(a,t,50)!=never)found[t->id].insert(k);});
     }
   }
 }
 for(auto&[id,ks]:found){
   printf("later %d q%d..%d\n",id,*ks.begin(),*ks.rbegin());
   auto&t=ts[id];
   if(id==1401||id==1400)for(auto v:t.v)assert(v.x>=-4895);
   if(t.x>0){
     assert(t.x==1&&t.y==0&&t.z==0);
     for(auto v:t.v)assert(v.x<=-5026);
   }
   if(t.x>0)assert((id==763||id==772||id==779)&&*ks.begin()>=103);
   if(t.z>0){
     if(id==1401||id==1400)assert(*ks.rbegin()<=109&&t.proj==false);
     else assert((id==1402||id==1403)&&t.z<.499&&*ks.rbegin()<=112);
   }
 }
}

}
int main(){
 init();lategeo::check();lategeo::sides();lategeo::headings();lategeo::farther();
}

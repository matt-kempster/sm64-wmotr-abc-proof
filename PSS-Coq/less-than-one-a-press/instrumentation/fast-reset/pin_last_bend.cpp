// Local sensitivity of the 3094 return to one granted turn before 1050.
// An optional second granted turn measures the remaining cost to brake.
// See pin_last_bend.md for the exact domains. Neither edit is a controller input.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"
M states[3705];
void baseline(){
    init();
    // Seed 3094 from drop-direction/seeds at 3626. Stick -56,-127
    // has angle -4086. The camera adds -1755, inside the turn rate.
    M m{-7096.43359375f,-4587.f,4168.f,-362.7890625f,-4947,1790};
    m.a=-4086-1755;
    m.s+=1.1f;
    m.s-=1.f;
    for(int t=3627;t<=3704;t++){
      int w=frame(m);
      if(w!=0){printf("t %d w %d",t,w);m.print();puts("");}
      assert(w>=0);
      states[t]=m;
    }
    assert(m.x==2237.83984375f && m.y==-1866.3773193359375f && m.z==-2022.56982421875f &&
           m.s==-284.689056396484375f && m.a==-27107 && m.f==1541);
}

constexpr float target=281.6334228515625f;
struct Sample{
    int start,sign,yaw,t;M m;vector<int>w;
    void print()const{
        printf("t0 %d sign %d yaw %d t %d",start,sign,yaw,t);m.print();
        printf(" travel %d via",s16(m.a+(m.s<0?32768:0)));
        for(int i:w)printf(" %d",i);
        puts("");
    }
};
struct Record{
    float key=INFINITY; Sample sample;
    void offer(float k,int start,int sign,int yaw,int t,M m,const vector<int>&w){
        if(k<key){key=k;sample={start,sign,yaw,t,m,w};}
    }
    void print(const char*what)const{if(isfinite(key)){printf("%s %.8f ",what,key);sample.print();}}
};

struct BrakeSearch {
    using Key=tuple<float,float,float,float,int>;

    // Look for the least steering intervention if we grant braking with
    // unchanged positive-speed magnitude in place of another decel step.
    int nearest=40000,pins=0,hits=0,sum=65537,peak=40000,first=40000;
    Sample ex,zsum,zpeak,zfirst;
    int after=0,asum=0,apeak=0,afirst=0;
    map<Key, vector<Sample>> rows;
    void append(int st,int yaw,int t,M m,const vector<int>&w){
        rows[{m.x,m.y,m.z,m.s,m.f}].push_back({st,1,yaw,t,m,w});
    }
    void solve(){
        vector<decltype(rows)::value_type*> keys;
        for(auto &p:rows)keys.push_back(&p);
        printf("May change to positive brake: %zu distinct positive points\n",keys.size());
        #pragma omp parallel for schedule(dynamic,16) num_threads(3)
        for(int j=0;j<(int)keys.size();++j){
            const auto &choices=keys[j]->second;
            M a=choices.front().m;
            bool won=false;
            int n=40000,turn=0;
            Sample r;
            for(int y=-32752;y<-16384;y+=16){
                M u=a;u.a=y;
                if(trial(u,315.1f)<=0||u.s<315.1f||u.f!=1541||u.x<=1478||u.x>=1481||u.z>=-2785)continue;
                won=true;
                for(const auto &q:choices){
                   int d=abs(int(s16(y-q.m.a)));
                   if(d<n)n=d,r=q,turn=y;
                   int e=abs(int(s16(states[q.start].a-q.yaw)));
                   #pragma omp critical
                   {
                      if(d+e<sum)sum=d+e,zsum=q,asum=y;
                      if(max(d,e)<peak)peak=max(d,e),zpeak=q,apeak=y;
                      if(e<first)first=e,zfirst=q,afirst=y;
                   }
                }
            }
            if(won){
                #pragma omp critical
                {
                    pins++;hits+=choices.size();
                    if(n<nearest)nearest=n,ex=r,after=turn;
                }
            }
        }
        printf("points with hypothetical brake %d rows %d best %d to %d\n",pins,hits,nearest,after);
        assert(nearest<40000);
        auto report=[&](const char*name,int cost,Sample q,int y){
             int e=abs(int(s16(states[q.start].a-q.yaw))),d=abs(int(s16(y-q.m.a)));
             printf("%s %d changes %d %d to %d ",name,cost,e,d,y);q.print();
             M u=q.m;u.a=y;
             int count=trial(u,315.1f);
             printf("%d braking updates, finish",count);u.print();puts("");
             assert(count>0 && u.s>=315.1f);
        };
        report("smallest second",nearest,ex,after);
        report("smallest first",first,zfirst,afirst);
        report("smallest total",sum,zsum,asum);
        report("smallest larger turn",peak,zpeak,apeak);
    }
};

struct Stats{
    int starts=0,road=0,sw=0,down=0,pos=0,neg=0,direct=0,wall=0,paired=0;
    Record best,close,fast,bestdown,first;
    BrakeSearch* turn=nullptr;
    void inspect(int st,int sign,int yaw){
        starts++;
        M m=states[st];m.s*=sign;m.a=yaw;
        // Count each branch only once per category, even on repeated visits.
        bool flags[8]={};
        vector<int>w;bool met=false;
        for(int t=st+1;fabsf(m.s)-1>=target;t++){
            int r=frame(m);if(r<0)break;
            if(r>0){w.push_back(r);if(r==1050)met=true;}
            if(!deck(m.f))continue;
            flags[0]=true;flags[1]|=met;
            if(turn && m.s>0 && sign==1)turn->append(st,yaw,t,m,w);
            // The sign changes travel direction even when the facing is fixed.
            int a=s16(m.a+(m.s<0?32768:0));
            auto add=[&](Record&k,float value){k.offer(value,st,sign,yaw,t,m,w);};
            add(best,float(abs(int(s16(a+24544)))));
            if(cs(a)>=0)continue;
            flags[2]=true;assert(!w.empty() && w.back()==881);add(bestdown,float(abs(int(s16(a+24544)))));
            if(sn(a)>=0)continue;
            flags[3]=true;add(fast,-fabsf(m.s));
            if(m.s<0){flags[4]=true;continue;}
            flags[5]=true;flags[6]|=!met;
            add(close,float(abs(int(s16(a+24544)))));
            M u=m;
            if(trial(u,315.1f)>0 && u.s>=315.1f && u.f==1541 && u.x>1478 && u.x<1481 && u.z<-2785){
                flags[7]=true;add(first,t-st);
            }
        }
        road+=flags[0];wall+=flags[1];down+=flags[2];sw+=flags[3];neg+=flags[4];pos+=flags[5];direct+=flags[6];paired+=flags[7];
    }
    void print(int st,int sign)const{
        printf("start %d sign %d starts %d road %d wall1050 %d downhill %d SW %d neg %d pos %d direct %d success %d\n",st,sign,starts,road,wall,down,sw,neg,pos,direct,paired);
        best.print("closest travel");bestdown.print("closest downhill");close.print("closest positive");fast.print("fastest");first.print("first charge");
    }
};
int main(){
    baseline();
    Stats rows[25][2];BrakeSearch turn;

    for(int st=3674;st<=3698;st++)for(int i=0;i<2;i++){
        auto &s=rows[st-3674][i];s.turn=&turn;
        for(int yaw=-32768;yaw<=32767;yaw++)s.inspect(st,i?-1:1,yaw);
    }
    for(int i=0;i<2;i++){
        int road=0,wall=0,down=0,sw=0;
        for(auto &row:rows){
            road+=row[i].road;wall+=row[i].wall;down+=row[i].down;sw+=row[i].sw;
        }
        printf("sign multiplier %d road %d wall1050 %d downhill %d SW %d\n",i?-1:1,road,wall,down,sw);
        assert(road==(i?365152:365190) && wall==(i?82087:82110) && down==292 && sw==0);
    }
    turn.solve();
    assert(turn.rows.size()==62031 && turn.pins==1644 && turn.hits==10132);
    assert(turn.nearest==11622 && turn.first==177 && turn.sum==17773 && turn.peak==11622);
    for(int st=3674;st<=3698;st++)for(int i=0;i<2;i++)rows[st-3674][i].print(st,i?-1:1);
}

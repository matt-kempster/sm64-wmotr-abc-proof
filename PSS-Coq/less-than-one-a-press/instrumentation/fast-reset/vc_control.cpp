// Independent gameplay control for the VC conversion hypothesis.
// Compare the same sine-table phase. No position or time claim about PSS.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Preserve ordinary binary32, binary64 and assertions"
#endif
#include "../late-1042/search/motion.h"
static_assert(numeric_limits<double>::is_iec559 && sizeof(double)==8);
static_assert(numeric_limits<float>::is_iec559 && sizeof(float)==4);

float chop(double d) {
    float r=float(d);
    if(abs(double(r))>abs(d))r=nextafterf(r,0.f);
    assert(abs(double(r))<=abs(d) && abs(d)<double(nextafterf(abs(r),INFINITY)));
    return r;
}
int main(){
    assert(fegetround()==FE_TONEAREST);
    double test=nextafter(1.,0.);
    assert(float(test)==1.f && chop(test)==nextafterf(1.f,0.f));
    puts("updates,phase,nearest_y,chop_y,difference,nearest_change,chop_change");
    float original=-3065.f,a=original,b=original;
    for (int i=0;i<=78*108000;i++){
        if(i==0||i==256||i==6*108000||i==24*108000||i==48*108000||
           i==72*108000||i==78*108000) {
            printf("%d,%d,%.13g,%.13g,%.13g,%.13g,%.13g\n",i,i%256,a,b,
                   double(b)-a,double(a)-original,double(b)-original);
            if(i==256)assert(a==original && b>original);
            if(i==78*108000)assert(abs(a-original)<48 && b-a>1000 && b-a<1050);
        }
        double dy=double(sn((i%256)*256))*.58;
        a=float(double(a)-dy);
        b=chop(double(b)-dy);
    }
}

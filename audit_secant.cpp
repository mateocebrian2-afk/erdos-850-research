// Cross-check against independent integer roots and injected test points.
#define SECANT_AUDIT
#include "secant_sieve.cpp"
U reference(const Range& r,U x) {
    Z v=root(power(Z(x),r.a)<<(64*r.b),r.b);
    Z t=(v-(Z(1)<<64))/r.K;
    return t.get_ui();
}
int main() {
    U samples=0,injected=0;
    for(auto line:std::array<std::array<int,6>,5>{{
        {23,22,22,46,34,46},{30,23,46,2,36,45},{38,23,46,38,36,42},
        {23,15,6,46,34,40},{23,15,10,46,34,40}}}) {
        auto [a,b,M,K,lo,hi]=line;
        for(int s=lo;s<hi;++s) {
            Range r(a,b,s,M,K);
            U span=r.M*r.B*r.T;
            U chunks=(r.end-r.begin+span-1)/span;
            for(U j:{U(0),chunks/3,chunks/2,chunks-2,chunks-1}) {
                U x=r.begin+j*span;
                Differences delta(r,x);
                for(U i=0;i<r.T;++i,delta.advance()) {
                    U start=x+i*r.M*r.B;
                    if(start>=r.end) break;
                    if(i!=0 && i!=1 && i!=r.T/2 && i+1!=r.T &&
                       start+r.M*r.B<r.end) continue;
                    U base=U(delta.f[0]>>(64-r.k));
                    U slope=U(delta.f[1]>>64);
                    U curve=U(delta.f[2]>>(65+r.k));
                    U limit=std::min(r.B,(r.end-start+r.M-1)/r.M);
                    for(U n=0;n<limit;++n) {
                        U p=start+n*r.M;
                        U y=base+slope*n-curve*n*(r.B-n);
                        U truth=reference(r,p);
                        U diff=y-truth;
                        assert(diff+radius<=2*radius);
                        ++samples;
                        if(a==38 || (n>0 && n+1!=limit && n!=limit/2 && n%97)) continue;
                        // Shift F by a constant so this point lies within 2^-64 of an integer.
                        Differences shifted=delta;
                        shifted.f[0]-=W(truth)<<(64-r.k);
                        Counts cnt;
                        cnt.target=p;
                        cnt.scan(r,start,shifted);
                        assert(cnt.found);
                        ++injected;
                    }
                }
            }
        }
    }
    std::cout<<"exact comparisons "<<samples<<" inserted points "<<injected<<"\n";
}

// Extra equality cases in EQUALITY_BOUND.md. Sieve the progression 46k+1.
#define main initial_order_sieve
#include "order_sieve.cpp"
#undef main
int main() {
    std::vector<Pair> cases;
    for(int a:{29,30,36,37,38,43,44,45,50,51,52})
        for(int b:{23,46})
            if(b==23 || a==51) cases.emplace_back(a,b,36*a);
    // Earlier bins were covered by order_sieve.cpp.
    const U top=36;
    const U len=U(1)<<23;
    std::vector<unsigned> small;
    for(U p=3;p*p<(U(1)<<top);p+=2) {
        bool ok=true;
        for(U q:small) {
            if(q*q>p) break;
            if(p%q==0) {ok=false;break;}
        }
        if(ok) small.push_back(p);
    }
    for(U s=29;s<top;++s) {
        for(U l=U(1)<<s;l<(U(2)<<s);l+=len) {
            U h=l+len;
            // Each block starts and ends at even values.
            U k0=(l+45)/46, k1=(h+45)/46;
            std::vector<uint8_t> good(k1-k0,1);
            for(U q:small) {
                if(q*q>=h) break;
                if(q==23) continue;
                // Solve 46*k+1 = 0 (mod q) by reducing a precomputed
                // positive multiple of q equal to 1 modulo 46.
                static const auto inv=[](){
                    std::array<U,46> a{};
                    for(U i=1;i<46;++i) for(U j=1;j<46;++j)
                        if((i*j)%46==1) a[i]=j;
                    return a;
                }();
                U residue=(inv[q%46]*q-1)/46;
                U k=k0+(residue+q-k0%q)%q;
                for(;k<k1;k+=q) if(46*k+1>=q*q) good[k-k0]=0;
            }
            std::vector<U> primes;
            for(U k=k0;k<k1;++k) if(good[k-k0]) primes.push_back(46*k+1);
            for(auto& c:cases) if(s<U(c.stop)) c.block(l,s,primes);
        }
        std::cerr<<"finished bin "<<s<<"\n";
    }
    for(auto& c:cases) {
        assert(c.stop<=int(top) && !c.hits);
        std::cout<<c.a<<" "<<c.b<<" "<<29<<" "<<c.stop<<" "<<c.filtered<<" "<<c.exact<<" "<<c.hits<<"\n";
    }
}

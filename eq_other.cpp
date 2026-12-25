// Same integer sieve as in ORDER_BOUND.md, with larger upper limits.
#define main initial_order_sieve
#include "order_sieve.cpp"
#undef main
int main() {
    std::vector<Pair> pairs;
    int a,b,N,top=0;
    while(std::cin>>a>>b>>N) {
        assert((a==23 || a==46) && a>b && b>=7 && N<=34*a);
        pairs.emplace_back(a,b,N);
        pairs.back().start=29;
        top=std::max(top,pairs.back().stop);
    }
    assert(top<=38 && !pairs.empty());
    const U len=U(1)<<20;
    std::vector<unsigned> small;
    for(U p=3;p*p<(U(1)<<top);p+=2) {
        bool ok=true;
        for(U q:small) {
            if(q*q>p) break;
            if(p%q==0) {ok=false; break;}
        }
        if(ok) small.push_back(p);
    }
    for(int s=29;s<top;++s) {
        std::vector<Pair*> active;
        for(auto& c:pairs) if(c.start<=s && s<c.stop) active.push_back(&c);
        if(active.empty()) continue;
        for(U l=U(1)<<s;l<(U(2)<<s);l+=len) {
            U h=std::min(l+len,U(2)<<s);
            std::vector<uint8_t> good((h-l)/2,1);
            for(U q:small) {
                if(q*q>=h) break;
                U x=std::max(q*q,(l+q-1)/q*q);
                if(x%2==0) x+=q;
                for(;x<h;x+=2*q)good[(x-l)/2]=0;
            }
            std::vector<U> primes;
            for(U x=l+1;x<h;x+=2)if(good[(x-l)/2])primes.push_back(x);
            for(auto c:active)c->block(l,s,primes);
        }
        std::cerr<<"finished bin "<<s<<std::endl;
    }
    for(auto& c:pairs) {
        std::cout<<c.a<<" "<<c.b<<" "<<c.start<<" "<<c.stop<<" "<<c.filtered<<" "<<c.exact<<" "<<c.hits<<"\n";
        assert(c.hits==0);
    }
    return 0;
}

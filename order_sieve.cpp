// Integer Taylor sieve for the degree pairs in ORDER_BOUND.md. C++17 and GMP.
#include <gmpxx.h>
#include <cassert>
#include <cstdint>
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using Z=mpz_class;
using U=uint64_t;
using Wide=__uint128_t;
static_assert(sizeof(unsigned long)==8);
constexpr int cap=16;
using Row=std::array<U,cap>;
Z power(U p, int a) {
    Z t;
    mpz_ui_pow_ui(t.get_mpz_t(),p,a);
    return t;
}
// Only the high 16 bits of the fractional part are needed.
template<int L>
bool near(const std::vector<Row>& c,U d,int limbs) {
    const int m=L ? L : limbs;
    Row v=c.back();
    for(int j=int(c.size())-2;j>=0;--j) {
        U carry=0;
        for(int i=0;i<m;++i) {
            Wide t=Wide(v[i])*d+c[j][i]+carry;
            v[i]=U(t);
            carry=U(t>>64);
        }
    }
    U h=v[m-1]>>48;
    return h==0 || h==65535;
}
struct Expansion {
    int limbs;
    std::vector<Row> c;
    Expansion(U x,int s,int k,int a,int b) {
        // x in [2^s,2^(s+1)), d < 2^k. J terms including the constant.
        int Q=((s+1)*a+b-1)/b;
        int J=(Q+40+s-k-1)/(s-k);
        limbs=(k*(J-1)+32+63)/64;
        assert(0<limbs && limbs<=cap && J<128 && s>=16 && s>k);
        int bits=64*limbs;
        Z r=power(x,a)<<(bits*b),f;
        mpz_root(f.get_mpz_t(),r.get_mpz_t(),b);
        c.resize(J);
        for(int j=0;j<J;++j) {
            if(j) {
                f*=a-(j-1)*b;
                f/=x*(U(j)*b);
            }
            Z t;
            mpz_fdiv_r_2exp(t.get_mpz_t(),f.get_mpz_t(),bits);
            c[j].fill(0);
            mpz_export(c[j].data(),nullptr,-1,sizeof(U),0,0,t.get_mpz_t());
        }
    }
    bool test(U d) const {
        switch(limbs) {
            case 1:return near<1>(c,d,limbs);
            case 2:return near<2>(c,d,limbs);
            case 3:return near<3>(c,d,limbs);
            case 4:return near<4>(c,d,limbs);
            default:return near<0>(c,d,limbs);
        }
    }
};
// If the true order d divides both c and base-1, require
// (c/d)*gcd(d,2) <= 6. This expression can only decrease
// when d is replaced by a multiple of d dividing c.
bool allowed(int c,int residue) {
    int D=std::gcd(c,residue+c-1);
    return D>2 && (c/D)*std::gcd(D,2)<=6;
}
struct Pair {
    int a,b,start,stop;
    U filtered=0,exact=0,hits=0;
    bool possible[120]{};
    Pair(int i,int j,int N):a(i),b(j) {
        start=642/a;
        stop=(N+a-1)/a;
        for(int z=0;z<b;++z) possible[z]=allowed(b,z);
    }
    void check(U p) {
        ++exact;
        Z r=power(p,a),q;
        mpz_root(q.get_mpz_t(),r.get_mpz_t(),b);
        for(int j=0;j<2;++j,++q) {
            if(!allowed(a,int(mpz_fdiv_ui(q.get_mpz_t(),a)))) continue;
            if(q==p || q<3 || mpz_even_p(q.get_mpz_t()) || (r-1)%q!=0) continue;
            Z u;
            mpz_pow_ui(u.get_mpz_t(),q.get_mpz_t(),b);
            Z gap=abs(r-u);
            if(gap<2 || 2*(u-1)%(gap*p)!=0 || 2*(r-1)%(gap*q)!=0) continue;
            ++hits;
            std::cerr<<"unresolved "<<a<<" "<<b<<" "<<p<<" "<<q<<"\n";
        }
    }
    void block(U low,int s,const std::vector<U>& primes) {
        int k=std::min(16,(s+1)/2);
        U last=0;
        std::vector<Expansion> e;
        for(U p:primes) {
            if(!possible[p%b]) continue;
            ++filtered;
            if(s<16) { check(p); continue; }
            U x=p>>k<<k;
            if(x!=last) {
                assert(x>=low);
                e.clear();
                e.emplace_back(x,s,k,a,b);
                last=x;
            }
            if(e[0].test(p-x)) check(p);
        }
    }
};
int main() {
    std::vector<Pair> pairs;
    int a,b,N,top=0;
    while(std::cin>>a>>b>>N) {
        assert(a>b && b>=7 && a<=119 && N==(a>=61 ? 1891 : 29*a));
        pairs.emplace_back(a,b,N);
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
    for(int s=2;s<top;++s) {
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

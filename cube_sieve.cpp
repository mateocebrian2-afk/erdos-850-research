// Small center and endpoint cases of BOTH_ENDPOINTS.md.
// Build with g++ -O3 -std=c++17 -fopenmp cube_sieve.cpp -lgmpxx -lgmp -o cube_sieve
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>
using u64=unsigned long;
using u128=__uint128_t;
using i128=__int128_t;
static_assert(sizeof(u64)==8);
struct Prime {u64 p,inv,lim;};
std::vector<Prime> primes;
void make_primes(u64 hi){
    int L=1; while(u128(L)*L*L<hi) ++L;
    std::vector<bool> marked(L+1);
    for(u64 p=2;p<=u64(L);++p) if(!marked[p]){
        for(u64 i=p*p;i<=u64(L);i+=p) marked[i]=true;
        u64 inv=1;
        if(p>2) for(int i=0;i<6;i++) inv*=2-p*inv;
        primes.push_back({p,inv,~0UL/p});
    }
}
u64 root(u128 n){
    u64 r=std::sqrt(double(n));
    while(u128(r)*r>n) --r;
    while(u128(r+1)*(r+1)<=n) ++r;
    return r;
}
// If canonical=true, discard n having a nontrivial fifth power divisor.
// Otherwise return the smallest m with n^2 | m^5. Once remaining factors
// are greater than the cube root, only a square needs special handling.
u64 forced(u64 n,bool canonical){
    u64 m=1;
    for(const auto &[p,inv,lim]:primes){
        if(p*p*p>n) break;
        // For odd p, p|n iff (n * p^{-1} mod 2^64) <= floor((2^64-1)/p).
        if(p==2 ? (n&1) : n*inv>lim) continue;
        int e=0;
        do{n/=p;++e;}while(n%p==0);
        if(canonical && e>=5) return 0;
        for(int i=0;i<(2*e+4)/5;i++) m*=p;
    }
    u64 r=root(n);
    return m*(r*r==n?r:n);
}
u64 invmod(u64 a,u64 b){
    i128 u=1,v=0;
    u64 m=b;
    while(b){
        u64 q=a/b;
        u64 r=a%b; a=b; b=r;
        i128 w=u-q*v;u=v;v=w;
    }
    assert(a==1);
    return u<0 ? u+m : u;
}
u128 fifth(u64 x){return u128(x)*x*x*x*x;}
u64 limit(u64 k,int e,u64 hi){
    u128 v=1;
    for(int i=0;i<e;i++){
        v*=k;
        if(v>=hi)return hi;
    }
    return v;
}
struct Count {
    u64 raw=0, canonical=0, unique=0, tests=0, max_tests=0, divided=0, found=0;
    void add(const Count &c){
        raw+=c.raw; canonical+=c.canonical; unique+=c.unique;
        tests+=c.tests; divided+=c.divided;found+=c.found;
        max_tests=std::max(max_tests,c.max_tests);
    }
};
mpz_class big(u128 n){return (mpz_class(u64(n>>64))<<64)+u64(n);}
bool match(u64 x,mpz_class y){
    // x^2|y^5 and every prime of y divides x.
    mpz_class z=mpz_class(x)*x;
    mpz_class a=y%z;
    if(a*a*a*a*a%z!=0)return false;
    while(y!=1){
        u64 g=std::gcd(x,mpz_fdiv_ui(y.get_mpz_t(),x));
        if(g==1)return false;
        y/=g;
    }
    return true;
}
void check(u64 x,int s,u128 m,Count &c){
    c.canonical++;
    const u128 X=u128(x)*x;
    // m divides (y-x)/gcd(x,y), and F=x^3/y satisfies F=x^2 (mod m).
    // For b=y/gcd(x,y), a=x/gcd(x,y): b>m, b|gcd(x,y)^2.
    // Thus F=a*x^2/b < (floor(x/sqrt(m))+1)*(floor(x^2/m)+1).
    if(m>=X)return;
    u128 H=std::min(X,(X/m+1)*(root(X/m)+1));
    u128 F=X%m;
    if(!F) F=m;
    if(s==0 && F==1)F+=m; // M=N^3 excluded in the note.
    if(F>=H) return;
    // The fall bound at x gives forced(x,false)|gcd(x,y), so a<=x/forced(x,false).
    H=std::min(H,(X/m+1)*(x/forced(x,false)));
    if(F>=H) return;
    u64 n=(H-1-F)/m+1;
    c.max_tests=std::max(c.max_tests,n);
    if(n==1)c.unique++;
    for(;F<H;F+=m){
        c.tests++;
        // Test F|x^3 without cubing x in 128 bits.
        u128 v=F;
        for(int j=0;j<3 && v>1;j++)v/=std::gcd(x,u64(v%x));
        if(v!=1) continue;
        c.divided++;
        mpz_class y=big(X)*x/big(F);
        int h = s ? s : -1;
        int j = s ? 2*s : 1;
        if(y>x && match(x,y) && match(x+h,y+h) && match(x+j,y+j)){
            #pragma omp critical
            std::cout<<"MATCH x="<<x<<" y="<<y<<" step="<<s<<std::endl;
            c.found++;
        }
    }
}
void run(int lo,int hi,int e){
    u64 low=1UL<<lo,high=1UL<<hi;
    primes.clear();
    int L=1;
    if(e)while(fifth(L+1)<=high+1)++L;
    make_primes(high+1);
    for(int s : {1,-1}){
        Count total;
        #pragma omp parallel
        {
            Count c;
            #pragma omp for schedule(dynamic,4)
            for(int j=1;j<=L*L;j++){
                u64 k=(j-1)/L+1,l=(j-1)%L+1;
                if(std::gcd(k,l)!=1)continue;
                u64 end=e?limit(k*l,e,high):high;
                if(end<=low)continue;
                u64 a=fifth(k),b=fifth(l);
                u128 step=u128(a)*b;
                // x+s = a*z, a*z == -s (mod b).
                u64 z=b==1?0:invmod(a,b);
                if(s==1 && z)z=b-z;
                u128 x=(u128(a)*z+step-s)%step;
                if(x<low)x+=((low-x+step-1)/step)*step;
                for(;x<end;x+=step){
                    u64 w=x;
                    if(w+s<3)continue;
                    c.raw++;
                    u64 m0=forced((w+s)/a,e!=0);
                    if(!m0)continue;
                    u64 m1=forced((w+2*s)/b,e!=0);
                    if(!m1)continue;
                    u128 m=u128(k*k*m0)*(l*l*m1);
                    m/=std::gcd(w,u64(m%w));
                    check(w,s,m,c);
                }
            }
            #pragma omp critical
            total.add(c);
        }
        printf("lo=%d hi=%d e=%d step=%+d CRT=%lu canonical=%lu unique=%lu tests=%lu max=%lu divided=%lu survivors=%lu\n",
            lo,hi,e,s,total.raw,total.canonical,total.unique,total.tests,total.max_tests,total.divided,total.found);
        fflush(stdout);
        if(total.found)std::exit(2);
    }
}
// f(n) = product of p^ceil(2r/5) over p^r exactly dividing n.
// Start with n, remove a p at each increase of floor(3r/5).
// If y^3 | x^10 but y does not divide x^3 then x contains
// a nontrivial cube. Gap bound using all three forced divisors.
void short_caps(const std::vector<uint32_t>& f,u64 hi){
    // Accumulate floor(r/3) by multiplying once for every divisor p^(3j).
    std::vector<uint16_t> C(hi+2,1);
    for(u64 p=2;p*p*p<=hi+1;p++){
        bool prime=true;
        for(u64 t=2;t*t<=p;t++) if(p%t==0){prime=false;break;}
        if(!prime)continue;
        u64 b=p*p*p;
        for(u64 q=b;q<=hi+1;q*=b)
            for(u64 j=q;j<=hi+1;j+=q)C[j]*=p;
    }
    u64 scanned=0,tries=0,divided=0,found=0;
    #pragma omp parallel for reduction(+:scanned,tries,divided,found) schedule(dynamic,32768)
    for(u64 N=3;N<=hi;N++){
        for(int s: {1,-1}){
            u64 x=N-s;
            if(C[x]==1)continue;
            ++scanned;
            u64 L=u64(f[N])*f[N+s];
            u64 m=L/std::gcd(L,x);
            u128 gap=u128(L/std::gcd(L,u64(f[x])))*f[x];
            u128 S=u128(x)*x*C[x], T=S*x;
            u128 F=S%m;
            if(!F)F=m;
            for(;F<=T/(x+gap);F+=m){
                ++tries;
                if(T%F)continue;
                ++divided;
                mpz_class y=big(T/F);
                if(match(x,y) && match(x+s,y+s) && match(x+2*s,y+2*s))++found;
            }
        }
    }
    printf("ten thirds N=3..%lu cube-bearing endpoints=%lu tests=%lu divided=%lu survivors=%lu\n",
       hi,scanned,tries,divided,found);
    if(found)std::exit(2);
}
void centers(){
    constexpr u64 hi=1UL<<27;
    make_primes(hi+1);
    std::vector<uint32_t> f(hi+2);
    std::iota(f.begin(),f.end(),0U);
    for(u64 p=2;p*p<=hi+1;p++){
        bool prime=true;
        for(u64 t=2;t*t<=p;t++) if(p%t==0){prime=false;break;}
        if(!prime)continue;
        int r=1;
        for(u64 q=p;q<=hi+1;q*=p,++r){
            if(3*r/5==3*(r-1)/5)continue;
            for(u64 j=q;j<=hi+1;j+=q)f[j]/=p;
        }
    }
    short_caps(f,hi);
    Count total;
    #pragma omp parallel
    {
        Count c;
        #pragma omp for schedule(dynamic,32768)
        for(u64 x=3;x<=hi;x++){
            // The common factor of the two forced divisors is exactly 2
            // for odd x, and 1 for even x.
            u64 m=u64(f[x-1])*f[x+1]/(1+(x&1));
            check(x,0,m,c);
        }
        #pragma omp critical
        total.add(c);
    }
    printf("centers=3..%lu candidates=%lu tests=%lu max=%lu divided=%lu survivors=%lu\n",
       hi,total.canonical,total.tests,total.max_tests,total.divided,total.found);
    if(total.found)std::exit(2);
}
int main(){
    centers();
    run(1,22,0);
    run(22,26,12);
    run(26,34,8);
    run(34,56,6);
}

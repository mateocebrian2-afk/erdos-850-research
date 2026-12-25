// Direct discriminant test for the bounded search in ODD_DESCENT.md.
// Compile with g++ -O3 -std=c++17 odd_descent.cpp -lgmpxx -lgmp
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <gmpxx.h>
using u64=uint64_t;
constexpr unsigned B=1u<<25;
constexpr unsigned mods[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
constexpr unsigned nr=sizeof(mods)/sizeof(*mods);
bool square[100][100];
u64 groups=0, tests=0, full=0, hits=0, pairs=0;

u64 cap(unsigned d,const mpz_class& M){
    u64 top=3;
    if(d>=(1u<<24))return top;
    for(unsigned k=0;k<=8;k++){
        u64 R=64ull<<(4*k);
        if(d>R)continue;
        mpz_class root;
        if(k){
            mpz_root(root.get_mpz_t(),M.get_mpz_t(),k);
            root=16*root/d;
            mpz_sqrt(root.get_mpz_t(),root.get_mpz_t());
        }
        // Compute 4D floor(R/D)^2 in arbitrary precision.
        mpz_class r=R/d;
        r=4*r*r*d;
        if(!k || r<root)root=r;
        assert(root.fits_ulong_p());
        u64 n=root.get_ui();
        if(d<65536 || (__uint128_t)d*d<=(__uint128_t)R*(4+(k+1)*n))top=std::max(top,n);
    }
    return top;
}

void run(unsigned p,unsigned d,const mpz_class& M){
    ++groups;
    mpz_class Q=d*M, C=16*M*Q;
    u64 end=cap(d,M);
    assert(end<(1u<<30));
    unsigned a[nr],b[nr],ready=0;
    for(u64 N=1;N<=end;N+=2){
        if(N%p==0)continue;
        for(int c:{-1,1}){
            ++tests;
            bool need=true;
            for(unsigned j=0;j<nr;j++){
                unsigned r=mods[j];
                if(ready==j){
                    unsigned t=mpz_fdiv_ui(Q.get_mpz_t(),r);
                    a[j]=t*t%r;
                    b[j]=mpz_fdiv_ui(C.get_mpz_t(),r);
                    ++ready;
                }
                unsigned n=N%r;
                if(!square[r][(a[j]*n*n+b[j]+8*(c==1?n:r-n))%r]){
                    need=false;
                    break;
                }
            }
            if(!need)continue;
            ++full;
            mpz_class g=Q*N, disc=g*g+C+c*long(8*N);
            if(!mpz_perfect_square_p(disc.get_mpz_t()))continue;
            mpz_class u=sqrt(disc);
            if(u<=g)continue;
            ++hits;
            for(int e:{-1,1}){
                mpz_class m=(u-e*c*g)/2;
                if(mpz_even_p(m.get_mpz_t()) || m%p==0)continue;
                mpz_class X=m*Q, A=X-2*e, Y=X*M*Q*Q*Q, H=Y-2*e;
                if(H%A!=0)continue;
                gmp_printf("pair p=%u D=%u M=%Zd N=%lu c=%d e=%d X=%Zd A=%Zd\n",p,d,M.get_mpz_t(),N,c,e,X.get_mpz_t(),A.get_mpz_t());
                while(H>1){
                    mpz_class f=gcd(H,A);
                    if(f==1)break;
                    H/=f;
                }
                if(H==1)++pairs;
            }
        }
    }
}

int main(){
    static_assert(sizeof(unsigned long)>=8);
    for(auto r:mods)for(unsigned j=0;j<r;j++)square[r][j*j%r]=true;
    std::vector<bool> composite(B+1);
    for(unsigned p=3;p<=B;p+=2){
        if(composite[p])continue;
        for(u64 i=u64(p)*p;i<=B;i+=2*p)composite[i]=true;
        unsigned s=0;
        for(u64 d=p;d<=B;d*=p){
            ++s;
            if(d%8!=1)continue;
            mpz_class M=1;
            for(unsigned b=1;b<=9*s;b++){
                M*=p;
                run(p,d,M);
            }
        }
    }
    printf("parameters %lu signed tests %lu exact square tests %lu positive roots %lu two supports %lu\n",groups,tests,full,hits,pairs);
    return pairs!=0;
}

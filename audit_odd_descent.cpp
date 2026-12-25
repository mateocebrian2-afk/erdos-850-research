// Independent bounded check. GNU C++17 with GMP.
#include <gmpxx.h>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>

using U=uint64_t;
const unsigned limit=1u<<25;
constexpr unsigned mod[]={13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101};
constexpr unsigned nm=sizeof(mod)/sizeof(*mod);
bool possible[102][102][102];
U groups=0, tests=0, exact=0, roots=0;


void run(U p,U d,const mpz_class& M){
    ++groups;
    U top=3;
    // Relax the upper bound by retaining the first failing power of two.
    // Test the lower constraint D^2 <= ... only at this larger bound.
    if(d<(1u<<24)){
        for(unsigned k=0;k<=8;k++){
            const U f=64ull<<(4*k);
            if(f<d) continue;
            mpz_class cap=4*mpz_class(d)*(f/d)*(f/d);
            U z=1;
            for(;mpz_class(z)<=cap;z*=2){
                mpz_class lhs=1;
                for(unsigned j=0;j<k;j++)lhs*=mpz_class(d)*z*z+4;
                if(lhs>=(M<<(4*k)))break;
            }
            if(d<65536 || mpz_class(d)*d<=mpz_class(f)*(4+(k+1)*z))top=std::max(top,z);
        }
    }
    const mpz_class Q=M*d, prod=4*M*Q;
    unsigned q[nm],b[nm],ready=0;
    for(U N=1;N<=top;N+=2){
        if(N%p==0)continue;
        for(int c:{1,-1}){
            tests++;
            bool ok=true;
            for(unsigned j=0;j<nm;j++){
                unsigned r=mod[j];
                if(j==ready){
                    q[j]=mpz_fdiv_ui(Q.get_mpz_t(),r);
                    b[j]=mpz_fdiv_ui(prod.get_mpz_t(),r);
                    ready++;
                }
                unsigned u=N%r;
                if(!possible[r][q[j]*u%r][(b[j]+2*(c==1?u:r-u))%r]){
                    ok=false;
                    break;
                }
            }
            if(!ok)continue;
            exact++;
            const mpz_class g=N*Q, val=prod+2*c*int64_t(N);
            mpz_class lo=1, hi=val/g;
            while(lo<=hi){
                mpz_class L=(lo+hi)/2, z=L*(L+g);
                if(z==val){
                    std::printf("root D=%lu N=%lu sign=%d\n",d,N,c);
                    roots++;
                    break;
                }
                if(z<val)lo=L+1;
                else hi=L-1;
            }
        }
    }
}
int main(){
    for(auto r:mod) for(unsigned g=0;g<r;g++)
        for(unsigned x=0;x<r;x++)possible[r][g][x*(x+g)%r]=true;
    // Smallest prime factors on odd values, in increasing D order.
    std::vector<uint16_t> factor(limit/2,0);
    for(U i=3;i*i<limit;i+=2)
        if(!factor[i/2])
            for(U j=i*i;j<limit;j+=2*i)
                if(!factor[j/2])factor[j/2]=i;
    for(U d=9;d<limit;d+=8){
        U p=factor[d/2]?factor[d/2]:d, z=d;
        while(z%p==0)z/=p;
        if(z!=1)continue;
        mpz_class M=1;
        for(int j=0;j<9;j++)M*=d;
        while(M>1){run(p,d,M); M/=p;}
    }
    printf("parameters %lu signed tests %lu binary searches %lu positive roots %lu\n",groups,tests,exact,roots);
    return roots!=0;
}

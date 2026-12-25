// Small D in the boundary case. Compile with -O3 -std=c++17 -lgmpxx -lgmp.
#include <cstdio>
#include <cassert>
#include <gmpxx.h>
#include <vector>

int main(){
    const unsigned lim=16384;
    std::vector<unsigned> base(lim+1,0);
    for(unsigned u=2;u<=lim;u++){
        if(base[u])continue;
        // A composite that isn't a power of one prime is never a base.
        bool prime=true;
        for(unsigned j=2;j*j<=u;j++) if(u%j==0){prime=false;break;}
        if(prime) for(unsigned v=u;v<=lim;v*=u)base[v]=u;
    }
    const unsigned mods[]={64,9,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59};
    bool square[65][65]={};
    for(auto r:mods) for(unsigned i=0;i<r;++i)square[r][i*i%r]=true;
    long powers=0, roots=0, pairs=0;
    for(unsigned d=2;d<=lim;d++){
        if(!base[d])continue;
        ++powers;
        mpz_class M=mpz_class(d)*d*d, Q=M*d;
        for(unsigned h:{1u,2u}){
            mpz_class cap=8*M*Q/(Q-2);
            if(d>32){cap=192*d*d; mpz_sqrt(cap.get_mpz_t(),cap.get_mpz_t());}
            unsigned a[65],b[65];
            for(auto r:mods){
                unsigned q=mpz_fdiv_ui(Q.get_mpz_t(),r);
                a[r]=q*q%r;
                b[r]=4*h*h*h*h*q*mpz_fdiv_ui(M.get_mpz_t(),r)%r;
            }
            // h^2 times the discriminant avoids division by h.
            for(unsigned n=1;n<=cap.get_ui();n++){
                if(n%base[d]==0 || (h==2 && (d&n&1)))continue;
                for(int sign:{-1,1}){
                    bool keep=true;
                    for(auto r:mods){
                        unsigned z=n%r;
                        if(!square[r][(z*z*a[r]+b[r]+4*h*h*(sign==1?z:r-z))%r]){
                            keep=false;break;
                        }
                    }
                    if(!keep)continue;
                    mpz_class g=Q*n/h;
                    mpz_class disc=g*g+4*(h*h*M*Q+sign*long(n));
                    if(!mpz_perfect_square_p(disc.get_mpz_t()))continue;
                    mpz_class u=sqrt(disc);
                    if(u<=g)continue;
                    ++roots;
                    for(int e:{-1,1}){
                        mpz_class m=(u-e*sign*g)/2;
                        if(m%base[d]==0)continue;
                        mpz_class xi=m*Q-e*long(h),yi=m*M*Q*Q*Q*Q-e*long(h);
                        if(yi%xi!=0)continue;
                        while(yi>1){
                            mpz_class f=gcd(xi,yi);
                            if(f==1)break;
                            yi/=f;
                        }
                        if(yi==1)++pairs;
                    }
                }
            }
        }
    }
    printf("small prime powers, positive roots, two supports: %ld %ld %ld\n",powers,roots,pairs);
    return pairs!=0;
}

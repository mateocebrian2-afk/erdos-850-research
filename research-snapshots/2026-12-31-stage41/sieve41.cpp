// Independent exact GMP verifier for intervals in the inverse-root sieve.
// Build: g++ -O3 -std=c++17 sieve41.cpp -lgmpxx -lgmp -o sieve41
// Run: ./sieve41 24  (or a larger exponent if resources permit).
#include <gmpxx.h>
#include <iostream>
#include <algorithm>
#include <cstdlib>
#include <stdexcept>
using Z=mpz_class;
Z low(const Z& x, unsigned long v) { Z y; mpz_fdiv_r_2exp(y.get_mpz_t(),x.get_mpz_t(),v); return y; }
Z mulmod(const Z& a,const Z& b,unsigned long v) { return low(a*b,v); }
Z powmod(Z x,unsigned m,unsigned long v) {
    Z y=1;
    while(m>0) { if(m&1) y=mulmod(y,x,v); m>>=1; if(m) x=mulmod(x,x,v); }
    return y;
}
int main(int argc,char**argv) {
    unsigned maxk=argc>1?std::atoi(argv[1]):24;
    if(maxk<16 || maxk>29) return 2;
    for(unsigned m:{5,7}) {
        unsigned a=m==5?12:16,b=m==5?55:105,factor=m==5?4:6;
        Z roots[7]; for(unsigned r=1;r<m;++r) roots[r]=1;
        unsigned long last=0;
        for(unsigned k=1;k<=maxk;++k) {
            unsigned long v=1UL<<k;
            Z M=1; M<<=v;
            unsigned j=0;
            while((j*mpz_fdiv_ui(M.get_mpz_t(),m)+1)%m) ++j;
            Z inv=(j*M+1)/m;
            unsigned long minbits=v;
            for(unsigned r=1;r<m;++r) {
                unsigned ar=1; for(unsigned i=0;i<r;++i) ar*=3;
                Z f=low(ar*powmod(roots[r],m,v)-1,v);
                roots[r]=mulmod(roots[r],1-low(f*inv,v),v);
                // Independently verify the root equation, not just the iteration.
                if(low(ar*powmod(roots[r],m,v),v)!=1 || mpz_even_p(roots[r].get_mpz_t()) || roots[r]>=M)
                    throw std::runtime_error("invalid root");
                minbits=std::min(minbits,mpz_sizeinbase(roots[r].get_mpz_t(),2));
            }
            if(k>=16) {
                unsigned long h=v-64,U=factor*v;
                if(minbits<=h || a*U>=b*h || (last && last+1<v))
                    throw std::runtime_error("invalid endpoint");
                last=U;
                std::cout<<"m="<<m<<" k="<<k<<" v="<<v<<" minbitlen="<<minbits<<" excluded=["<<v<<","<<U<<"]"<<std::endl;
            }
        }
        std::cout<<"VERIFIED m="<<m<<" all 1<=r<"<<m<<" and 65536<=c<="<<last<<std::endl;
    }
}

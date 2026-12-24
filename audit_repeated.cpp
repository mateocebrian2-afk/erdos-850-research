// Second implementation at W=650. Use y=(epsilon*m-1)/2.
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <algorithm>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Z=mpz_class;
Z red(const Z &x,const Z &q) {
    Z y;
    mpz_mod(y.get_mpz_t(),x.get_mpz_t(),q.get_mpz_t());
    return y;
}
Z expmod(const Z &x,unsigned long e,const Z &q) {
    Z y;
    mpz_powm_ui(y.get_mpz_t(),x.get_mpz_t(),e,q.get_mpz_t());
    return y;
}
Z unit(const Z &x) {
    for(int k=1;k<5;k++) if(red(x*k,5)==1) return k;
    abort();
}
int main() {
    unsigned long w,h,i,j,a,b,cap;
    while(cin>>w>>h>>i>>j>>a>>b>>cap) {
        const auto beta=b*i, J=w-2*beta, R=h*j;
        assert(w==650 && w==h*i*j+a*j+3*beta && R%4==2 && (R*beta)%25);
        const unsigned long pc=R%5 ? 1:5, pg=beta%5 ? 1:5, pd=25/pg;
        const auto norm=25*pd, R0=R/pc;
        Z u=red((w/25)*unit(beta/pg),5), B=2;
        Z inv=unit(w/25+2*((J+beta)/pg)*u), div=unit(R0), prev=5;
        unsigned long n=1, goal=16+(cap+3)/4;
        int count=0;
        while(n<goal) {
            n=min(2*n,goal);
            Z q;
            mpz_ui_pow_ui(q.get_mpz_t(),5,n);
            Z big=norm*q, x=1+pd*u, y=1+2*pd*u;
            Z F=red(expmod(x,J,big)*expmod(y,beta,big)-1,big);
            assert(F%(norm*prev)==0);
            Z step=red(red(x*y,q)*inv,q);
            u=red(u-(F/norm)*step,q);
            x=1+pd*u;
            y=1+2*pd*u;
            Z modB=pc*q, xy=red(x*y,modB);
            Z G=red(expmod(B,R,modB)+xy,modB);
            assert(G%(pc*prev)==0);
            B=red(B+(G/pc)*red(B*div,q),q);
            if(n<goal) {
                inv=red(inv*red(2-inv*(w/25+2*((J+beta)/pg)*u),q),q);
                div=red(div*red(2-div*R0*xy,q),q);
            } else {
                assert(red(expmod(x,J,big)*expmod(y,beta,big),big)==1);
                assert(red(expmod(B,R,modB)+xy,modB)==0);
            }
            if(n>=64) {
                assert(B%5==2 && B*152587890625UL>=q && (q-B)*152587890625UL>=q);
                ++count;
            }
            prev=q;
        }
        cout<<w<<" "<<h<<" "<<i<<" "<<j<<" "<<a<<" "<<b<<" "<<cap
            <<" "<<goal<<" "<<count<<" "<<B%1000000007UL<<endl;
    }
    assert(cin.eof());
}

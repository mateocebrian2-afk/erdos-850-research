// Lift z/5^d and B for the forced prime 5, h = 2 mod 4.
// Input fields and exponent products must fit unsigned long (64 bits).
#include <gmpxx.h>
#include <cassert>
#include <algorithm>
#include <iostream>
#ifdef NDEBUG
#error Enable assertions
#endif
using Z=mpz_class;
using namespace std;
Z power(const Z& base, unsigned long a, const Z& q) {
    Z t;
    mpz_powm_ui(t.get_mpz_t(),base.get_mpz_t(),a,q.get_mpz_t());
    return t;
}
Z mod(const Z& x,const Z& q) {
    Z t;
    mpz_mod(t.get_mpz_t(),x.get_mpz_t(),q.get_mpz_t());
    return t;
}
Z inv(const Z& x,const Z& q) {
    Z t;
    if(!mpz_invert(t.get_mpz_t(),x.get_mpz_t(),q.get_mpz_t())) abort();
    return t;
}
unsigned long part(unsigned long n) {
    assert(n);
    unsigned long orig=n;
    while(n%5==0) n/=5;
    return orig/n;
}
int main() {
    unsigned long W,h,i,j,a,b,H;
    while(cin>>W>>h>>i>>j>>a>>b>>H) {
        const unsigned long R=h*j, beta=b*i;
        assert(W==h*i*j+a*j+3*beta && W%5==0 && (i*j)%5 && R%4==2);
        const auto ps=part(W), pg=part(beta), pc=part(R), pd=ps/pg;
        assert(pd>pc);
        Z norm=Z(pd)*ps;
        unsigned long end=(H+3)/4+16, last=1;
        Z u=mod(-Z(W/ps)*inv(beta/pg,5),5), B=2;
        Z der=inv(-Z(W/ps),5), derB=inv((R/pc)*power(B,R-1,5),5), q=5;
        int checks=0;
        while(last<end) {
            unsigned long N=min(2*last,end);
            Z old=q;
            if(N==2*last) q*=q;
            else mpz_ui_pow_ui(q.get_mpz_t(),5,N);
            Z big=norm*q, x=1+pd*u, y=1-pd*u;
            Z X=power(x,W-beta-1,big),Y=power(y,beta-1,big);
            Z F=mod(x*X-y*Y,big), G=mod((W-beta)*X+beta*Y,big);
            assert(F%(norm*old)==0 && G%ps==0);
            der=mod(der*(2-der*(G/ps)),old);
            u=mod(u-(F/norm)*der,q);
            x=1+pd*u; y=1-pd*u;
            Z modB=pc*q;
            Z t=mod(power(B,R-1,modB)*mod(x*x,modB),modB);
            Z G2=mod(B*t+y,modB);
            assert(G2%(pc*old)==0);
            derB=mod(derB*(2-derB*(R/pc)*t),old);
            B=mod(B-(G2/pc)*derB,q);
            if(N>=64) {
                assert(B%5==2 && B*152587890625UL>=q && (q-B)*152587890625UL>=q);
                ++checks;
            }
            if(N==end) {
                assert(power(x,W-beta,big)==power(y,beta,big));
                assert(mod(power(B,R,modB)*mod(x*x,modB)+y,modB)==0);
            }
            last=N;
        }
        cout<<W<<" "<<h<<" "<<i<<" "<<j<<" "<<a<<" "<<b<<" "<<H
            <<" "<<end<<" "<<checks<<" "<<B%1000000007UL<<endl;
    }
    assert(cin.eof());
}

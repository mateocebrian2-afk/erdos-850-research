// Lift z/p and B by the original quotient equation. Require assertions.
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
int main() {
    unsigned long W,h,i,j,a,b,H;
    while(cin>>W>>h>>i>>j>>a>>b>>H) {
        const unsigned long R=h*j, beta=b*i, p=W==442?17:5, f=p==5?4:8;
        assert(W==h*i*j+a*j+3*beta && W%p==0 && W%(p*p) && beta%p && R%p && R%4==2);
        unsigned long end=(H+f-1)/f+16, last=1;
        Z u=mod(-Z(W/p)*inv(beta,p),p), B=p==5?2:4;
        Z der=inv(-Z(W/p),p), derB=inv(R*power(B,R-1,p),p), q=p, scale;
        mpz_ui_pow_ui(scale.get_mpz_t(),p,16);
        int checks=0;
        while(last<end) {
            unsigned long N=min(2*last,end);
            Z old=q;
            if(N==2*last) q*=q;
            else mpz_ui_pow_ui(q.get_mpz_t(),p,N);
            Z big=p*p*q, x=1+p*u, y=1-p*u;
            Z X=power(x,W-beta-1,big),Y=power(y,beta-1,big);
            Z F=mod(x*X-y*Y,big), G=mod((W-beta)*X+beta*Y,big);
            assert(F%(p*p*old)==0 && G%p==0);
            der=mod(der*(2-der*(G/p)),old);
            u=mod(u-(F/(p*p))*der,q);
            x=1+p*u; y=1-p*u;
            Z t=mod(power(B,R-1,q)*mod(x*x,q),q);
            Z G2=mod(B*t+y,q);
            assert(G2%old==0);
            derB=mod(derB*(2-derB*R*t),old);
            B=mod(B-G2*derB,q);
            if(N>=64) {
                assert(B%p==(p==5?2:4) && B*scale>=q && (q-B)*scale>=q);
                ++checks;
            }
            last=N;
        }
        cout<<W<<" "<<h<<" "<<i<<" "<<j<<" "<<a<<" "<<b<<" "<<H
            <<" "<<end<<" "<<checks<<" "<<B%1000000007UL<<endl;
    }
    assert(cin.eof());
}

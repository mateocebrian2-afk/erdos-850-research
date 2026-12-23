// Lift z/5 and B (one sign) at the common witness prime 5.
#include <gmpxx.h>
#include <cassert>
#include <algorithm>
#include <iostream>
#ifdef NDEBUG
#error Enable assertions
#endif
using Z=mpz_class;
using namespace std;
Z power(const Z &x, unsigned long a, const Z &n){
    Z y;
    mpz_powm_ui(y.get_mpz_t(),x.get_mpz_t(),a,n.get_mpz_t());
    return y;
}
Z five(unsigned long n){
    Z y;
    mpz_ui_pow_ui(y.get_mpz_t(),5,n);
    return y;
}
Z inverse(const Z &x, const Z &n){
    Z y;
    if (!mpz_invert(y.get_mpz_t(),x.get_mpz_t(),n.get_mpz_t())) abort();
    return y;
}
Z mod(const Z &x,const Z &n){
    Z y;
    mpz_mod(y.get_mpz_t(),x.get_mpz_t(),n.get_mpz_t());
    return y;
}
int main(){
    unsigned long W,h,i,j,a,b,H;
    while(cin>>W>>h>>i>>j>>a>>b>>H){
        unsigned long beta=b*i, R=h*j;
        assert((W==130 || W==170) && W==h*i*j+a*j+3*beta);
        assert(h%4==2 && R%4==2 && beta%5 && R%5);
        Z u=mod(-Z(W/5)*inverse(beta,5),5), B=2;
        unsigned long end=(H+3)/4+16, last=1;
        int checks=0;
        assert(end>=64);
        while(last<end){
            unsigned long N=min(2*last,end);
            Z q=five(N), big=25*q;
            Z z=5*u, x=1+z, y=1-z;
            Z X=power(x,W-beta-1,big),Y=power(y,beta-1,big);
            Z F=mod(x*X-y*Y,big), G=mod((W-beta)*X+beta*Y,big);
            assert(F%25==0 && G%5==0);
            u=mod(u-(F/25)*inverse(G/5,q),q);
            z=5*u;
            x=1+z;
            y=1-z;
            assert(power(x,W-beta,big)==power(y,beta,big));
            Z t=mod(power(B,R-1,q)*mod(x*x,q),q);
            B=mod(B-(B*t+y)*inverse(R*t,q),q);
            assert(B%5==2 && mod(power(B,R,q)*mod(x*x,q)+y,q)==0);
            if(N>=64){
                Z lower=five(N-16);
                assert(B>=lower && q-B>=lower);
                ++checks;
            }
            last=N;
        }
        cout<<W<<" "<<h<<" "<<i<<" "<<j<<" "<<a<<" "<<b<<" "<<H
            <<" "<<end<<" "<<checks<<" "<<B%1000000007UL<<endl;
    }
    assert(cin.eof());
}

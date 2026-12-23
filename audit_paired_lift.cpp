// Second coordinate y=(epsilon*m-1)/2. Carry reciprocal approximations.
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
Z inv5(const Z &x) {
    for(int k=1;k<=4;k++) if(red(x*k,5)==1) return k;
    abort();
}
int main() {
    unsigned long w,h,i,j,a,b,cap;
    while(cin>>w>>h>>i>>j>>a>>b>>cap) {
        const auto beta=b*i, J=w-2*beta, R=h*j;
        assert(w==h*i*j+a*j+3*beta && w%5==0 && w%25 && R%4==2);
        Z u=red((w/5)*inv5(beta),5), B=2;
        Z inv=inv5(w/5+2*(J+beta)*u), div=inv5(R), prev=5;
        unsigned long n=1, goal=16+(cap+3)/4;
        int count=0;
        while(n<goal) {
            n=min(2*n,goal);
            Z q;
            mpz_ui_pow_ui(q.get_mpz_t(),5,n);
            Z big=25*q, x=1+5*u, y=1+10*u;
            Z F=red(expmod(x,J,big)*expmod(y,beta,big)-1,big);
            assert(F%(25*prev)==0);
            Z step=red(red(x*y,q)*inv,q);
            u=red(u-(F/25)*step,q);
            x=1+5*u;
            y=1+10*u;
            Z xy=red(x*y,q);
            Z G=red(expmod(B,R,q)+xy,q);
            assert(G%prev==0);
            B=red(B+G*red(B*div,q),q);
            if(n<goal) {
                inv=red(inv*red(2-inv*(w/5+2*(J+beta)*u),q),q);
                div=red(div*red(2-div*R*xy,q),q);
            } else {
                assert(red(expmod(x,J,big)*expmod(y,beta,big),big)==1);
                assert(red(expmod(B,R,q)+xy,q)==0);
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

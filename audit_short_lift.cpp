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
Z unit(const Z &x, int p) {
    for(int k=1;k<p;k++) if(red(x*k,p)==1) return k;
    abort();
}
int main() {
    unsigned long w,h,i,j,a,b,cap;
    while(cin>>w>>h>>i>>j>>a>>b>>cap) {
        const unsigned long p=w==442 ? 17 : 5, factor=p==5 ? 4 : 8;
        const auto beta=b*i, J=w-2*beta, R=h*j;
        assert(w==h*i*j+a*j+3*beta && w%p==0 && w%(p*p) && R%4==2 && R%p && beta%p);
        Z u=red((w/p)*unit(beta,p),p), B=p==5 ? 2 : 4;
        Z inv=unit(w/p+2*(J+beta)*u,p), div=unit(R,p), prev=p;
        unsigned long n=1, goal=16+(cap+factor-1)/factor;
        Z scale; mpz_ui_pow_ui(scale.get_mpz_t(),p,16);
        int count=0;
        while(n<goal) {
            n=min(2*n,goal);
            Z q;
            mpz_ui_pow_ui(q.get_mpz_t(),p,n);
            Z big=p*p*q, x=1+p*u, y=1+2*p*u;
            Z F=red(expmod(x,J,big)*expmod(y,beta,big)-1,big);
            assert(F%(p*p*prev)==0);
            Z step=red(red(x*y,q)*inv,q);
            u=red(u-(F/(p*p))*step,q);
            x=1+p*u;
            y=1+2*p*u;
            Z xy=red(x*y,q);
            Z G=red(expmod(B,R,q)+xy,q);
            assert(G%prev==0);
            B=red(B+G*red(B*div,q),q);
            if(n<goal) {
                inv=red(inv*red(2-inv*(w/p+2*(J+beta)*u),q),q);
                div=red(div*red(2-div*R*xy,q),q);
            } else {
                assert(red(expmod(x,J,big)*expmod(y,beta,big),big)==1);
                assert(red(expmod(B,R,q)+xy,q)==0);
            }
            if(n>=64) {
                assert(B%p==(p==5 ? 2 : 4) && B*scale>=q && (q-B)*scale>=q);
                ++count;
            }
            prev=q;
        }
        cout<<w<<" "<<h<<" "<<i<<" "<<j<<" "<<a<<" "<<b<<" "<<cap
            <<" "<<goal<<" "<<count<<" "<<B%1000000007UL<<endl;
    }
    assert(cin.eof());
}

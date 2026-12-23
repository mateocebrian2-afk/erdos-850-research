#pragma once
#include <algorithm>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
using namespace std;

// The UNIT_GAP build is used for the gain row with b=1 only.
// In that run the bit lengths are largest. Use truncated products,
// descending d and one additional necessary divisibility before
// constructing the full integer.
#ifdef UNIT_GAP
void pow2mod(mpz_ptr y,mpz_srcptr x,unsigned long n,mpz_srcptr m){
    unsigned long k=mpz_sizeinbase(m,2)-1;
    mpz_set(y,x);
    for(int j=sizeof(unsigned long)*8-2-__builtin_clzl(n);j>=0;--j){
        mpz_mul(y,y,y);
        mpz_fdiv_r_2exp(y,y,k);
        if(n>>j&1){
            mpz_mul(y,y,x);
            mpz_fdiv_r_2exp(y,y,k);
        }
    }
    mpz_fdiv_r_2exp(y,y,k);
}
#endif

int log_up(long long v) {
    int i=0;
    while ((1LL<<i)<v) ++i;
    return i;
}

// At each evaluation compute the polynomial and x times its derivative.
void evaluate(mpz_class &f, mpz_class &df, const mpz_class &x,
              int d, int b, int s, int e, bool loss, int bits) {
    mpz_class m=mpz_class(1)<<bits, T,q,v;
#ifdef UNIT_GAP
    pow2mod(q.get_mpz_t(),x.get_mpz_t(),b,m.get_mpz_t());
#else
    mpz_powm_ui(q.get_mpz_t(),x.get_mpz_t(),b,m.get_mpz_t());
#endif
    m >>= s;
#ifdef UNIT_GAP
    pow2mod(T.get_mpz_t(),x.get_mpz_t(),d,m.get_mpz_t());
#else
    mpz_powm_ui(T.get_mpz_t(),x.get_mpz_t(),d,m.get_mpz_t());
#endif
    T <<= s;
    v = (2*T+3*e)*T;
    f = 1+q+(loss ? v : mpz_class(v*q));
    df = d*(4*T+3*e)*T;
    if (loss) df+=b*q;
    else df=(df+b*(1+v))*q;
}

mpz_class lift(int d, int b, int s, int e, bool loss, int bits) {
    mpz_class x=-1, f, df, inv, m;
    // Schedule steps so the new precision is at most twice the old.
    int chunk=bits;
    while ((chunk+1)/2>s) chunk=(chunk+1)/2;
    int start=s;
    while(start<bits) {
        int stop=min(bits,chunk);
        evaluate(f,df,x,d,b,s,e,loss,stop);
        m=mpz_class(1)<<(stop-start);
        if (!mpz_invert(inv.get_mpz_t(),df.get_mpz_t(),m.get_mpz_t()))
            throw logic_error("derivative");
        mpz_class high = ((f>>start)*inv*x)&(m-1);
        x=(x-(high<<start))&((m<<start)-1);
        start=stop;
        chunk=2*chunk;
    }
    evaluate(f,df,x,d,b,s,e,loss,bits);
    if (!mpz_odd_p(x.get_mpz_t()) || !mpz_divisible_2exp_p(f.get_mpz_t(),bits))
        throw logic_error("bad lift");
    return x;
}

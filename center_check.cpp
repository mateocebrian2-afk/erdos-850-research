// Exhaust the odd root of 1 - P^b + 2^(2s) P^n at sufficient precision.
// C++17, GNU MP. Each row is certified by checking the final congruence.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <stdexcept>
using namespace std;

int ceil_log2(long long b) {
    int l = 0;
    while ((1LL << l) < b) ++l;
    return l;
}

mpz_class root(int a, int b, int n, int bits) {
    mpz_class x = 1, m, c, e, f, df, inv;
    int target=bits;
    while ((target+1)/2>a) target=(target+1)/2;
    for (int l = a; l < bits; ) {
        l = min(target,bits); target*=2;
        m = mpz_class(1) << l;
        mpz_powm_ui(c.get_mpz_t(), x.get_mpz_t(), b, m.get_mpz_t());
        mpz_powm_ui(e.get_mpz_t(), x.get_mpz_t(), n, m.get_mpz_t());
        e <<= a;
        f = 1 - c + e;
        df = n*e - b*c; // x f'(x)
        if (!mpz_invert(inv.get_mpz_t(), df.get_mpz_t(), m.get_mpz_t()))
            throw logic_error("even derivative");
        x = (x*(1 - inv*f)) & (m-1);
    }
    mpz_powm_ui(c.get_mpz_t(), x.get_mpz_t(), b, m.get_mpz_t());
    mpz_powm_ui(e.get_mpz_t(), x.get_mpz_t(), n, m.get_mpz_t());
    f = 1 - c + (e << a);
    if (!mpz_odd_p(x.get_mpz_t()) || !mpz_divisible_2exp_p(f.get_mpz_t(), bits))
        throw logic_error("bad lift");
    return x;
}

int main() {
    long triples=0, below=0, direct=0, pairs=0;
    int max_s=0, max_bits=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:triples,below,direct,pairs) reduction(max:max_s,max_bits)
    for (int d=1259; d>=1; --d) {
        if(d%100==0) cerr<<"d "<<d<<endl;
        for (int b=1; 3*b<=2*d+1; b+=2) {
            ++pairs;
            int n=2*d+b, k=n/(2*b), gap=2*b*(k+1)-n;
            for (int a=6; a<4*k+2+ceil_log2(b) && a*(gap-1)<4*k+2; a+=2) {
                int j = min(n,(a-3)/ceil_log2(32LL*(2*d+b+1)*b*b));
                if (j>=3 && a+4*k+4<j*(a-2*ceil_log2(b))) continue;
                ++triples;
                int B=a+4*k+2;
                int bits=min(B+32,a*(n+1));
                if (bits<=B) throw logic_error("insufficient precision");
                max_bits=max(max_bits,bits);
                max_s=max(max_s,a/2);
                mpz_class p=root(a,b,n,bits);
                if (mpz_sizeinbase(p.get_mpz_t(),2)>size_t(B)) continue;
                ++below;
                if (p<=1) throw logic_error("root one");
                ++direct;
                mpz_class h, q;
                mpz_pow_ui(q.get_mpz_t(),p.get_mpz_t(),b);
                mpz_pow_ui(h.get_mpz_t(),p.get_mpz_t(),n);
                h = 1-q+(h<<a);
                if (mpz_popcount(h.get_mpz_t())==1) {
                    cerr<<"survivor "<<a/2<<" "<<d<<" "<<b<<" "<<p<<"\n";
                    throw logic_error("power of two");
                }
            }
        }
    }
    cout<<"pairs "<<pairs<<" triples "<<triples<<" max_s "<<max_s<<" max_bits "<<max_bits
        <<" below_bound "<<below<<" direct "<<direct<<" survivors 0\n";
}

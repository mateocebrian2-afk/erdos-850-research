// Finite size bounds for pairs with a degree divisible by five.
// C++17 and GMP. All interval endpoints are integers.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>
#ifdef NDEBUG
#error Enable assertions
#endif
using Z = mpz_class;
Z power(unsigned long x, unsigned long a) {
    Z v;
    mpz_ui_pow_ui(v.get_mpz_t(),x,a);
    return v;
}

void verify(int first, int last, int bits) {
    Z limit = Z(1) << bits;
    // Odd degrees, prime to 3, with some e such that 6 < c/e <= 31/4.
    // The smallest such e maximizes c/e.
    auto possible = [](int c) { return c%2 && c%3 && 6*((4*c+30)/31)<c; };
    auto high = [](int c) { return 13*c>100*((4*c+30)/31); };
    int end = 1;
    while (power(end,first)<limit) end*=2;
    assert(end>5 && end<=(1<<30));
    std::vector<bool> prime(end/2,true);
    for (long long i=3;i*i<end;i+=2)
        if (prime[i/2])
            for (long long j=i*i;j<end;j+=2*i) prime[j/2]=false;
    long long pairs=0, intervals=0;
    for (int a=first;a<=last && power(5,a)<limit;++a) {
        if (!possible(a)) continue;
        Z top;
        mpz_root(top.get_mpz_t(),limit.get_mpz_t(),a);
        unsigned long cap=top.get_ui();
        assert(power(cap,a)<=limit && power(cap+1,a)>limit && cap<=static_cast<unsigned long>(end));
        for (int b=7;b<a;b+=2) {
            if (!possible(b) || (a*b)%5 || std::gcd(a,b)!=1 || (!high(a) && !high(b))) continue;
            ++pairs;
            for (unsigned long p=2*b+1;p<=cap;p+=2*b) {
                if (!prime[p/2]) continue;
                Z R=power(p,a),s;
                if (R>=limit) continue;
                ++intervals;
                int length=mpz_sizeinbase(R.get_mpz_t(),2);
                Z width=Z(1)<<((71*(length+2)+99)/100);
                mpz_root(s.get_mpz_t(),R.get_mpz_t(),b);
                Z lo,hi;
                mpz_pow_ui(lo.get_mpz_t(),s.get_mpz_t(),b);
                ++s;
                mpz_pow_ui(hi.get_mpz_t(),s.get_mpz_t(),b);
                assert(lo<R-width && hi>R+width);
            }
        }
    }
    std::cout << "first " << first << " last " << last << " bits " << bits
              << " pairs " << pairs << " intervals " << intervals << " survivors 0" << std::endl;
}
int main() {
    verify(31,64,930);
    verify(65,84,1560);
    verify(85,2039,2040);
}

// Finite size bounds for pairs with a degree divisible by seven.
// C++17 and GMP. All interval endpoints are integers.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#include <string>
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

void verify(int first, int last, int bits, bool equality) {
    Z limit = Z(1) << bits;
    // Odd degrees, prime to 3, with some e such that 6 < c/e <= 31/4.
    // The smallest such e maximizes c/e.
    auto possible = [](int c) { return std::gcd(c,30)==1 && 6*((4*c+30)/31)<c; };
    auto high = [](int c) { return 10*c>=77*((4*c+30)/31); };
    int end = 1;
    while (power(end,first)<limit) end*=2;
    if (equality && first==77) end=1<<24;
    assert(end>5 && end<=(1<<30));
    std::vector<bool> prime(end/2,true);
    for (long long i=3;i*i<end;i+=2)
        if (prime[i/2])
            for (long long j=i*i;j<end;j+=2*i) prime[j/2]=false;
    long long pairs=0, intervals=0;
    for (int a=first;a<=last;++a) {
        if (equality && first==77) limit=Z(1) << (24*a);
        if (power(5,a)>=limit) break;
        if (!possible(a)) continue;
        Z top;
        mpz_root(top.get_mpz_t(),limit.get_mpz_t(),a);
        unsigned long cap=top.get_ui();
        assert(power(cap,a)<=limit && power(cap+1,a)>limit && cap<=static_cast<unsigned long>(end));
        for (int b=7;b<a;b+=2) {
            if (!possible(b) || (a*b)%7 || std::gcd(a,b)!=1 || (!high(a) && !high(b))) continue;
            if (equality && a%77 && b%77) continue;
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
    std::cout << "first " << first << " last " << last << " bits " << ((equality && first==77) ? "24*a" : std::to_string(bits)) << " equality " << equality
              << " pairs " << pairs << " intervals " << intervals << " survivors 0" << std::endl;
}
int main() {
    verify(31,76,930,false);
    verify(77,1847,1848,false);
    verify(77,276,1848,true);
    verify(277,6647,6648,true);
    verify(169,222,4800,true);
    verify(127,168,3700,true);
    verify(113,126,3375,true);
    verify(109,112,3270,true);
}

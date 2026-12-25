// Integer verification of the lower size range. C++17 and GMP.
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using Z = mpz_class;
Z power(unsigned long x, unsigned long a) {
    Z v;
    mpz_ui_pow_ui(v.get_mpz_t(),x,a);
    return v;
}

void verify(int low_num, int low_den, int num, int den, int bits) {
    Z limit = Z(1) << bits;
    int top = 0;
    while (power(5,top+1)<limit) ++top;
    std::vector<bool> attains(top+1,false);
    for (int c=7;c<=top;++c)
        for (int k=1;k<c;++k)
            if (low_num*k<low_den*c && den*c<=num*k && c%2==1) attains[c]=true;
    int low=7;
    while (low<=top && !attains[low]) ++low;
    assert(low<=top);
    int end=5;
    while (power(end,low)<limit) end*=2;
    std::vector<bool> prime(end,true);
    for (int i=2;i<=end/i;++i)
        if (prime[i]) for (int j=i*i;j<end;j+=i) prime[j]=false;
    long long powers=0, intervals=0;
    for (int a=low;a<=top;a+=2) {
        std::vector<int> possible;
        for (int b=7;b<a;b+=2)
            if ((attains[a] || attains[b]) && std::gcd(a,b)==1)
                possible.push_back(b);
        if (possible.empty()) continue;
        for (int p=5;p<end;p+=2) {
            if (!prime[p]) continue;
            Z R = power(p,a);
            if (R>=limit) break;
            ++powers;
            int bitsR=mpz_sizeinbase(R.get_mpz_t(),2);
            Z width=Z(1)<<((71*(bitsR+2)+99)/100);
            Z left=R-width, right=R+width;
            for (int b:possible) {
                int g=std::gcd(b,p-1);
                if (g<=2 || b/g*std::gcd(g,2)>6) continue;
                ++intervals;
                Z u;
                mpz_root(u.get_mpz_t(),R.get_mpz_t(),b);
                Z lower, upper;
                mpz_pow_ui(lower.get_mpz_t(),u.get_mpz_t(),b);
                ++u;
                mpz_pow_ui(upper.get_mpz_t(),u.get_mpz_t(),b);
                assert(lower<left && upper>right);
            }
        }
    }
    std::cout << num << "/" << den << " bits " << bits << " degrees "
              << low << ".." << top << " powers " << powers
              << " root intervals " << intervals << " survivors 0" << std::endl;
}
int main() {
    verify(23,3,215,28,5200);
    verify(215,28,192,25,6650);
}

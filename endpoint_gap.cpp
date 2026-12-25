// Verify the finite ranges of ENDPOINT_GAP.md. GNU C++17 with GMP.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <vector>

using Z = mpz_class;
const Z one = 1;
long long rows=0, intervals=0, tested=0, divisions=0;
Z power(const Z& t, unsigned degree) {
    Z result;
    mpz_pow_ui(result.get_mpz_t(),t.get_mpz_t(),degree);
    return result;
}
void row(const Z& R, const Z& Q) {
    ++rows;
    auto test = [&](const Z& U) {
        if(U==R) return;
        ++tested;
        if((2*(R-1)) % (U-R) == 0) {
            ++divisions;
            std::cout << "unresolved " << R << " " << Q << " " << U << "\n";
        }
    };
    // U=t^4 at zero excess, with t dividing X_i.
    Z z;
    mpz_root(z.get_mpz_t(),R.get_mpz_t(),4);
    for(Z t=z+6; t>=2 && t>=z-6; --t) test(power(t,4));
    Z divisor=Q-2;
    if(divisor<1) divisor=1;
    Z width=2*(R-1)/divisor, low=R-width, high=R+width;
    unsigned bits=mpz_sizeinbase(high.get_mpz_t(),2);
    for(unsigned b=17; b<bits; ++b) {
        ++intervals;
        Z t;
        mpz_root(t.get_mpz_t(),high.get_mpz_t(),b);
        for(; t>=2; --t) {
            Z U=power(t,b);
            if(U<low) break;
            test(U);
        }
    }
}
void report(const char* label) {
    std::cout << label << " rows " << rows << " degree intervals " << intervals
              << " candidate tests " << tested << " exact divisions " << divisions << "\n";
}
int main() {
    // All exponents on base 2, using the smallest possible valuation.
    for(int a=4; a<642; ++a) row(one<<a,one<<((15*a+63)/64));
    report("base 2");
    // Odd fourth powers at both positions, with larger root < 6.
    row(81,3);
    row(625,5);
    // Positive excess in an odd pair. Permit all degrees from 17 up.
    const int limit=1<<19;
    std::vector<bool> composite(limit,false);
    for(int p=3; p<limit; p+=2) {
        if(composite[p]) continue;
        for(int k=2*p; k<limit; k+=p) composite[k]=true;
        Z R=power(p,17);
        for(int a=17; R<(one<<322); ++a,R*=p)
            row(R,power(p,(15*a+63)/64));
    }
    report("cumulative");
    return divisions!=0;
}

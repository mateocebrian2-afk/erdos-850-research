// Finite part of SEVEN.md. Compile with C++17 and GMP.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <vector>
using Z = mpz_class;
const Z one = 1;

bool search(unsigned bits, unsigned min_degree, unsigned max_degree) {
    const Z limit = one << bits;
    long long rows=0, intervals=0, tested=0, hits=0;
    auto row = [&](unsigned p, unsigned a, const Z& r){
        ++rows;
        // Put the larger degree first for an odd pair. Otherwise put 2 first.
        Z low = r / 3, high = 3*r;
        for (unsigned b=1; b <= (p==2 ? bits-1 : a); ++b) {
            Z root;
            mpz_root(root.get_mpz_t(),r.get_mpz_t(),b);
            if (root == 1 && b >= 4) break; // 3^b > 3*2^b > 3*r
            ++intervals;
            for (Z q=root+6; q>=3 && q>=root-6; --q) {
                if (q==p || mpz_even_p(q.get_mpz_t())) continue;
                Z u;
                mpz_pow_ui(u.get_mpz_t(),q.get_mpz_t(),b);
                if (u<=low || u>=high || u>=limit) continue;
                Z gap=abs(r-u);
                if (gap<2) continue;
                ++tested;
                // Twice a valid distance-one entry still contains its base.
                if (2*(u-1) % (gap*p) != 0) continue;
                if (2*(r-1) % (gap*q) != 0) continue;
                std::cout << "unresolved " << p << " " << a << " " << q << " " << b << "\n";
                ++hits;
            }
        }
    };
    if (min_degree==0) {
        for (unsigned a=1; a<bits; ++a) row(2,a,one<<a);
    } else {
        const unsigned end=1u<<((bits+min_degree-1)/min_degree);
        std::vector<bool> composite(end,false);
        for (unsigned p=3; p<end; p+=2) {
            if (composite[p]) continue;
            if (p<=end/p)
                for (unsigned j=p*p; j<end; j+=2*p) composite[j]=true;
            Z r;
            mpz_ui_pow_ui(r.get_mpz_t(),p,min_degree);
            for (unsigned a=min_degree; a<=max_degree && r<limit; ++a,r*=p)
                row(p,a,r);
        }
    }
    std::cout << "bits " << bits << " rows " << rows << " intervals " << intervals
              << " tests " << tested << " survivors " << hits << std::endl;
    return hits!=0;
}
int main() {
    bool fail=search(36,2,3);
    fail |= search(60,4,5);
    fail |= search(133,6,12);
    fail |= search(273,13,272);
    fail |= search(650,0,649);
    return fail;
}

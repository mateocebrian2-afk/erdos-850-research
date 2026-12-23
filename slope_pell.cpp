// Adapted from Luis Cebrian's pell_scan.cpp (47dcaa28). Split M across workers.
// g++ -O3 -std=c++17 slope_pell.cpp -lgmpxx -lgmp -o slope_pell
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <gmpxx.h>
using namespace std;

int main(int argc, char **argv) {
    if (argc != 4) return 1;
    const long L=stol(argv[1]), id=stol(argv[2]), count=stol(argv[3]);
    if (count < 1 || id < 0 || id >= count || count > 64) return 1;
    if (L < 2 || L > 100000000 || sizeof(long) < 8) return 1;
    // Bit 0 allows norm -1, bit 1 allows norm 2.
    vector<unsigned char> flags(2*L+1, 3);
    vector<bool> seen(2*L+1);
    for (long p=2; p<=2*L; ++p) {
        if (seen[p]) continue;
        int ok = (p%4==1 ? 1 : 0) | (p%8==1 || p%8==7 ? 2 : 0);
        if (p==2) ok=3;
        for (long k=p; k<=2*L; k+=p) {
            seen[k]=true;
            flags[k]&=ok;
        }
        if (p <= 2*L/p/p) {
            for (long k=p*p*p; k<=2*L; k+=p*p*p) flags[k]=0;
        }
    }
    for (long M=2+id; M<=2*L; M+=count) {
        int mask=flags[M];
        if (M > L) mask &= M%2==0 ? 2 : 0;
        if (!mask || M%4==0) continue;
        long root=sqrt(M);
        assert(root*root<=M && M<(root+1)*(root+1));
        if (root*root==M) continue;
        // Convergent numerator U. Its norm is sign*d after each step.
        long m=0, d=1, a=root, sign=1;
        mpz_class prev=0, U=1;
        while (true) {
            prev += a*U;
            swap(prev,U);
            m=d*a-m;
            assert((M-m*m)%d==0);
            d=(M-m*m)/d;
            sign=-sign;
            if (sign==1 && d==1) break;
            a=(root+m)/d;
        }
        // Recover b squared from the fundamental positive unit.
        for (int h : {-1,2}) {
            if (!(mask & (h<0 ? 1 : 2))) continue;
            const long div=h<0 ? 2*M : M;
            mpz_class z=U-(h<0 ? -1 : 1);
            if (!mpz_divisible_ui_p(z.get_mpz_t(),div)) continue;
            z/=div;
            if (!mpz_perfect_square_p(z.get_mpz_t())) continue;
            mpz_class b, rest, g;
            mpz_sqrt(b.get_mpz_t(),z.get_mpz_t());
            rest=b;
            while (rest>1) {
                mpz_gcd_ui(g.get_mpz_t(),rest.get_mpz_t(),M);
                if (g==1) break;
                rest/=g;
            }
            if (rest!=1) continue;
            mpz_class t2=M*z+h;
            if (!mpz_perfect_square_p(t2.get_mpz_t())) continue;
            if (h<0 && t2>1) cout<<"A "<<M<<" "<<b<<" "<<t2-1<<"\n";
            if (h>0) {
                if (M<=L) cout<<"B "<<M<<" "<<b<<" "<<t2-2<<"\n";
                if (M%2==0 && t2>4) cout<<"C "<<M/2<<" "<<b<<" "<<t2/2-2<<"\n";
            }
        }
    }
}

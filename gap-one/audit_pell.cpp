// Independent check of Pell-center generation for the Pell screen.
// g++ -O3 -std=c++17 audit_pell.cpp -lgmpxx -lgmp -o /tmp/audit_pell
// /tmp/audit_pell
//
// This audit uses cyclic reduction (Chakravala) and binary Chebyshev
// evaluation. It checks every norm and the aggregate outputs independently.
// The proof of covering all powers comes from the main continued-fraction run.
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int DMAX = 1 << 20;
constexpr unsigned BITS = 257;
constexpr uint64_t MOD = 1000000007;
using Z = mpz_class;
unsigned bits(const Z &u) { return mpz_sizeinbase(u.get_mpz_t(),2); }

// k=a^2-d*b^2. Choose m with a+m*b=0 mod |k|, m>=0, minimizing
// |m^2-d|. Replace a+b*sqrt(d) by (a+b*sqrt(d))*(m+sqrt(d))/|k|.
// At the next step a'=m*b'+(d-m^2)*b/|k|, so -m is an admissible
// residue. We stop at k=+/-1 and square the negative-norm solution.
Z cyclic(int d) {
    int r = int(std::sqrt(d));
    if (r*r >= d || (r+1)*(r+1) <= d) throw std::logic_error("root");
    int last = d-r*r <= (r+1)*(r+1)-d ? r : r+1;
    int k = last*last-d;
    Z a(last), b(1), z;
    for (int step=0; std::abs(k)>1; ++step) {
        if (step > 100000 || std::abs(k)>2*r+2) throw std::logic_error("cycle");
        int q = std::abs(k);
        int m = r - ((r+last)%q);
        if (m<0 || (m+q)*(m+q)-d < d-m*m) m += q;
        int diff = d-m*m;
        if (diff%q) throw std::logic_error("residue");
        k = -diff/k;
        z = a + b*m;
        mpz_divexact_ui(z.get_mpz_t(),z.get_mpz_t(),q);
        a = z*m+b*(diff/q);
        b.swap(z);
        last=m;
    }
    if (k==-1) {
        b = 2*a*b;
        a = 2*a*a+1;
    }
    if (a<=1 || b<=0 || a*a-d*b*b!=1) throw std::logic_error("norm");
    return a;
}

// (T_j(u), T_{j+1}(u)) by binary doubling from half the index.
std::pair<Z,Z> cheb(const Z &u, unsigned j) {
    if (j==1) return {u,2*u*u-1};
    auto [a,b]=cheb(u,j/2);
    if (j%2) return {2*a*b-u,2*b*b-1};
    return {2*a*a-1,2*a*b-u};
}

// Independent support test. If y is the product of two entries, their
// prime sets coincide exactly when y divides gcd(entries)^bits(y).
bool equal_support(Z a,Z b) {
    Z g, r, y=a*b;
    mpz_gcd(g.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());
    if (g==1) return false;
    mpz_powm_ui(r.get_mpz_t(),g.get_mpz_t(),bits(y),y.get_mpz_t());
    return r==0;
}
std::vector<std::pair<uint64_t,Z>> data_set;
std::vector<unsigned> primes;
uint64_t total=0,sum=0;
void screen(const Z &n) {
    if (n<3) return;
    ++total;
    sum=(sum+mpz_fdiv_ui(n.get_mpz_t(),MOD))%MOD;
    // Compute the first part of the key on small machine words in blocks.
    uint64_t k=7;
    for (size_t t=0;t<primes.size();) {
        size_t end=t;
        unsigned long block=1;
        while (end<primes.size() && end<t+5) block*=primes[end++];
        auto r=mpz_fdiv_ui(n.get_mpz_t(),block);
        for (;t<end;t++) {
            auto p=primes[t], rem=unsigned(r%p);
            if (rem==0 || rem==1 || rem+1==p)
                k=k*UINT64_C(1099511628211) ^ (uint64_t(p)*4096+rem);
        }
    }
    data_set.emplace_back(k,n);
}
void emit(const Z &a) {
    screen(a);
    if (mpz_odd_p(a.get_mpz_t())) {
        screen((a-1)/2); screen((a+1)/2);
    }
}
int main() {
    static_assert(sizeof(unsigned long)>=8);
    // 2003^5 < 2^64
    for (unsigned p=2;p<=2003;p++) {
        unsigned q=2;
        while (q*q<=p && p%q!=0) ++q;
        if (q*q>p) primes.push_back(p);
    }
    int count=0,maxbits=0;
    uint64_t terms=0;
    std::vector<unsigned> mu(DMAX+1);
    for (unsigned i=2;i*i<=DMAX;++i) {
        if (mu[i]) continue;
        for (int j=i*i;j<=DMAX;j+=i*i) mu[j]=1;
    }
    for (int d=2; d<=DMAX; ++d) {
        if (mu[d]) continue;
        ++count;
        Z a=cyclic(d);
        emit(a);
        terms++;
        maxbits=std::max(maxbits,int(bits(a)));
        if (bits(a)>(BITS+1)/2) continue;
        for (unsigned j=2;;++j) {
            Z u=cheb(a,j).first;
            if (bits(u)>BITS) break;
            emit(u); terms++;
        }
    }
    std::cout<<"d count "<<count<<" | Pell terms "<<terms<<" | max fundamental bits "<<maxbits<<std::endl;
    std::cout<<"records "<<total<<" | sum mod "<<MOD<<" = "<<sum<<std::endl;
    std::sort(data_set.begin(),data_set.end());
    data_set.erase(std::unique(data_set.begin(),data_set.end()),data_set.end());
    uint64_t candidates=0,right=0,ends=0,hits=0;
    for (size_t i=0;i<data_set.size();i++) {
        for (size_t j=i+1;j<data_set.size() && data_set[j].first==data_set[i].first;j++) {
            const Z &a=data_set[i].second,&b=data_set[j].second;
            candidates++;
            if (!equal_support(a+1,b+1)) continue;
            right++;
            if (!equal_support(a-1,b-1)) continue;
            ends++;
            if (equal_support(a,b)) {
                hits++;
                std::cout<<"MATCH "<<a<<" "<<b<<std::endl;
            }
        }
    }
    std::cout<<"distinct "<<data_set.size()<<" | candidates "<<candidates<<" | right "<<right<<" | both ends "<<ends<<" | matches "<<hits<<std::endl;
    return hits!=0;
}

// Third full-range check of PR 110. No files or lists from other runs are read.
// g++ -O3 -std=c++17 full110.cpp -lgmpxx -lgmp -o /tmp/full110
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using Z = mpz_class;
using Count = std::uint64_t;
constexpr int limit = 1 << 20;
constexpr unsigned bound = 1301;
constexpr unsigned long mod = 1000000007;
void check(bool ok) {
    if (!ok) throw std::logic_error("failed exact arithmetic check");
}

// Negative continued fraction, all convergents from above. Combine maximal
// runs of 2. At the start of each step the complete quotient is (P+sqrt(D))/Q.
using I = std::int64_t;
struct Unit { Z u, v; };
Unit least(I D) {
    I r = I(std::sqrt(double(D)));
    check(r*r < D && D < (r+1)*(r+1));
    Z u=1, v=0, prev=0, oldv=-1;
    I P=0, Q=1;
    do {
        I a = (P+r)/Q+1;
        check(a>=2);
        if (a==2) {
            I h = Q-P;
            check(h*h<D && (D-h*h)%Q==0);
            I e = (D-h*h)/Q, n = (r+h)/e;
            check(n>0);
            h -= n*e;
            check(h*h<D && (D-h*h)%e==0);
            Q=(D-h*h)/e;
            P=Q-h;
            Z du=u-prev, dv=v-oldv;
            u+=du*long(n); v+=dv*long(n);
            prev=u-du; oldv=v-dv;
        } else {
            P=a*Q-P;
            check(P*P>D && (P*P-D)%Q==0);
            Q=(P*P-D)/Q;
            prev=u*long(a)-prev; oldv=v*long(a)-oldv;
            swap(u,prev); swap(v,oldv);
        }
        check(0<P && P<=4*limit && 0<Q && Q<=4*limit);
    } while (Q!=1);
    check(u>1 && v>0 && u*u-long(D)*v*v==1);
    return {u,v};
}

std::vector<std::pair<Z,Z>> records;
Z prime_product;
Count solutions=0, checksum=0;
void emit(const Z& C) {
    if (C<3) return;
    checksum=(checksum+mpz_fdiv_ui(C.get_mpz_t(),mod))%mod;
    // S is the truncated radical of all three entries together.
    // S^2+(C mod S) encodes the pair injectively with no hashing.
    Z S, T=(C*C-1)*C;
    mpz_gcd(S.get_mpz_t(),T.get_mpz_t(),prime_product.get_mpz_t());
    records.emplace_back(S*S+C%S,C);
}

void powers(int D,const Unit& f) {
    Unit y=f;
    do {
        ++solutions;
        emit(y.u);
        if (mpz_odd_p(y.u.get_mpz_t())) {
            emit((y.u-1)/2); emit((y.u+1)/2);
        }
        if (mpz_sizeinbase(y.u.get_mpz_t(),2)+mpz_sizeinbase(f.u.get_mpz_t(),2)>258) break;
        // Exact multiplication of the two integer coefficient pairs.
        y=Unit{y.u*f.u+D*y.v*f.v,y.u*f.v+y.v*f.u};
        check(y.u*y.u-D*y.v*y.v==1);
    } while (mpz_sizeinbase(y.u.get_mpz_t(),2)<=257);
}

// Is rad(T) a divisor of delta? Saturate the gcd by repeated squaring.
bool covered(const Z& T, const Z& delta) {
    Z a,b;
    mpz_gcd(a.get_mpz_t(),T.get_mpz_t(),delta.get_mpz_t());
    while (a!=T) {
        b=a*a;
        mpz_gcd(b.get_mpz_t(),b.get_mpz_t(),T.get_mpz_t());
        if (a==b) return false;
        swap(a,b);
    }
    return true;
}

int main() {
    static_assert(sizeof(long)>=8);
    mpz_primorial_ui(prime_product.get_mpz_t(),bound);
    records.reserve(3500000);
    // Squarefree D via smallest prime divisors.
    std::vector<int> first(limit+1);
    for (int p=2;p<=limit;++p)
        if (!first[p]) for (int j=p;j<=limit;j+=p) if (!first[j]) first[j]=p;
    int count=0;
    std::size_t longest=0;
    for (int D=2;D<=limit;++D) {
        int n=D;
        while (n>1) {
            int p=first[n];
            n/=p;
            if (n%p==0) break;
        }
        if (n!=1) continue;
        ++count;
        Unit f=least(D);
        longest=std::max(longest,mpz_sizeinbase(f.u.get_mpz_t(),2));
        powers(D,f);
    }
    std::cout<<"D <= "<<limit<<", least or u < 2^257, prime bound "<<bound<<'\n'
             <<"squarefree D "<<count<<", largest fundamental u bits "<<longest<<'\n'
             <<"Pell solutions "<<solutions<<", records "<<records.size()
             <<", sum mod "<<mod<<" = "<<checksum<<std::endl;
    std::sort(records.begin(),records.end());
    records.erase(std::unique(records.begin(),records.end()),records.end());
    Count buckets=0,pairs=0,small=0,triple=0,ends=0,hits=0;
    for (std::size_t i=0;i<records.size();) {
        auto j=i+1;
        while (j<records.size() && records[i].first==records[j].first) ++j;
        ++buckets;
        for (auto k=i;k<j;++k) for (auto l=k+1;l<j;++l) {
            const Z &N=records[k].second, &M=records[l].second;
            Z delta=M-N;
            ++pairs;
            if (!covered(N,delta)) continue;
            ++small;
            if (!covered(N*N-1,delta)) continue;
            ++triple;
            if (!covered(M*M-1,delta)) continue;
            ++ends;
            if (!covered(M,delta)) continue;
            ++hits;
            std::cout<<"MATCH "<<N<<' '<<M<<'\n';
        }
        i=j;
    }
    std::cout<<"distinct centers "<<records.size()<<", radical classes "<<buckets
             <<", candidate pairs "<<pairs<<'\n'
             <<"radical divides M-N, cumulative counts\n"
             <<"N "<<small<<", N^2-1 "<<triple<<", M^2-1 "<<ends
             <<", M "<<hits<<"\n";
    return hits!=0;
}

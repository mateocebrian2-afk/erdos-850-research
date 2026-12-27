#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int DMAX = 1 << 28;
constexpr unsigned BITS = 129;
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
        if (bits(a)>BITS) return 0;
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

#include <cassert>
#include <numeric>
#ifdef NDEBUG
#error Enable assertions
#endif
using U=unsigned long;
std::vector<U> primes;
U root(U v){
    U a=std::sqrt(double(v));
    while(a>v/a)--a;
    while(a+1<=v/(a+1))++a;
    return a;
}
// For u^2-1=Dv^2, take the odd radical from the two
// coprime odd parts of u-1 and u+1, counting D only once.
Z pairrad(const Z& u,U d){
    if(d%2==0)d/=2;
    Z r=d;
    for(int s:{-1,1}){
        Z b=u+s;
        while(mpz_even_p(b.get_mpz_t())) b>>=1;
        b/=mpz_gcd_ui(nullptr,b.get_mpz_t(),d);
        assert(mpz_perfect_square_p(b.get_mpz_t()));
        mpz_sqrt(b.get_mpz_t(),b.get_mpz_t());
        assert(mpz_fits_ulong_p(b.get_mpz_t()));
        U x=b.get_ui();
        for(U p:primes){
            if(x/p/p<p)break;
            if(x%p)continue;
            if(d%p)r*=p;
            do x/=p; while(x%p==0);
        }
        U a=root(x);
        if(a*a==x)x=a;
        // A leftover prime could also divide D.
        r*=x/std::gcd(x,d);
    }
    return 2*r; // the whole triple is even
}
U count=0,sum=0,sol=0;
#pragma omp threadprivate(count,sum,sol)
void screen(const Z& n,Z c,Z r) {
    if(n<3 || bits(n)>128)return;
    ++count;
    sum=(sum+mpz_fdiv_ui(n.get_mpz_t(),MOD))%MOD;
    if(r>=n)return;
    while(mpz_even_p(c.get_mpz_t()))c>>=1;
    // A composite non-power with no factors below p contains at least two
    // distinct prime factors >= p. Check the prime case via c itself.
    for(U p:primes){
        if(c==1)break;
        if(mpz_divisible_ui_p(c.get_mpz_t(),p)){
            r*=p;
            do c/=p;while(mpz_divisible_ui_p(c.get_mpz_t(),p));
        }
        if(r>=n || (c>1 && r*p>=n))return;
        if(c>1 && r*p*p>=n){
            // Instead of GMP's perfect-power predicate, bound the radical
            // by p^2 unless a root of some prime degree can be taken.
            for(auto q:primes){
                if(q>=bits(c))break;
                Z t;
                while(mpz_root(t.get_mpz_t(),c.get_mpz_t(),q))c=t;
            }
            if(r*c>=n)return;
        }
    }
    assert(r>=n);
}
int main(){
    static_assert(sizeof(U)==8);
    std::vector<bool> marked(3000001);
    for(U p=2;p<marked.size();++p)if(!marked[p]){
        primes.push_back(p);
        for(U j=p*p;j<marked.size();j+=p)marked[j]=true;
    }
    assert(primes.back()>2642246);
    std::vector<bool> skip(DMAX+1);
    for(U p:primes){
        if(p*p>DMAX)break;
        for(U i=p*p;i<=DMAX;i+=p*p)skip[i]=true;
    }
    U cc=0,ss=0,nn=0;
    #pragma omp parallel reduction(+:cc,ss,nn)
    {
    count=sum=sol=0;
    #pragma omp for schedule(dynamic,256)
    for(int d=2;d<=DMAX;d++)if(!skip[d]){
        Z a=cyclic(d);
        if(!a)continue;
        for(unsigned j=1;;j++){
            Z u=cheb(a,j).first;
            if(bits(u)>BITS)break;
            ++sol;
            if(bits(u)>128 && mpz_even_p(u.get_mpz_t()))continue;
            Z r=pairrad(u,d);
            screen(u,u,r);
            if(mpz_odd_p(u.get_mpz_t())){
                screen((u-1)/2,(u-3)/2,r);
                screen((u+1)/2,(u+3)/2,r);
            }
        }
    }
    cc=count;ss=sum;nn=sol;
    }
    count=cc;sum=ss%MOD;sol=nn;
    std::cout<<"D <= "<<DMAX<<" | solutions "<<sol<<" | records "<<count<<" | sum mod "<<MOD<<" = "<<sum<<" | all passed\n";
}
